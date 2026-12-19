#!/usr/bin/env python3
"""Check a trusted multi-application Cargo build and incremental Linux relinks.

Build isolated copies of real workspace targets. Cargo uses full native links
and its own freshness decisions. Feed the exact same inputs to separate
incremental histories, retaining every rustc codegen unit and archive.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from script_support import load_script, save_json, sha256_file
from static_elf_verification import require
from validator_interrupt import interrupt

cargo = load_script("verify-validator-cargo-build.py")
edits = load_script("verify-validator-cargo-edits.py")
ROOT = Path(__file__).resolve().parents[1]
VALIDATOR = "bald-validate"
SNAPSHOT = "link_snapshot"
CONSUMERS = {VALIDATOR, SNAPSHOT}
BENCH = "bald-bench"
APPS = CONSUMERS | {BENCH}
BINS = {VALIDATOR, BENCH, "bald-elf-equiv"}
DERIVE = "serde_derive"
MACROS = {"bytemuck_derive", DERIVE}
LIBRARIES = {"bald_validate", "bald_validate_capture", "bald_validate_slots", "bald_validate_replacement"}
MACRO_LIBS = LIBRARIES | {"serde", "bald_bench_support"}
MACRO_EDITS = ("macro", "restore")
DERIVE_FILE = "serde_derive/src/de/struct_.rs"
ORIGINAL = 'StructForm::Struct => format!("struct {}"'
EDITED = 'StructForm::Struct => format!("record {}"'
CHANGES = {
    "macro": (DERIVE_FILE, ORIGINAL, EDITED),
    "restore": (DERIVE_FILE, EDITED, ORIGINAL),
    # Changing the format string length changes rustc's fmt::Arguments
    # specialization and can drop demand for a selected archive member.
    # Keep this a one-object replacement with the same archive dependencies.
    "leaf": ("crates/bald-validate/src/main.rs", "cannot read placement witness", "cannot read unstripped binary"),
    "dependency": ("crates/bald-validate-capture/src/lib.rs", "SHA-256 mismatch:", "SHA-256 conflict:"),
}


def local_derive(root):
    # Resolve from the locked graph, including when Cargo uses a custom
    # registry directory. A path override keeps the lockfile unchanged.
    metadata = subprocess.check_output(
        ["cargo", "metadata", "--offline", "--locked", "--format-version=1",
         "--filter-platform", "x86_64-unknown-linux-gnu"], cwd=root, timeout=120)
    package, = [p for p in json.loads(metadata)["packages"] if p["name"] == DERIVE]
    shutil.copytree(Path(package["manifest_path"]).parent, root / DERIVE)
    (root / ".cargo").mkdir()
    (root / ".cargo/config.toml").write_text('paths = ["serde_derive"]\n')


def check_stage(label, programs, rebuilt_libs):
    def targets(kind):
        return {r["target"] for r in programs.values() if r["kind"] == kind}

    require(targets("bin") == BINS and targets("example") == {SNAPSHOT}
            and targets("proc-macro") == MACROS and targets("custom-build"), "incomplete graph")
    active = {path: r for path, r in programs.items() if not r["fresh"]}
    if label == "cold":
        require(len(programs) == len(active), "cached cold output")
    else:
        if label in MACRO_EDITS:
            wanted, libs = APPS | {DERIVE}, MACRO_LIBS
        else:
            wanted = {"leaf": {VALIDATOR}, "dependency": CONSUMERS, "noop": set(), "restart": set()}[label]
            libs = LIBRARIES if label == "dependency" else set()
        require({r["target"] for r in active.values()} == wanted and len(active) == len(wanted),
                f"{label} unexpected native rebuilds {list(active)}")
        require(rebuilt_libs == libs, f"{label} unexpected library rebuilds {rebuilt_libs}")
    return active


def exercise(app, name, label, probe):
    def reject(argv, message):
        result = subprocess.run([app, *argv], capture_output=True, text=True, timeout=30)
        require(result.returncode == {VALIDATOR: 3, SNAPSHOT: 1, BENCH: 2}[name] and message in result.stderr,
                f"{label} {name} wrong diagnostic {result}")

    # JSON null reaches the generated Visitor::expecting. Use the right
    # digest here so the manifest parser cannot stop at the digest check.
    kind = "record" if label == "macro" else "struct"
    path = probe / "manifest.json"
    if name == BENCH:
        reject(["confirm", path, "--estimate", "--blocks", "1"], f"invalid type: null, expected {kind} Plan")
        return
    command = "--replay-capture" if name == VALIDATOR else "replay"
    reject([command, probe, sha256_file(path)], f"invalid type: null, expected {kind} Manifest")
    if name == VALIDATOR:
        diagnostic = CHANGES["leaf"][1 if label in ("cold", "noop") else 2]
        reject(["--replaced", "--stripped-from", probe / "absent", path, path], diagnostic)
    reason = "conflict" if label in ("dependency", *MACRO_EDITS, "restart") else "mismatch"
    reject([command, probe, "0" * 64], f"SHA-256 {reason}:")


def pinned(directory, pin):
    path = directory / "manifest.json"
    require(sha256_file(path) == pin, f"changed capture {directory}")
    return json.loads(path.read_bytes())


def affected_libraries(name):
    if name == BENCH:
        return {"bald_bench_support", "serde"}
    return (LIBRARIES if name == VALIDATOR else {"bald_validate_capture"}) | {"serde"}


def check_archives(history, libraries, name):
    # Each captured Rust archive from this Cargo graph must be the file
    # Cargo published. Both consumers must read the same capture library.
    manifest = pinned(*next(reversed(history.values())))
    seen = set()
    for row in manifest["files"]:
        path = Path(row["path"])
        if path.suffix != ".rlib" or "rustlib" in path.parts:
            continue
        require(path in libraries and row["sha256"] == libraries[path][1], f"wrong Cargo archive {path}")
        seen.add(libraries[path][0])
    require(seen & MACRO_LIBS == affected_libraries(name), f"{name} wrong affected dependencies {seen & MACRO_LIBS}")


def reject_old_input(args, before, current, path, reason):
    # Keep the new image and every other input fixed. The previous
    # codegen unit or archive must have had exactly the same path.
    # Only rmeta.o lives in a different rustc temp directory each time.
    manifest = pinned(*current)

    def observation(data):
        if path == Path("rmeta.o"):
            row, = [r for r in data["files"] if Path(r["path"]).name == "rmeta.o"]
        else:
            row, = [r for r in data["files"] if r["path"] == str(path)]
        return row

    old = observation(pinned(*before))["sha256"]
    row = observation(manifest)
    require(old and row["sha256"] and row["sha256"] != old, f"unchanged input {path}")
    row["sha256"] = old
    with tempfile.TemporaryDirectory(dir=args.work) as temp:
        damaged = Path(temp)
        for blob in current[0].iterdir():
            if blob.name != "manifest.json":
                os.link(blob, damaged / blob.name)
        os.link(before[0] / old, damaged / old)
        seal = damaged / "manifest.json"
        save_json(seal, manifest)
        verdict = cargo.capture.survey.replay("stale " + path.name, damaged, sha256_file(seal), args)
        require(verdict["status"] == "contradiction" and reason in verdict["diagnostic"], str(verdict))
        return verdict["diagnostic"]


def changed_object(before, current):
    def objects(capture):
        return {r["path"]: r["sha256"] for r in pinned(*capture)["files"] if r["path"].endswith(".rcgu.o")}

    files, now = objects(before), objects(current)
    require(files.keys() == now.keys(), "changed codegen unit inventory")
    changed = [Path(p) for p in files if files[p] != now[p]]
    require(len(changed) == 1, f"expected one changed codegen unit, got {changed}")
    return changed[0]


def check_edit(args, label, row, old, current, archives):
    from concurrent.futures import ThreadPoolExecutor

    name = row["target"]
    tasks = [("stale", reject_predecessor, (args, old[0], current[0]))]
    if label == "dependency" or (label in MACRO_EDITS and name in APPS):
        lib = "bald_bench_support" if name == BENCH else "bald_validate_capture"
        archive, = [p for p, (target, _) in archives.items() if target == lib]
        reason = "missing aligned" if label == "dependency" else "unrelocated byte"
        tasks.append(("stale_archive", reject_old_input, (args, old, current, archive, reason)))
    if label in MACRO_EDITS and name in (BENCH, DERIVE):
        obj = changed_object(old, current)
        reason = "missing aligned" if name == DERIVE else "unrelocated byte"
        tasks.append(("stale_object", reject_old_input, (args, old, current, obj, reason)))
        row["changed_object"] = obj.name
    if name == DERIVE:
        tasks.append(("stale_metadata", reject_old_input, (args, old, current, Path("rmeta.o"), "wrong .rustc metadata")))

    if len(tasks) == 1:
        key, fn, fn_args = tasks[0]
        row[key] = fn(*fn_args)
    else:
        with ThreadPoolExecutor(max_workers=min(4, len(tasks))) as pool:
            futs = [(key, pool.submit(fn, *fn_args)) for key, fn, fn_args in tasks]
            for key, fut in futs:
                row[key] = fut.result()


def materialize(source, original, directory, output, target, *, stable_name=None):
    # rustc removes the codegen units and randomizes the raw-dylibs path.
    # Stable names let Bald observe the actual content changes. Recheck
    # every positive and negative lookup against the original afterwards.
    words = original["record"]["argv"].copy()
    require(words.count("-o") == words.count("--no-incremental") == 1, "unexpected compiler command")
    words[words.index("-o") + 1] = str(output)
    words[words.index("--no-incremental")] = "--incremental"
    words.append("--stats")
    redirects = {}
    files = {r["path"]: r["sha256"] for r in original["files"]}
    changed = []
    owners = set()

    def install(key, dest):
        digest = files[key]
        require(digest and dest not in owners, f"ambiguous object {key}")
        owners.add(dest)
        if not dest.exists() or sha256_file(dest) != digest:
            if dest.exists():
                changed.append(dest.name)
            pending = directory / "next"
            shutil.copyfile(source / digest, pending)
            pending.replace(dest)
        redirects[key] = dest

    for i, word in enumerate(words):
        script = word.startswith("--version-script=")
        key = word.removeprefix("--version-script=")
        path = Path(key)
        if script:
            require(path.is_relative_to(target) and path.name == "list", "unexpected export script")
        if word.startswith("-L") and (word.endswith("/raw-dylibs") or Path(word[2:]).is_relative_to(target)):
            parent = Path(word[2:])
            require(parent.is_relative_to(target), "unexpected raw library search")
            raw = parent.name == "raw-dylibs"
            search = directory / ("raw-dylibs" if raw else f"search-{i}")
            for lookup, digest in files.items():
                if Path(lookup).parent != parent:
                    continue
                dest = search / Path(lookup).name
                if digest:
                    require(not raw and dest.suffix == ".a", "unexpected library search result")
                    search.mkdir(exist_ok=True)
                    install(lookup, dest)
                else:
                    redirects[lookup] = dest
            words[i] = "-L" + str(search)
        elif script or path.is_relative_to(target) and path.suffix in (".rlib", ".o"):
            dest = directory / (stable_name(path.name) if stable_name else path.name)
            install(key, dest)
            words[i] = ("--version-script=" if script else "") + str(dest)
    return words, redirects, sorted(changed)


def check_delta(name, label, changed):
    if name == DERIVE and label in MACRO_EDITS:
        require(len(changed) == 2 and "rmeta.o" in changed
                and any(p.startswith("serde_derive-") and "-cgu." in p and p.endswith(".rcgu.o") for p in changed),
                f"unexpected derive inputs {changed}")
    elif label == "leaf":
        require(name == VALIDATOR and len(changed) == 1 and "-cgu." in changed[0]
                and changed[0].endswith(".rcgu.o"), f"unexpected leaf inputs {changed}")
    elif label == "dependency" or label in MACRO_EDITS:
        expected = affected_libraries(name)
        if label == "dependency":
            expected = expected - {"serde"}
        archives = [p for p in changed if p.startswith("lib") and p.endswith(".rlib")]
        objects = [p for p in changed if p.startswith("bald_bench.") and "-cgu." in p and p.endswith(".rcgu.o")]
        require(len(objects) == int(name == BENCH) and len(changed) == len(expected) + len(objects)
                and {p[3:].rsplit("-", 1)[0] for p in archives} == expected, f"unexpected {name} inputs {changed}")
    else:
        require(not changed, f"{label} changed inputs {changed}")


def reject_predecessor(args, before, current, after=None):
    stale = edits.stale_control(args, before, current, after=after)
    require(stale["status"] == "contradiction" and stale["diagnostic"].startswith("contradiction:"),
            f"stale image was not rejected by the checker {stale}")
    return stale["diagnostic"]


def publications(args, driver, output, name, stages, *, stable_name=None, interrupted_archive=None):
    """Replay a sequence of Cargo captures using one incremental output."""
    directory = args.work / name
    directory.mkdir()
    first = previous = baseline = None
    last_digest = previous_pin = None
    for label, (source, pin) in stages:
        original = pinned(source, pin)
        words, redirects, changed = materialize(source, original, directory, output, args.work / "target",
                                                stable_name=stable_name)
        if first is None:
            first = words
        require(words == first, f"{name} changed command or input order")
        dest = directory / label
        if label == "interrupted":
            if interrupted_archive is None:
                check_delta(name, "dependency", changed)
            else:
                require(changed == [interrupted_archive], f"unexpected interrupted inputs {changed}")
            archive, = changed
            path, = [p for p in redirects.values() if p.name == archive and p.is_file()]
            digest = interrupt(args.snapshot, driver, previous, previous_pin, dest, path, cwd=directory)
            route, fallback = "interrupted", None
        else:
            run = subprocess.run([args.snapshot, "run-edits", dest, driver, *words], cwd=directory,
                                 capture_output=True, text=True, timeout=args.timeout, check=True)
            route, fallback = edits.check_route(label, run.stderr, False)
            digest = run.stdout.strip()
        saved = pinned(dest, digest)
        edits.check_observations(original, saved, redirects, {})
        require(saved["output_sha256"] == sha256_file(output), "unsealed incremental output")
        if label == "recovery":
            require(route == "startup" and not changed, f"expected full recovery, got {route}")
            interrupted = pinned(previous, previous_pin)
            interrupted["output_sha256"] = saved["output_sha256"]
            require(interrupted == saved, "recovery changed inputs or command")
        from concurrent.futures import ThreadPoolExecutor

        if route == "startup":
            baseline = None
        stale_args = None
        if label not in ("noop", "restart"):
            if label == "recovery":
                # The interrupted output already has the new semantics. Only
                # the image from before the edit is necessarily stale.
                stale_args = (args, directory / "cold", dest)
            elif previous:
                stale_args = (args, previous, dest, baseline)
        if stale_args is not None and getattr(args, "runs", 0) == 0:
            with ThreadPoolExecutor(max_workers=2) as pool:
                row_fut = pool.submit(cargo.capture.survey.replay, name, dest, digest, args, after=baseline)
                stale_fut = pool.submit(reject_predecessor, *stale_args)
                row = row_fut.result()
                require(row["status"] == "verified" and not row["blockers"], f"{label} {row}")
                stale_verdict = stale_fut.result()
        else:
            row = cargo.capture.survey.replay(name, dest, digest, args, after=baseline)
            require(row["status"] == "verified" and not row["blockers"], f"{label} {row}")
            stale_verdict = reject_predecessor(*stale_args) if stale_args is not None else None
        row.update(stage=label, route=route, changed=changed, output_sha256=saved["output_sha256"],
                   cargo_pin=pin, fallback=fallback)
        if fallback and (detail := edits.replacement_reason(run.stderr)):
            row["replacement"] = detail
        if label in ("noop", "restart"):
            require(row["output_sha256"] == last_digest, "null link changed image")
        elif stale_verdict is not None:
            row["stale"] = stale_verdict
        if route == "startup":
            baseline = (dest, digest)
        previous, previous_pin, last_digest = dest, digest, row["output_sha256"]
        print(name, label, route, row["diagnostic"].splitlines()[0], flush=True)
        yield row


def incremental(args, driver, output, probe, name, stages):
    history = []
    for row in publications(args, driver, output, name, stages.items()):
        label, route = row["stage"], row["route"]
        check_delta(name, label, row["changed"])
        if label == "leaf" or label == "dependency" and name == SNAPSHOT:
            detail = row.get("replacement") or row.get("fallback")
            require(route == "replace-link", f"{name} {label} needs a replacement: {route} ({detail})")
        if label in MACRO_EDITS and name != VALIDATOR:
            require(route in ("patch-link", "replace-link"), f"{name} {label} needs a fast relink: {route}")
        exercise(output, name, label, probe)
        history.append(row)
    return history


def recover_consumers(args, driver, outputs, probe, histories):
    # Replay just the shared dependency edit in publication order. Finish
    # the first consumer, interrupt the second, then undo the edit in both.
    # Use fresh outputs so the ordinary replace-link is still tested above.
    root = outputs / "recovery"
    root.mkdir()
    streams = {}
    for name in sorted(CONSUMERS):
        stages = histories[name]
        old = stages["leaf" if name == VALIDATOR else "noop"]
        new = stages["dependency"]
        sequence = [("cold", old)]
        if name == SNAPSHOT:
            sequence.extend([("interrupted", new), ("recovery", new), ("noop", new)])
        else:
            sequence.append(("dependency", new))
        sequence.extend([("undo", old), ("restart", old)])
        streams[name] = publications(args, driver, root / name, name, sequence)

    result = []
    latest = {}

    def advance(name, stage):
        row = next(streams[name])
        require(row["stage"] == stage, f"unexpected recovery step {row}")
        edit = stage in ("dependency", "interrupted", "undo")
        check_delta(name, "dependency" if edit else stage, row["changed"])
        if name == SNAPSHOT and stage == "undo":
            require(row["route"] == "replace-link", "recovered cache failed the next replacement")
        current = stage not in ("cold", "undo", "restart")
        label = "dependency" if current else ("leaf" if name == VALIDATOR else "cold")
        latest[name] = row["output_sha256"], label
        # The other application must still have the last *verified* bytes
        # and behavior, including at the mixed-version boundary.
        for app, (digest, version) in latest.items():
            require(sha256_file(root / app) == digest, f"{stage} disturbed {app}")
            exercise(root / app, app, version, probe)
        result.append(dict(row, consumer=name))

    for name in sorted(CONSUMERS):
        advance(name, "cold")
    advance(VALIDATOR, "dependency")
    for stage in ("interrupted", "recovery", "noop"):
        advance(SNAPSHOT, stage)
    for stage in ("undo", "restart"):
        for name in sorted(CONSUMERS):
            advance(name, stage)
    return result


def derive_history(args, driver, outputs, probe, stages, consumers, archives):
    # Load each independently linked plugin into a fresh compiler process.
    # Exercising the Cargo-built apps alone would use Cargo's full link.
    source = probe / "expand.rs"
    source.write_text("""
#[derive(serde_derive::Deserialize, Debug)]
struct Probe { _field: u8 }
fn main() {
    use serde::de::value::{Error, UnitDeserializer};
    let err = <Probe as serde::Deserialize>::deserialize(UnitDeserializer::<Error>::new()).unwrap_err();
    println!("{err}");
}
""")
    serde_path, = [p for p, (lib, _) in archives.items() if lib == "serde"]
    serde = probe / serde_path.name
    core, = [p for p, (lib, _) in archives.items() if lib == "serde_core"]
    output = outputs / "libserde_derive.so"
    app = probe / "expand"
    history = []
    for row in publications(args, driver, output, DERIVE, stages.items()):
        label = row["stage"]
        check_delta(DERIVE, label, row["changed"])
        if label in MACRO_EDITS:
            args.destination = args.work / DERIVE / label
            row["controls"] = cargo.proc_macro_controls(args, row["pin"])
        # The serde archive records the hash of the derive it re-exports.
        # Recover the matching generation from the checked consumer.
        directory, pin = consumers[label]
        digest, = [f["sha256"] for f in pinned(directory, pin)["files"] if f["path"] == str(serde_path)]
        shutil.copyfile(directory / digest, serde)
        require(sha256_file(serde) == digest, "changed serde archive")
        row["serde_sha256"] = digest
        require(sha256_file(core) == archives[core][1] and sha256_file(output) == row["output_sha256"],
                "compiler inputs changed after validation")
        subprocess.run(["rustc", "--edition=2021", source, "--extern", f"serde_derive={output}",
                        "--extern", f"serde={serde}", f"-Ldependency={core.parent}",
                        f"-Ldependency={outputs}", "-o", app],
                       check=True, timeout=120)
        result = subprocess.check_output([app], text=True, timeout=30).strip()
        kind = "record" if label == "macro" else "struct"
        require(result == f"invalid type: unit value, expected {kind} Probe", f"wrong derive expansion {result}")
        row["expansion"] = result
        history.append(row)
    return history


def verify(args, outputs):
    root = args.work / "workspace"
    root.mkdir()
    for file in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml"):
        shutil.copyfile(ROOT / file, root / file)
    for tree in ("crates", "third-party"):
        shutil.copytree(ROOT / tree, root / tree, symlinks=True)
    local_derive(root)
    probe = args.work / "probe"
    probe.mkdir()
    (probe / "manifest.json").write_text("null")
    driver, env = cargo.setup(args.work, args)
    report = dict(driver_sha256=sha256_file(driver), validator_sha256=sha256_file(args.validator), stages=[])
    targets = [word for package in sorted(BINS | {"bald-validate-capture"}) for word in ("-p", package)]
    targets.extend(["--bins", "--example", SNAPSHOT])
    previous = before_edit = None
    histories = {name: {} for name in APPS | {DERIVE}}
    for label in ("cold", "noop", "leaf", "dependency", *MACRO_EDITS, "restart"):
        if label in CHANGES:
            file, old, new = CHANGES[label]
            path = root / file
            source = path.read_text()
            require(source.count(old) == 1, f"missing edit site {file}")
            path.write_text(source.replace(old, new))
        links = args.work / ("links-" + label)
        records = cargo.compile_targets(root, links, env, targets)
        programs = cargo.native_artifacts(records, previous)
        derive, = [r for r in records if r["reason"] == "compiler-artifact" and r["target"]["name"] == DERIVE]
        require(Path(derive["manifest_path"]) == root / DERIVE / "Cargo.toml", "Cargo ignored local derive")
        libs = [r for r in records if r["reason"] == "compiler-artifact" and r["target"]["kind"] in (["lib"], ["rlib"])]
        libraries = {r["target"]["name"] for r in libs if not r["fresh"]}
        archives = {Path(f): (r["target"]["name"], sha256_file(Path(f)))
                    for r in libs for f in r["filenames"] if f.endswith(".rlib")}
        archive, = [p for p, (lib, _) in archives.items() if lib == "bald_validate_capture"]
        active = check_stage(label, programs, libraries)
        stage = dict(stage=label, driver_sha256=report["driver_sha256"], links=[], libraries=sorted(libraries),
                     cached=len(programs) - len(active), capture_rlib_sha256=archives[archive][1],
                     derive_source_sha256=sha256_file(root / DERIVE_FILE))
        # Reverting the macro must recover the exact pre-edit Cargo
        # products, including the earlier, independent CLI and library edits.
        products = {p: r["sha256"] for p, r in programs.items()}
        if label == "dependency":
            before_edit = stage["derive_source_sha256"], products, archives
        elif label == "restore":
            require(before_edit == (stage["derive_source_sha256"], products, archives),
                    "restoring serde_derive did not restore the Cargo build")
        captured = cargo.check(links, driver, active, stage, args)
        require(all(row.get("controls") for row in stage["links"]), f"unchecked link in {label}")
        for file, artifact in programs.items():
            name = artifact["target"]
            if name not in histories:
                continue
            history = histories[name]
            if file in captured:
                if history:
                    old = next(reversed(history.values()))
                    row, = [r for r in stage["links"] if r["target"] == name]
                    check_edit(args, label, row, old, captured[file], archives)
                history[label] = captured[file]
            elif label in ("noop", "restart"):
                history[label] = next(reversed(history.values()))
            if name in APPS:
                check_archives(history, archives, name)
                exercise(file, name, label, probe)
        previous = programs
        report["stages"].append(stage)
    from concurrent.futures import ThreadPoolExecutor

    def run_derive():
        local_args = argparse.Namespace(**vars(args))
        try:
            return derive_history(local_args, driver, outputs, probe, histories[DERIVE], histories[BENCH], archives)
        finally:
            shutil.rmtree(args.work / DERIVE, ignore_errors=True)

    def run_app(name):
        local_args = argparse.Namespace(**vars(args))
        try:
            return incremental(local_args, driver, outputs / name, probe, name, histories[name])
        finally:
            shutil.rmtree(args.work / name, ignore_errors=True)

    app_names = sorted(APPS)
    with ThreadPoolExecutor(max_workers=min(4, 1 + len(app_names))) as pool:
        derive_fut = pool.submit(run_derive)
        app_futs = {name: pool.submit(run_app, name) for name in app_names}
        report["incremental"] = {DERIVE: derive_fut.result()}
        for name in app_names:
            report["incremental"][name] = app_futs[name].result()
    if args.commit_crash:
        report["recovery"] = recover_consumers(args, driver, outputs, probe, histories)
    require(report["validator_sha256"] == sha256_file(args.validator), "validator changed")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "snapshot", "validator", "json"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, help="parent for temporary incremental outputs, must allow edits")
    parser.add_argument("--commit-crash", action="store_true",
                        help="also interrupt the second consumer of an archive edit (requires bald-env/test-hooks)")
    parser.set_defaults(package=None, timeout=600, runs=0, share_inputs=False, replay_only=False)
    args = parser.parse_args()
    args.snapshot = args.snapshot.resolve(strict=True)
    with tempfile.TemporaryDirectory() as work, tempfile.TemporaryDirectory(dir=args.output_dir) as outputs:
        args.work = Path(work).resolve()
        report = verify(args, Path(outputs).resolve())
    save_json(args.json, report)
    print(sum(len(r["links"]) for r in report["stages"]), "Cargo links and",
          sum(map(len, report["incremental"].values())) + len(report.get("recovery", [])), "incremental publications checked")


if __name__ == "__main__":
    main()
