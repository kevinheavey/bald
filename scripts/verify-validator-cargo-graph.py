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

cargo = load_script("verify-validator-cargo-build.py")
edits = load_script("verify-validator-cargo-edits.py")
ROOT = Path(__file__).resolve().parents[1]
VALIDATOR = "bald-validate"
SNAPSHOT = "link_snapshot"
CONSUMERS = {VALIDATOR, SNAPSHOT}
BINS = {VALIDATOR, "bald-bench", "bald-elf-equiv"}
MACROS = {"bytemuck_derive", "serde_derive"}
LIBRARIES = {"bald_validate", "bald_validate_capture", "bald_validate_slots", "bald_validate_replacement"}
CHANGES = {
    "leaf": ("bald-validate/src/main.rs", "invalid address {s}", "unknown address {s}"),
    "dependency": ("bald-validate-capture/src/lib.rs", "SHA-256 mismatch:", "SHA-256 conflict:"),
}


def check_stage(label, programs, rebuilt_libs):
    def targets(kind):
        return {r["target"] for r in programs.values() if r["kind"] == kind}

    require(targets("bin") == BINS and targets("example") == {SNAPSHOT}
            and targets("proc-macro") == MACROS and targets("custom-build"), "incomplete graph")
    active = {path: r for path, r in programs.items() if not r["fresh"]}
    if label == "cold":
        require(len(programs) == len(active), "cached cold output")
    else:
        wanted = {"leaf": {VALIDATOR}, "dependency": CONSUMERS, "noop": set(), "restart": set()}[label]
        require({p.name for p in active} == wanted and len(active) == len(wanted),
                f"{label} unexpected native rebuilds {list(active)}")
        require(rebuilt_libs == (LIBRARIES if label == "dependency" else set()),
                f"{label} unexpected library rebuilds {rebuilt_libs}")
    return active


def exercise(app, name, label, probe):
    def reject(argv, message):
        result = subprocess.run([app, *argv], capture_output=True, text=True, timeout=30)
        require(result.returncode == (3 if name == VALIDATOR else 1) and message in result.stderr,
                f"{label} {name} wrong diagnostic {result}")

    if name == VALIDATOR:
        reject(["--text", "bad"], ("invalid" if label in ("cold", "noop") else "unknown") + " address bad")
    reason = "conflict" if label in ("dependency", "restart") else "mismatch"
    reject(["--replay-capture" if name == VALIDATOR else "replay", probe, "0" * 64], f"SHA-256 {reason}:")


def pinned(directory, pin):
    path = directory / "manifest.json"
    require(sha256_file(path) == pin, f"changed capture {directory}")
    return json.loads(path.read_bytes())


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
    expected = LIBRARIES if name == VALIDATOR else {"bald_validate_capture"}
    require(seen & LIBRARIES == expected, f"{name} wrong affected dependencies {seen & LIBRARIES}")


def reject_old_archive(args, before, current, archive):
    # Hold the new executable and every other input fixed. Substitute
    # only the old shared archive and recompute the manifest digest.
    manifest = pinned(*current)

    def observation(data):
        row, = [r for r in data["files"] if r["path"] == str(archive)]
        return row

    old = observation(pinned(*before))["sha256"]
    row = observation(manifest)
    require(row["sha256"] != old, "unchanged dependency")
    row["sha256"] = old
    with tempfile.TemporaryDirectory(dir=args.work) as temp:
        damaged = Path(temp)
        for blob in current[0].iterdir():
            if blob.name != "manifest.json":
                os.link(blob, damaged / blob.name)
        os.link(before[0] / old, damaged / old)
        path = damaged / "manifest.json"
        save_json(path, manifest)
        verdict = cargo.capture.survey.replay("stale shared archive", damaged, sha256_file(path), args)
        require(verdict["status"] == "contradiction" and "missing aligned" in verdict["diagnostic"], str(verdict))
        return verdict["diagnostic"]


def materialize(source, original, directory, output, target):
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
    raw = directory / "raw-dylibs"
    changed = []
    owners = set()
    for i, word in enumerate(words):
        path = Path(word)
        if word.startswith("-L") and word.endswith("/raw-dylibs"):
            parent = Path(word[2:])
            require(parent.is_relative_to(target), "unexpected raw library search")
            for key, digest in files.items():
                if Path(key).parent == parent:
                    require(not digest, "populated raw library search")
                    redirects[key] = raw / Path(key).name
            words[i] = "-L" + str(raw)
        elif path.is_relative_to(target) and path.suffix in (".rlib", ".o"):
            dest = directory / path.name
            digest = files[word]
            require(digest and dest not in owners, f"ambiguous object {word}")
            owners.add(dest)
            if not dest.exists() or sha256_file(dest) != digest:
                if dest.exists():
                    changed.append(path.name)
                pending = directory / "next"
                shutil.copyfile(source / digest, pending)
                pending.replace(dest)
            redirects[word] = dest
            words[i] = str(dest)
    return words, redirects, sorted(changed)


def check_delta(name, label, changed):
    if label == "leaf":
        require(name == VALIDATOR and len(changed) == 1 and "-cgu." in changed[0]
                and changed[0].endswith(".rcgu.o"), f"unexpected leaf inputs {changed}")
    elif label == "dependency":
        expected = LIBRARIES if name == VALIDATOR else {"bald_validate_capture"}
        require(len(changed) == len(expected) and all(p.startswith("lib") and p.endswith(".rlib") for p in changed)
                and {p[3:].rsplit("-", 1)[0] for p in changed} == expected, f"unexpected archive inputs {changed}")
    else:
        require(not changed, f"{label} changed inputs {changed}")


def reject_predecessor(args, before, current, after=None):
    stale = edits.stale_control(args, before, current, after=after)
    require(stale["status"] == "contradiction" and stale["diagnostic"].startswith("contradiction:"),
            f"stale image was not rejected by the checker {stale}")
    return stale["diagnostic"]


def incremental(args, driver, output, probe, name, stages):
    directory = args.work / name
    directory.mkdir()
    first = previous = baseline = None
    history = []
    for label, (source, pin) in stages.items():
        original = pinned(source, pin)
        words, redirects, changed = materialize(source, original, directory, output, args.work / "target")
        check_delta(name, label, changed)
        if first is None:
            first = words
        require(words == first, f"{name} changed command or input order")
        dest = directory / label
        run = subprocess.run([args.snapshot, "run-edits", dest, driver, *words], cwd=directory,
                             capture_output=True, text=True, timeout=args.timeout, check=True)
        route, fallback = edits.check_route(label, run.stderr, False)
        if label == "leaf" or label == "dependency" and name == SNAPSHOT:
            require(route == "replace-link", f"{name} {label} needs a replacement: {run.stderr}")
        digest = run.stdout.strip()
        saved = pinned(dest, digest)
        edits.check_observations(original, saved, redirects, {})
        require(saved["output_sha256"] == sha256_file(output), "unsealed incremental output")
        if route == "startup":
            baseline = None
        row = cargo.capture.survey.replay(name, dest, digest, args, after=baseline)
        require(row["status"] == "verified" and not row["blockers"], f"{label} {row}")
        row.update(stage=label, route=route, changed=changed, output_sha256=saved["output_sha256"],
                   cargo_pin=pin, fallback=fallback)
        if label in CHANGES:
            row["stale"] = reject_predecessor(args, previous, dest, baseline)
        elif previous:
            require(row["output_sha256"] == history[-1]["output_sha256"], "null link changed image")
        exercise(output, name, label, probe)
        if route == "startup":
            baseline = (dest, digest)
        previous = dest
        history.append(row)
        print(name, label, route, row["diagnostic"].splitlines()[0], flush=True)
    return history


def verify(args, outputs):
    root = args.work / "workspace"
    root.mkdir()
    for file in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml"):
        shutil.copyfile(ROOT / file, root / file)
    for tree in ("crates", "third-party"):
        shutil.copytree(ROOT / tree, root / tree, symlinks=True)
    probe = args.work / "probe"
    probe.mkdir()
    (probe / "manifest.json").write_text("{}")
    driver, env = cargo.setup(args.work, args)
    report = dict(driver_sha256=sha256_file(driver), validator_sha256=sha256_file(args.validator), stages=[])
    targets = [word for package in sorted(BINS | {"bald-validate-capture"}) for word in ("-p", package)]
    targets.extend(["--bins", "--example", SNAPSHOT])
    previous = None
    consumers = {name: {} for name in CONSUMERS}
    for label in edits.STAGES[1:]:
        if label in CHANGES:
            file, old, new = CHANGES[label]
            path = root / "crates" / file
            source = path.read_text()
            require(source.count(old) == 1, f"missing edit site {file}")
            path.write_text(source.replace(old, new))
        links = args.work / ("links-" + label)
        records = cargo.compile_targets(root, links, env, targets)
        programs = cargo.native_artifacts(records, previous)
        libs = [r for r in records if r["reason"] == "compiler-artifact" and r["target"]["kind"] in (["lib"], ["rlib"])]
        libraries = {r["target"]["name"] for r in libs if not r["fresh"]}
        archives = {Path(f): (r["target"]["name"], sha256_file(Path(f)))
                    for r in libs for f in r["filenames"] if f.endswith(".rlib")}
        archive, = [p for p, (lib, _) in archives.items() if lib == "bald_validate_capture"]
        active = check_stage(label, programs, libraries)
        stage = dict(stage=label, driver_sha256=report["driver_sha256"], links=[], libraries=sorted(libraries),
                     cached=len(programs) - len(active), capture_rlib_sha256=archives[archive][1])
        captured = cargo.check(links, driver, active, stage, args)
        require(all(row.get("controls") for row in stage["links"]), f"unchecked link in {label}")
        for file in programs:
            if file.name not in consumers:
                continue
            history = consumers[file.name]
            if file in captured:
                if history:
                    old = next(reversed(history.values()))
                    row, = [r for r in stage["links"] if r["target"] == file.name]
                    row["stale"] = reject_predecessor(args, old[0], captured[file][0])
                    if label == "dependency":
                        row["stale_archive"] = reject_old_archive(args, old, captured[file], archive)
                history[label] = captured[file]
            elif label in ("noop", "restart"):
                history[label] = next(reversed(history.values()))
            check_archives(history, archives, file.name)
            exercise(file, file.name, label, probe)
        previous = programs
        report["stages"].append(stage)
    report["incremental"] = {name: incremental(args, driver, outputs / name, probe, name, consumers[name])
                             for name in sorted(consumers)}
    require(report["validator_sha256"] == sha256_file(args.validator), "validator changed")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "snapshot", "validator", "json"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--output-dir", type=Path, help="parent for temporary incremental outputs, must allow edits")
    parser.set_defaults(package=None, timeout=600, runs=0, share_inputs=False, replay_only=False)
    args = parser.parse_args()
    args.snapshot = args.snapshot.resolve(strict=True)
    with tempfile.TemporaryDirectory() as work, tempfile.TemporaryDirectory(dir=args.output_dir) as outputs:
        args.work = Path(work).resolve()
        report = verify(args, Path(outputs).resolve())
    save_json(args.json, report)
    print(sum(len(r["links"]) for r in report["stages"]), "Cargo links and",
          sum(map(len, report["incremental"].values())), "incremental publications checked")


if __name__ == "__main__":
    main()
