#!/usr/bin/env python3
"""Replay a trusted Cargo capture, then test incremental Rust final links.

The edit profile regenerates the application's code as one object and keeps
the captured runtime, compiler support objects, libraries and argument order.
After the cold link each snapshot can share unchanged predecessor blobs.
Use only your own capture-validator-cargo.py output with a trusted driver,
compiler, SDK and work directory. This script builds and executes programs.
"""
import argparse
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

from script_support import load_script, save_json, sha256_file
from static_elf_verification import require

survey = load_script("validator-corpus.py")
ROOT = Path(__file__).resolve().parents[1]
STAGES = ("original", "cold", "noop", "leaf", "dependency", "restart")
EDITS = {
    "bald": ("bald-args-gnu-defaults", "lib.rs", "Binutils compatible) 2.44", "Binutils compatible) 2.45"),
    "bald-lto-build": ("bald-lto-build-lib", "options.rs", "unknown option {name}", "invalid option {name}"),
}


def members(path):
    names = subprocess.check_output(["ar", "t", path], text=True, timeout=30).splitlines()
    objects = [name for name in names if name.endswith(".o")]
    require(objects and len(set(objects)) == len(objects), f"ambiguous native members: {path}")
    return {name: hashlib.sha256(subprocess.check_output(["ar", "p", path, name], timeout=30)).hexdigest()
            for name in objects}


def cargo_identity(dep, libs, env, bootstrap_macros):
    # Recover the Rust crate disambiguator using just this small dependency
    # graph. Before trusting the spelling we compare the actual code members.
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp)
        env = dict(env, CARGO_TARGET_DIR=tmp, CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0")
        flags = ["--offline", "--locked", "--lib", "--color", "never", "--package"]
        if bootstrap_macros:
            # This host tool is absent from the final native link.
            subprocess.run(["cargo", "build", "--quiet", *flags, "bytemuck_derive"], cwd=ROOT, env=env,
                           timeout=300, check=True)
            macro, = target.rglob("libbytemuck_derive-*.so")
            shutil.copy2(macro, libs / macro.name)
        log = subprocess.check_output(["cargo", "rustc", "-vv", *flags, dep], cwd=ROOT, env=env,
                                      stderr=subprocess.STDOUT, text=True, timeout=300)
        crate = dep.replace("-", "_")
        pattern = rf" --crate-name {crate} .*? -C metadata=([0-9a-f]+) -C extra-filename=(-[0-9a-f]+) "
        identity, = re.findall(pattern, log)
        return identity


def helper_edit(source):
    marker = 'env!("CARGO_PKG_VERSION")'
    require(source.count(marker) == 1 and "edited_version" not in source, "unexpected version definition")
    return (source.replace(marker, "edited_version()")
            + '\n#[inline(never)]\nfn edited_version() -> &\'static str { env!("CARGO_PKG_VERSION") }\n')


def prepare(args, original):
    work = args.work
    dep, filename, old, new = EDITS[args.package]
    libs = work / "libs"
    libs.mkdir()
    for f in original["files"]:
        path = Path(f["path"])
        if f["sha256"] and path.suffix == ".rlib" and "rustlib" not in path.parts:
            (libs / path.name).symlink_to(args.capture / f["sha256"])
    env = {k: v for k, v in os.environ.items()
           if k not in ("CARGO_ENCODED_RUSTFLAGS", "RUSTFLAGS") and not k.startswith("BALD_")}
    metadata, extra = cargo_identity(dep, libs, env, args.package == "bald")
    shutil.copyfile(ROOT / "rust-toolchain.toml", work / "rust-toolchain.toml")

    def compiler(package):
        source = Path("crates") / package
        shutil.copytree(ROOT / source / "src", work / source / "src")
        manifest = tomllib.loads((ROOT / source / "Cargo.toml").read_text())
        version = manifest["package"]["version"]
        require(version == "1.0.0" or package == dep, f"update leaf version edit for {version}")
        cmd = ["rustc", "--crate-name", package.replace("-", "_"), "--edition=2024",
               "-Cembed-bitcode=no", "-Cstrip=debuginfo", "-Ldependency=" + str(libs)]
        direct = list(manifest["dependencies"])
        if package == "bald":
            direct.extend(["libc", "mold-mimalloc-sys"])
        for name in direct:
            crate = name.replace("-", "_")
            lib, = libs.glob("lib" + crate + "-*.rlib")
            cmd.extend(["--extern", crate + "=" + str(lib)])
        return cmd, dict(env, CARGO_PKG_VERSION=version), source / "src"

    from concurrent.futures import ThreadPoolExecutor

    new_version = "1.0.1+incremental.validation.20261213" if args.grow_leaf else "1.0.1"

    def build_leaf():
        cmd, variables, src = compiler(args.package)
        leaf = work / src / "main.rs"
        source = leaf.read_text()
        for label, version in [("base", "1.0.0"), ("edited", new_version)]:
            if args.edit_function:
                helper = (label == "edited") == (args.edit_function == "add")
                leaf.write_text(helper_edit(source) if helper else source)
            subprocess.run([*cmd, "--crate-type=bin", "--emit=obj", "-o", label + ".o", src / "main.rs"],
                           cwd=work, env=dict(variables, CARGO_PKG_VERSION=version), check=True, timeout=120)
        require(sha256_file(work / "base.o") != sha256_file(work / "edited.o"), "leaf edit did not change code")

    def build_dep():
        cmd, variables, src = compiler(dep)
        archive = "lib" + dep.replace("-", "_") + extra + ".rlib"
        before = members(libs / archive)
        for label in ["base", "edited"]:
            if label == "edited":
                path = work / src / filename
                source = path.read_text()
                require(old in source, "missing dependency edit site")
                path.write_text(source.replace(old, new))
            subprocess.run([*cmd, "--crate-type=lib", "--emit=metadata,link", "-Cmetadata=" + metadata,
                            "-Cextra-filename=" + extra, "--out-dir", label, src / "lib.rs"],
                           cwd=work, env=variables, check=True, timeout=120)
            actual = members(work / label / archive)
            require(before.keys() == actual.keys() and (actual == before) == (label == "base"),
                    f"{label} native members disagree with edit contract")
        return archive

    with ThreadPoolExecutor(max_workers=2) as pool:
        leaf_fut = pool.submit(build_leaf)
        dep_fut = pool.submit(build_dep)
        leaf_fut.result()
        archive = dep_fut.result()
    (work / "driver").mkdir()
    (work / "driver/ld.bfd").symlink_to(args.linker)
    names = ("base.o", "edited.o", "libs/" + archive, "edited/" + archive)
    return dict(archive=archive, version=new_version, artifacts={name: sha256_file(work / name) for name in names})


def arguments(args, original, archive):
    # Collapse only the application's numbered codegen units. Keep symbols.o
    # and rustc's allocation shim separate. Every other lookup is compared
    # byte-for-byte by digest after capturing the new link.
    words = original["record"]["argv"]
    require(Path(original["driver"]).name == "ld.bfd" and words.count("-o") == 1
            and words.count("--no-incremental") == words.count("--no-fork") == 1,
            "expected the capture-validator-cargo.py profile")
    output = "ld.bfd" if args.package == "bald" else args.package
    if args.output_dir:
        output = str(args.output_dir / output)
    prefix = args.package.replace("-", "_") + "."
    files = {f["path"]: f["sha256"] for f in original["files"] if f["sha256"]}
    # Admit only the expected cc driver vocabulary. Reconstruct the new
    # command from checked operands and never use the captured executable.
    options = set(("--build-id --eh-frame-hdr -m elf_x86_64 --hash-style=gnu --as-needed "
                   "-dynamic-linker -pie -o -Bstatic -Bdynamic -lgcc_s -lutil -lrt -lpthread "
                   "-lm -ldl -lc -z noexecstack --gc-sections relro now --strip-debug --no-fork").split())
    sdk = {"ld-linux-x86-64.so.2", "Scrt1.o", "crti.o", "crtbeginS.o", "crtendS.o", "crtn.o"}
    commands = []
    redirects = {}
    out = words.index("-o") + 1
    for i, word in enumerate(words):
        path = Path(word)
        if i == out:
            commands.append(output)
        elif word == "--no-incremental":
            commands.extend(["--incremental", "--stats"])
        elif word in files and path.name.startswith(prefix) and re.search(r"-cgu\.\d+\.rcgu\.o$", path.name):
            if "main.o" in commands:
                redirects[word] = None
                continue
            commands.append("main.o")
            redirects[word] = args.work / "main.o"
        elif word in files and path.name == archive:
            commands.append(archive)
            redirects[word] = args.work / archive
        elif word in files and (path.suffix == ".rlib" or path.name == "symbols.o" or path.name.endswith(".rcgu.o")):
            redirects[word] = args.capture / files[word]
            commands.append(str(redirects[word]))
        else:
            require(word in options or word.startswith("-L/")
                    or (word in files and path.is_absolute() and path.name in sdk)
                    or (args.package == "bald" and re.fullmatch("--export-dynamic-symbol=[a-z0-9_]+", word)),
                    f"unexpected cc argument {word!r}")
            commands.append(word)
    require("main.o" in commands and commands.count(archive) == 1, "missing application or dependency")
    return output, commands, redirects


def check_observations(original, saved, redirects, expected):
    rows = []
    for f in original["files"]:
        path = redirects.get(f["path"], f["path"])
        # A script may probe cwd before its configured search path.
        if f["sha256"] is None and Path(path).parent == Path(original["record"]["cwd"]):
            path = Path(saved["record"]["cwd"]) / Path(path).name
        if path is not None:
            rows.append(dict(path=str(path), sha256=expected.get(path, f["sha256"])))
    require(saved["files"] == rows, "changed input, missing candidate or search order")
    require(saved["driver_sha256"] == original["driver_sha256"], "changed linker")


def exercise(app, name, version, dependency):
    text = subprocess.check_output([app, "--version"], text=True, timeout=30)
    require(version in text, text)
    if name == "bald":
        require(("2.45" if dependency else "2.44") in text, text)
    else:
        probe = subprocess.run([app, "--bad-option"], capture_output=True, text=True, timeout=30)
        reason = "invalid option" if dependency else "unknown option"
        require(probe.returncode == 1 and reason in probe.stderr, str(probe))
    return text.strip()


def replacement_reason(stderr):
    # A generic patch failure can hide why re-placement was declined.
    detail = re.search(r"^bald: incremental re-place (declined|not tried): (.+)$", stderr, re.M)
    if detail:
        return dict(outcome=detail[1], reason=detail[2])


def check_route(label, stderr, share_inputs):
    routes = re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", stderr, re.M)
    # The two-stage ELF driver can time startup before it tries a fast
    # relink. A full link continues into input expansion instead.
    if len(routes) == 2 and routes[0] == "startup" and routes[1] != "startup":
        require(not re.search(r"^bald:\s+expand:", stderr, re.M), stderr)
        routes.pop(0)
    route, = routes
    decline = re.search(r"^bald: fast relink declined: (.+)$", stderr, re.M)
    fallback = decline.group(1) if decline else None
    require(route_allowed(label, route, fallback, share_inputs), stderr)
    return route, fallback


def route_allowed(label, route, fallback, share_inputs):
    if fallback and route != "startup":
        return False
    if label == "cold":
        return route == "startup"
    if label == "noop" or label == "restart" and not share_inputs:
        return route == "null-link"
    if route == "startup":
        return bool(fallback)
    if label == "restart":
        return route == "null-link"
    return route in ("patch-link", "replace-link")


def check_function_edit(direction, before, after, *, expect_fallback=False):
    # These are different claims. Never infer the expectation from the
    # observed route or treat a full link as a successful replacement.
    expected = "startup" if expect_fallback else "replace-link"
    require(after["route"] == expected,
            f"structural edit required {expected}, got {after['route']} ({after.get('fallback') or 'no decline'})")
    if expect_fallback:
        require(after.get("fallback"), "missing full-link decline reason")
        require(after.get("stale", {}).get("status") == "contradiction", "missing stale fallback control")

    def count(stage):
        row = stage["validation"]
        match = re.search(r"(\d+) unwind records,", row["diagnostic"])
        require(row["status"] == "verified" and match, "missing validated unwind count")
        return int(match[1])

    delta = count(after) - count(before)
    require(delta == {"add": 1, "remove": -1}[direction], f"unexpected unwind count change: {delta}")


def check_publication(report, stage, current, previous):
    """Check that the sequence of individually sealed links is the claimed experiment."""
    label = stage["stage"]
    if label == "original":
        return
    origin = report["origin"]
    require(current["driver_sha256"] == origin["linker_sha256"], f"{label}: different linker")
    # Older pinned histories omit the sharing flag and the decline text on
    # a full edit. Their manifests still show exactly which operand changed.
    legacy = "share_inputs" not in origin
    decline = stage.get("fallback") or (legacy and stage["route"] == "startup" and label in ("leaf", "dependency"))
    require(route_allowed(label, stage["route"], decline, origin.get("share_inputs", True)),
            f"{label}: inconsistent link route")
    prepared = report.get("prepared", {})
    archive = prepared.get("archive", report.get("dependency"))
    require(archive and Path(archive).name == archive, f"{label}: missing dependency name")
    cwd = Path(current["record"]["cwd"])
    # Use the recorded paths even after moving the capture. Never open those paths.
    inputs = {}
    for name in ("main.o", archive):
        path = str(cwd / name)
        matches = [f["sha256"] for f in current["files"] if f["path"] == path]
        require(len(matches) == 1 and matches[0], f"{label}: missing or repeated input {name}")
        inputs[path] = matches[0]
    if prepared or not legacy:
        hashes = prepared["artifacts"]
        main = "base.o" if label in ("cold", "noop") else "edited.o"
        lib = ("edited/" if label in ("dependency", "restart") else "libs/") + archive
        require(inputs == {str(cwd / "main.o"): hashes[main], str(cwd / archive): hashes[lib]},
                f"{label}: wrong edited inputs")
    if label == "cold":
        return
    expected = previous.copy()
    if label in ("leaf", "dependency"):
        changed = str(cwd / ("main.o" if label == "leaf" else archive))
        expected["files"] = [dict(f, sha256=inputs[changed]) if f["path"] == changed else f
                             for f in previous["files"]]
        require(expected["files"] != previous["files"], f"{label}: missing input change")
        require(current["output_sha256"] != previous["output_sha256"], f"{label}: unchanged output")
    # A full restart may choose a new layout. A no-op must preserve the image.
    if stage["route"] != "null-link":
        expected["output_sha256"] = current["output_sha256"]
    require(current == expected, f"{label}: unexpected command, input or image change")


def stable_inputs(args, redirects):
    return sorted({p for p in redirects.values() if p is not None and p.parent == args.capture})


def input_identity(paths):
    # A hard link changes ctime even when mtime and the bytes stay fixed.
    digest = hashlib.sha256()
    for path in paths:
        s = path.stat()
        digest.update(f"{path.name} {s.st_dev} {s.st_ino} {s.st_ctime_ns} {s.st_mtime_ns}\n".encode())
    return digest.hexdigest()


def prelink(args, paths):
    # Make all links before the first incremental run, including those
    # needed to try stale images during a partially completed history.
    for name in (*STAGES[1:], "control"):
        directory = args.work / ".prelinked" / name
        directory.mkdir(parents=True)
        for blob in paths:
            os.link(blob, directory / blob.name)
    return input_identity(paths)


def publish(args, original, prepared, label, previous):
    work = args.work
    archive = prepared["archive"]
    output, words, redirects = arguments(args, original, archive)
    leaf = label in ("leaf", "dependency", "restart")
    dependency = label in ("dependency", "restart")
    expected = {}
    for path, source, changed in [
        (work / "main.o", "edited.o" if leaf else "base.o", "leaf"),
        (work / archive, ("edited/" if dependency else "libs/") + archive, "dependency"),
    ]:
        if label in ("cold", changed):
            pending = work / "input.tmp"
            with pending.open("xb") as target, (work / source).open("rb") as current:
                shutil.copyfileobj(current, target)
            pending.replace(path)
        expected[path] = prepared["artifacts"][source]
        require(not path.is_symlink() and sha256_file(path) == expected[path], f"{label}: stale {path}")
    dest = work / label
    driver = work / "driver/ld.bfd"
    require(driver.resolve(strict=True) == args.linker, "changed driver path")
    mode = ["run", dest] if label == "cold" else ["run-shared", dest, previous]
    if args.share_inputs:
        staged = work / ".prelinked" / label
        paths = stable_inputs(args, redirects)
        require(input_identity(paths) == prepared["identity"], "active input timestamps changed before link")
        require(all(p.samefile(staged / p.name) for p in paths), "missing reserved input")
        mode = ["run-prelinked", staged, previous]
    link = [args.snapshot, *mode, driver, *words]
    run = subprocess.run(link, cwd=work, capture_output=True, text=True, timeout=600)
    require(run.returncode == 0, f"{label}: {run.stderr}")
    if args.share_inputs:
        require(input_identity(paths) == prepared["identity"], "active input timestamps changed during link")
        staged.rename(dest)
    route, fallback = check_route(label, run.stderr, args.share_inputs)
    pin = run.stdout.strip()
    require(pin == sha256_file(dest / "manifest.json"), f"{label}: bad pin")
    saved = json.loads((dest / "manifest.json").read_bytes())
    check_observations(original, saved, redirects, expected)
    require(saved["output_sha256"] == sha256_file(work / output), f"{label}: unsealed output")
    version = prepared.get("version", "1.0.1") if leaf else "1.0.0"
    text = exercise(work / output, args.package, version, dependency)
    stage = dict(stage=label, route=route, pin=pin, version=text)
    if fallback:
        stage["fallback"] = fallback
        if detail := replacement_reason(run.stderr):
            stage["replacement"] = detail
    if args.package == "bald":
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            stage["probe_sha256"] = load_script("capture-validator-cargo.py").compare(Path(tmp), driver, work / output)
    return stage


def stale_control(args, previous, current, *, after=None):
    # Re-pin the current inputs against the preceding output. Use another
    # directory and never modify a hard-linked blob or the real manifest.
    before = json.loads((previous / "manifest.json").read_bytes())
    now = json.loads((current / "manifest.json").read_bytes())
    old = before["output_sha256"]
    require(old != now["output_sha256"], "unchanged image despite edit")
    with ExitStack() as cleanup:
        if args.share_inputs:
            stale = args.work / ".prelinked/control"
        else:
            root = args.work.parent if args.replay_only else args.work
            stale = Path(cleanup.enter_context(tempfile.TemporaryDirectory(dir=root)))
        links = {f["sha256"]: current for f in now["files"] if f["sha256"]}
        links[old] = previous
        for digest, directory in links.items():
            dest = stale / digest
            if dest.exists():
                require(dest.samefile(directory / digest), "wrong prelinked control input")
            else:
                os.link(directory / digest, dest)
                cleanup.callback(dest.unlink)
        now["output_sha256"] = old
        manifest = stale / "manifest.json"
        save_json(manifest, now)
        cleanup.callback(manifest.unlink)
        return survey.replay(current.name + "-stale", stale, sha256_file(manifest), args, after=after)


def baseline(args, stages, label, *, growing=False):
    # Structural edits release text slots and can resize the unwind index.
    # A growing version string releases its previous read-only slot.
    # A replaced self-link dependency can leave an old merged atom.
    if label not in ("leaf", "dependency", "restart"):
        return None
    # A full link is independent of all retired storage. Supplying cold
    # slots here could justify stale bytes even after the layout was reset.
    if label == "restart" and stages[STAGES.index("restart")]["route"] != "null-link":
        return None
    if label != "leaf" and stages[STAGES.index("dependency")]["route"] == "startup":
        return None
    cold = args.work / "cold", stages[STAGES.index("cold")]["pin"]
    if growing and stages[STAGES.index("leaf")]["route"] == "replace-link":
        return cold
    if args.package != "bald" or label not in ("dependency", "restart"):
        return None
    if stages[STAGES.index("dependency")]["route"] != "replace-link":
        return None
    # A full leaf changes the original slot and table geometry. Only its
    # sealed output can justify the following dependency replacement.
    leaf = stages[STAGES.index("leaf")]
    if leaf["route"] == "startup":
        return args.work / "leaf", leaf["pin"]
    return cold


def history(args):
    # Serialise checkpoint updates with active publications on Linux.
    import fcntl
    require(not args.work.is_relative_to(args.capture), "keep work outside the immutable original")
    if args.replay_only:
        return run_stages(args)
    if args.output_dir:
        require(not args.output_dir.is_relative_to(args.capture) and not args.output_dir.is_relative_to(args.work),
                "keep the separate output directory outside the capture and work directories")
        if args.resume:
            require(args.output_dir.is_dir(), "missing output directory on resume")
    if not args.resume:
        args.work.mkdir()
        if args.output_dir:
            args.output_dir.mkdir()
    with (args.work / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        return run_stages(args)


def run_stages(args):
    check = args.work / "history.json"
    if args.replay_only:
        frozen = check.read_bytes()
        require(hashlib.sha256(frozen).hexdigest() == args.replay_only, "history pin mismatch")
        report = json.loads(frozen)
        initial = report["origin"]
        require(initial["package"] == args.package and initial["pin"] == args.pin, "wrong origin")
        require(len(report["stages"]) > STAGES.index(args.through), "missing requested stage")
        report["stages"] = report["stages"][:STAGES.index(args.through) + 1]
        previous_manifest = None
        for label, stage in zip(STAGES, report["stages"]):
            require(stage["stage"] == label, "wrong stage order")
            directory = args.capture if label == "original" else args.work / label
            data = (directory / "manifest.json").read_bytes()
            require(stage["pin"] == hashlib.sha256(data).hexdigest(), f"{label}: bad pin")
            manifest = json.loads(data)
            check_publication(report, stage, manifest, previous_manifest)
            previous_manifest = manifest
        # Keep new observations separate from the externally pinned history.
        report["history_sha256"] = args.replay_only
        check = args.json
    else:
        initial = dict(package=args.package, pin=args.pin, linker_sha256=sha256_file(args.linker),
                       share_inputs=args.share_inputs)
        if args.output_dir:
            initial["output_dir"] = str(args.output_dir)
        if args.grow_leaf:
            initial["grow_leaf"] = True
        if args.edit_function:
            initial["edit_function"] = args.edit_function
        if args.resume:
            report = json.loads(check.read_text())
            require(report["origin"] == initial, "resume requires the original application, pin and driver")
            require(len(report["stages"]) <= STAGES.index(args.through) + 1, "resume must cover all completed stages")
        else:
            report = dict(origin=initial, stages=[])
    if args.expect_function_fallback:
        require(initial.get("edit_function") and STAGES.index(args.through) >= STAGES.index("leaf"),
                "expected fallback requires a function edit through at least leaf")
    if initial.get("edit_function"):
        report["expected_function_route"] = "startup" if args.expect_function_fallback else "replace-link"
    original_bytes = (args.capture / "manifest.json").read_bytes()
    require(hashlib.sha256(original_bytes).hexdigest() == args.pin, "original pin mismatch")
    original = json.loads(original_bytes)
    require(original["driver_sha256"] == initial["linker_sha256"], "expected the original Bald driver")
    # Resume and frozen replay both recheck the whole selected prefix.
    # Never attribute an earlier verdict to a subsequently changed checker.
    report["validator_sha256"] = sha256_file(args.validator)
    for stage in report["stages"]:
        stage.pop("validation", None)
        stage.pop("stale", None)
    previous = args.capture
    previous_manifest = None
    result = 0
    for i, label in enumerate(STAGES[:STAGES.index(args.through) + 1]):
        if i == len(report["stages"]):
            require(not (args.work / label).exists(), "unexpected unrecorded stage")
            if label == "original":
                stage = dict(stage=label, pin=args.pin)
            else:
                if label == "cold":
                    report["prepared"] = prepare(args, original)
                    if args.share_inputs:
                        _, _, redirects = arguments(args, original, report["prepared"]["archive"])
                        report["prepared"]["identity"] = prelink(args, stable_inputs(args, redirects))
                stage = publish(args, original, report["prepared"], label, previous)
            report["stages"].append(stage)
        stage = report["stages"][i]
        require(stage["stage"] == label, "wrong stage order")
        if label == "original":
            require(stage["pin"] == args.pin, "wrong origin pin")
        directory = args.capture if label == "original" else args.work / label
        if not args.replay_only:
            manifest = json.loads((directory / "manifest.json").read_bytes())
            check_publication(report, stage, manifest, previous_manifest)
            previous_manifest = manifest
            save_json(check, report)
        growing = initial.get("grow_leaf") or initial.get("edit_function")
        after = baseline(args, report["stages"], label, growing=growing)
        # Require a second stale control when a structural fallback is
        # followed by an archive edit. The new baseline is the full leaf.
        control_required = args.stale_controls or args.expect_function_fallback
        run_stale = control_required and label in ("leaf", "dependency")
        stale_prior = after
        if run_stale and label == "dependency" and stage["route"] == "startup":
            stale_prior = baseline(args, report["stages"], "leaf", growing=growing)

        if run_stale and getattr(args, "runs", 0) == 0:
            from concurrent.futures import ThreadPoolExecutor

            with ThreadPoolExecutor(max_workers=2) as pool:
                row_fut = pool.submit(survey.replay, label, directory, stage["pin"], args, after=after)
                ctrl_fut = pool.submit(stale_control, args, previous, directory, after=stale_prior)
                row = row_fut.result()
                ctrl_result = None
                ctrl_exc = None
                try:
                    ctrl_result = ctrl_fut.result()
                except Exception as exc:
                    ctrl_exc = exc
        else:
            row = survey.replay(label, directory, stage["pin"], args, after=after)
            ctrl_result = None
            ctrl_exc = None
        require(sha256_file(args.validator) == report["validator_sha256"], "validator changed during replay")
        stage["validation"] = row
        if check:
            save_json(check, report)
        print(label, stage.get("route", "original capture"), row["status"], row.get("diagnostic", ""), flush=True)
        if row["status"] == "unsupported" and "error" not in row:
            result = 2
        elif row["status"] != "verified" or row["blockers"]:
            return 1
        if row["status"] == "verified" and run_stale:
            if ctrl_exc is not None:
                raise ctrl_exc
            control = stage["stale"] = (
                ctrl_result if ctrl_result is not None
                else stale_control(args, previous, directory, after=stale_prior)
            )
            require(sha256_file(args.validator) == report["validator_sha256"], "validator changed during control")
            if check:
                save_json(check, report)
            print(label, "stale image", control["status"], control.get("diagnostic", ""), flush=True)
            if control["status"] != "contradiction" or "error" in control:
                return 1
        # A fallback can still produce a valid image. Keep its stale control
        # in the report even when the requested replacement did not occur.
        if row["status"] == "verified" and label == "leaf" and initial.get("edit_function"):
            check_function_edit(initial["edit_function"], report["stages"][i - 1], stage,
                                expect_fallback=args.expect_function_fallback)
        previous = directory
    if args.through in ("dependency", "restart"):
        edits = [s for s in report["stages"] if s["stage"] in ("leaf", "dependency")]
        require(any(s["route"] in ("patch-link", "replace-link") for s in edits), "both edits fell back")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--capture", type=Path, required=True)
    parser.add_argument("--pin", required=True)
    parser.add_argument("--package", choices=EDITS, required=True)
    parser.add_argument("--linker", type=Path)
    parser.add_argument("--snapshot", type=Path)
    parser.add_argument("--validator", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True, help="new directory beside the frozen inputs")
    parser.add_argument("--output-dir", type=Path,
                        help="new directory for the live executable and cache on a filesystem supporting in-place edits")
    parser.add_argument("--through", choices=STAGES, default=STAGES[-1])
    parser.add_argument("--grow-leaf", action="store_true", help="increase the linked version string by 32 bytes")
    parser.add_argument("--edit-function", choices=("add", "remove"),
                        help="introduce or remove a non-inlined Rust version helper during the leaf edit")
    parser.add_argument("--expect-function-fallback", action="store_true",
                        help="require a declined replacement, validated full link and stale control at the function edit")
    parser.add_argument("--resume", action="store_true", help="recheck completed stages and continue the history")
    parser.add_argument("--replay-only", metavar="HISTORY_SHA256",
                        help="validate frozen stages with an externally pinned history.json, without relinking")
    parser.add_argument("--json", type=Path, help="separate report for --replay-only")
    parser.add_argument("--share-inputs", action="store_true",
                        help="preallocate links to the original input blobs before the incremental history")
    parser.add_argument("--stale-controls", action="store_true", help="pair each verified edit with the old output")
    parser.add_argument("--runs", type=int, default=0, help="timing samples per metric and stage, default untimed")
    parser.set_defaults(timeout=600, max_ms=None, max_rss_kib=None)
    args = parser.parse_args()
    if args.runs < 0:
        parser.error("--runs must be nonnegative")
    if args.expect_function_fallback and not (args.replay_only or args.edit_function):
        parser.error("--expect-function-fallback requires --edit-function or a frozen helper edit")
    args.work = args.work.resolve()
    if args.output_dir:
        args.output_dir = args.output_dir.resolve()
    if args.replay_only is not None:
        if not re.fullmatch("[0-9a-f]{64}", args.replay_only):
            parser.error("--replay-only requires a trusted SHA-256 digest of history.json")
        if (args.resume or args.share_inputs or args.linker or args.snapshot or args.grow_leaf
                or args.edit_function or args.output_dir):
            parser.error("--replay-only takes no link or resume options")
    elif not args.linker or not args.snapshot or args.json:
        parser.error("linking requires --linker and --snapshot, and writes its report to WORK/history.json")
    for field in ("capture", "linker", "snapshot", "validator"):
        if path := getattr(args, field):
            setattr(args, field, path.resolve(strict=True))
    if args.json:
        args.json = args.json.resolve()
        if args.json.is_relative_to(args.work) or args.json.is_relative_to(args.capture):
            parser.error("keep --json outside the original and the frozen history")
    raise SystemExit(history(args))


if __name__ == "__main__":
    main()
