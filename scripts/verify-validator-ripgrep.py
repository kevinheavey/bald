#!/usr/bin/env python3
"""Check trusted ripgrep builds and incremental links across reversible edits."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from script_support import load_script, save_json, sha256_file
from static_elf_verification import require

graph = load_script("verify-validator-cargo-graph.py")
cargo = graph.cargo
SCRIPTS = {"anyhow", "crossbeam-utils", "libc", "ripgrep", "serde", "serde_json"}
LIBS = {"grep_cli", "grep"}
LEAF = ("crates/core/flags/hiargs.rs", "one pattern to execute a search", "one pattern to perform a search")
DEPENDENCY = ("grep-cli/src/human.rs", '"K" => value.checked_mul(1 << 10)', '"K" => value.checked_mul(1_000)')
EDITS = {"leaf": LEAF, "dependency": DEPENDENCY, "restore-dependency": DEPENDENCY, "restore-leaf": LEAF}
# Isolate a release string change without editing any Rust source.
BASE_REVISION = "bd05712fdb"
REVISIONS = {"revision": "cc20397ea6", "restore-revision": BASE_REVISION}
STATS = ("crates/core/main.rs", "files contained matches", "files featuring matches")
PATCH_EDITS = {"stats": STATS, "restore-stats": STATS}


def stage_names(release, patch=False):
    if patch:
        return ["cold", "noop", *PATCH_EDITS, "restart"]
    return ["cold", "noop", *(REVISIONS if release else ()), *EDITS, "restart"]


def stable_name(name):
    # rustc assigns a fresh session suffix even to reused incremental codegen
    # units. Preserve the unit identity and check for collisions in materialize.
    match = re.fullmatch(r"(rg\.[a-z0-9]{25})\.[a-z0-9]{7}\.rcgu\.o", name)
    return match[1] + ".rcgu.o" if match else name


def exercise(app, label, samples, release):
    if release:
        revision = REVISIONS.get(label, BASE_REVISION)
        version = subprocess.check_output([app, "-V"], text=True, timeout=30)
        require(f"(rev {revision})" in version, f"wrong revision in {version}")
    if label in PATCH_EDITS:
        out = subprocess.check_output([app, "--no-config", "--stats", "rg"], input="rg\n", text=True, timeout=30)
        expected = STATS[2] if label == "stats" else STATS[1]
        require(f"1 {expected}" in out.splitlines(), f"{label} wrong match count {out}")
    cargo.capture.check_search(app)
    diagnostic = LEAF[2] if label in ("leaf", "dependency", "restore-dependency") else LEAF[1]
    run = subprocess.run([app, "--no-config"], input="", text=True, capture_output=True, timeout=30)
    require(run.returncode == 2 and diagnostic in run.stderr, f"{label} unexpected diagnostic {run}")
    # ripgrep applies the limit during directory traversal. The middle
    # file distinguishes 1,024 bytes from the edited dependency's 1,000.
    run = subprocess.run([app, "--no-config", "--max-filesize=1K", "-l", "needle", "."], cwd=samples,
                         input="", text=True, capture_output=True, timeout=30)
    expected = ["./small"] if label == "dependency" else ["./middle", "./small"]
    require(run.returncode == 0 and sorted(run.stdout.splitlines()) == expected, f"{label} wrong size filter {run}")


def prepare(args):
    manifest, digest = cargo.capture.ripgrep_manifest(args.work, args.ripgrep_crate)
    root = manifest.parent
    # Keep Cargo on the same toolchain as Bald in the isolated directory.
    shutil.copyfile(graph.ROOT / "rust-toolchain.toml", root / "rust-toolchain.toml")
    driver, env = cargo.setup(args.work, args)
    del env["CARGO_PROFILE_DEV_DEBUG"]
    # Cargo disables incremental codegen under CI. The dev edit checks
    # require stable codegen units across dependency rebuilds.
    if not args.release:
        env["CARGO_INCREMENTAL"] = "1"
    metadata = subprocess.check_output(
        ["cargo", "metadata", "--locked", "--offline", "--format-version=1",
         "--filter-platform", "x86_64-unknown-linux-gnu"], cwd=root, env=env, timeout=120)
    cli, = [p for p in json.loads(metadata)["packages"] if p["name"] == "grep-cli"]
    shutil.copytree(Path(cli["manifest_path"]).parent, root / "grep-cli")
    (root / ".cargo").mkdir(exist_ok=True)
    config = 'paths = ["grep-cli"]\n'
    if args.release_patch:
        # Keep release optimization but isolate a small reversible edit in
        # its own codegen unit. Leave the published release profile intact.
        env.update(CARGO_INCREMENTAL="1", CARGO_PROFILE_RELEASE_DEBUG="0")
        config += "[profile.release.package.ripgrep]\ncodegen-units = 64\n"
    (root / ".cargo/config.toml").write_text(config)
    return root, driver, env, digest


def inventory(records, programs, label, root):
    app, = [p for p, r in programs.items() if r["kind"] == "bin" and r["target"] == "rg"]
    scripts = [p for p, r in programs.items() if r["kind"] == "custom-build"]
    require(len(programs) == len(scripts) + 1 == len(SCRIPTS) + 1
            and {p.parents[2].name for p in scripts} == SCRIPTS, "unexpected native link inventory")
    active = {p: r for p, r in programs.items() if not r["fresh"]}
    edited = label in EDITS or label in REVISIONS or label in PATCH_EDITS
    expected = programs.keys() if label == "cold" else {app} if edited else set()
    require(active.keys() == expected, f"{label} unexpected native rebuilds {list(active)}")
    libs = [r for r in records if r["reason"] == "compiler-artifact" and r["target"]["kind"] in (["lib"], ["rlib"])]
    cli, = [r for r in libs if r["target"]["name"] == "grep_cli"]
    require(Path(cli["manifest_path"]) == root / "grep-cli/Cargo.toml", "ignored grep-cli override")
    rebuilt = {r["target"]["name"] for r in libs if not r["fresh"]}
    if label != "cold":
        require(rebuilt == (LIBS if EDITS.get(label) == DEPENDENCY else set()), f"{label} rebuilt {rebuilt}")
    archives = {Path(p): (r["target"]["name"], sha256_file(p)) for r in libs for p in r["filenames"]
                if p.endswith(".rlib")}
    return app, active, rebuilt, archives


def check_archives(capture, archives):
    seen = set()
    for row in graph.pinned(*capture)["files"]:
        path = Path(row["path"])
        if path.suffix != ".rlib" or "rustlib" in path.parts:
            continue
        require(path in archives and archives[path][1] == row["sha256"], f"wrong Cargo archive {path}")
        seen.add(archives[path][0])
    require(LIBS <= seen, "missing grep dependency")


def stages(args, root, driver, env, samples, report):
    previous = current = None
    targets = ["--bin", "rg"]
    if args.release:
        targets.append("--release")
        # The tarball has no .git. Avoid an enclosing checkout overriding
        # RIPGREP_BUILD_GIT_HASH via the package's build script.
        env["GIT_CEILING_DIRECTORIES"] = str(root.parent)
    edits = PATCH_EDITS if args.release_patch else EDITS
    for label in stage_names(args.release, args.release_patch):
        if args.release:
            env["RIPGREP_BUILD_GIT_HASH"] = REVISIONS.get(label, BASE_REVISION)
        if label in edits:
            file, old, new = edits[label]
            if label.startswith("restore-"):
                old, new = new, old
            path = root / file
            source = path.read_text()
            require(source.count(old) == 1, f"missing edit site {file}")
            path.write_text(source.replace(old, new))
        links = args.work / ("links-" + label)
        records = cargo.compile_targets(root, links, env, targets)
        programs = cargo.native_artifacts(records, previous)
        app, active, rebuilt, archives = inventory(records, programs, label, root)
        stage = dict(stage=label, driver_sha256=report["driver_sha256"], links=[], libraries=sorted(rebuilt),
                     cached=len(programs) - len(active), output_sha256=programs[app]["sha256"])
        captured = cargo.check(links, driver, active, stage, args)
        require(all(r.get("controls") for r in stage["links"]), f"unchecked link in {label}")
        if app in captured:
            if current:
                row, = stage["links"]
                row["stale"] = graph.reject_predecessor(args, current[0], captured[app][0])
                if EDITS.get(label) == DEPENDENCY:
                    archive, = [p for p, (name, _) in archives.items() if name == "grep_cli"]
                    row["stale_archive"] = graph.reject_old_input(args, current, captured[app], archive, "contradiction:")
                # Only one prior Cargo link is needed, even for large debug builds.
                shutil.rmtree(current[0].parent.parent)
            current = captured[app]
        check_archives(current, archives)
        exercise(app, label, samples, args.release)
        report["stages"].append(stage)
        previous = programs
        yield label, current


def check_delta(row, release):
    label, changed = row["stage"], row["changed"]
    if label in PATCH_EDITS:
        require(len(changed) == 1 and changed[0].startswith("rg.") and changed[0].endswith(".rcgu.o"),
                f"{label} expected one changed object, got {changed}")
        require(row["route"] in ("patch-link", "replace-link"), f"{label} expected incremental release link")
        return
    if label not in EDITS and label not in REVISIONS:
        require(not changed, f"{label} unexpected changed inputs {changed}")
        return
    archives = [p for p in changed if p.startswith("lib") and p.endswith(".rlib")]
    objects = [p for p in changed if p.startswith("rg.") and p.endswith(".rcgu.o")]
    dependency = EDITS.get(label) == DEPENDENCY
    expected = LIBS if dependency else set()
    require(len(archives) == len(expected) and {p[3:].rsplit("-", 1)[0] for p in archives} == expected
            and len(archives) + len(objects) == len(changed), f"{label} unexpected inputs {changed}")
    if not dependency:
        require(objects, "missing changed rg codegen unit")
    if release and row["route"] == "startup":
        detail = row.get("replacement", {})
        match = re.search(r"InspectionBytePolicy \{ bytes: (\d+), limit: (\d+) \}", detail.get("reason", ""))
        require(detail.get("outcome") == "not tried" and match and int(match[1]) > int(match[2]) > 0,
                f"{label} unexpected release fallback {detail}")
    else:
        require(row["route"] in ("patch-link", "replace-link"), f"{label} expected an edited image")
    if not release:
        require(len(objects) == (0 if dependency else 1), f"{label} unexpected dev objects {objects}")


def edit_routes(rows, release, patch):
    # A null link, restart or cold link cannot establish support for an edit.
    changed = [row for row in rows if row["stage"] not in ("cold", "noop", "restart")]
    require([r["stage"] for r in changed] == stage_names(release, patch)[2:-1], "incomplete ripgrep edit evidence")
    routes = {"patch-link": [], "replace-link": [], "fallback": {}}
    for row in changed:
        stage = row["stage"]
        check_delta(row, release)
        if row["route"] == "startup":
            routes["fallback"][stage] = row["replacement"]["reason"]
        else:
            routes[row["route"]].append(stage)
    return routes


def check_restored(stages, release=False, patch=False):
    # Compare Cargo's ordinary links. A valid incremental layout can
    # still retain released slots after all source changes are undone.
    require([s["stage"] for s in stages] == stage_names(release, patch), "incomplete ripgrep history")
    digests = {s["stage"]: s["output_sha256"] for s in stages}
    if patch:
        require(digests["restore-stats"] == digests["cold"] != digests["stats"], "wrong stats reversal")
        return
    if release:
        require(digests["restore-revision"] == digests["cold"] != digests["revision"], "wrong revision reversal")
    require(digests["restore-dependency"] == digests["leaf"], "dependency reversal changed the leaf build")
    require(digests["restore-leaf"] == digests["cold"], "source reversal changed the cold build")


def verify(args, output):
    root, driver, env, digest = prepare(args)
    profile = "release-patch" if args.release_patch else "release" if args.release else "dev"
    report = dict(profile=profile, source_sha256=digest, driver_sha256=sha256_file(driver),
                  validator_sha256=sha256_file(args.validator), stages=[], incremental=[])
    samples = args.work / "samples"
    samples.mkdir()
    for name, size in [("small", 1000), ("middle", 1010), ("large", 1025)]:
        (samples / name).write_bytes(b"needle".ljust(size, b"."))
    inputs = stages(args, root, driver, env, samples, report)
    for row in graph.publications(args, driver, output, "rg", inputs, stable_name=stable_name):
        check_delta(row, args.release)
        exercise(output, row["stage"], samples, args.release)
        report["incremental"].append(row)
    check_restored(report["stages"], args.release, args.release_patch)
    report["edit_routes"] = edit_routes(report["incremental"], args.release, args.release_patch)
    require(report["validator_sha256"] == sha256_file(args.validator), "validator changed")
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "snapshot", "validator", "ripgrep-crate", "json"):
        parser.add_argument("--" + name, type=Path, required=True)
    profiles = parser.add_mutually_exclusive_group()
    profiles.add_argument("--release", action="store_true")
    profiles.add_argument("--release-patch", action="store_true",
                          help="require a real optimized edit and reversal with incremental rustc and 64 codegen units")
    parser.add_argument("--output-dir", type=Path, help="parent for temporary incremental output, must allow edits")
    parser.set_defaults(package="ripgrep", timeout=600, runs=0, share_inputs=False, replay_only=False)
    args = parser.parse_args()
    args.release = args.release or args.release_patch
    args.snapshot = args.snapshot.resolve(strict=True)
    with tempfile.TemporaryDirectory() as work, tempfile.TemporaryDirectory(dir=args.output_dir) as outputs:
        args.work = Path(work).resolve()
        report = verify(args, Path(outputs).resolve() / "rg")
    save_json(args.json, report)
    print(report["profile"], sum(len(s["links"]) for s in report["stages"]), "Cargo links and",
          len(report["incremental"]), "publications checked")
    for route, stages in report["edit_routes"].items():
        print(route, len(stages), *stages)


if __name__ == "__main__":
    main()
