#!/usr/bin/env python3
"""Validate each native link in a fresh Cargo build, including proc macros.

Run only on trusted sources. Cargo executes intermediate programs before
this offline check.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from script_support import load_script, save_json, sha256_file
from static_elf_verification import require

capture = load_script("capture-validator-cargo.py")


def setup(work, args):
    driver = work / "ld.bfd"
    driver.symlink_to(args.linker.resolve(strict=True))
    shim = work / "shim"
    shim.mkdir()
    wrapper = shim / "ld.bfd"
    wrapper.write_text("""#!/bin/sh
set -eu
dir=$(mktemp -d "$LINKS/XXXXXXXX")
exec "$SNAPSHOT" run "$dir/image" "$REAL" "$@" > "$dir/pin"
""")
    wrapper.chmod(0o700)
    flags = ["-Clink-self-contained=-linker", "-Clinker=cc", "-Clink-arg=-B" + str(shim) + "/",
             "-Clink-arg=-Wl,--no-incremental,--no-fork", "-Clink-arg=-fno-use-linker-plugin",
             "-Clink-arg=-fuse-ld=bfd"]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("BALD_", "CARGO_PROFILE_"))}
    env.update(CARGO_INCREMENTAL="0", CARGO_PROFILE_DEV_DEBUG="0", CARGO_TARGET_DIR=str(work / "target"),
               CARGO_ENCODED_RUSTFLAGS="\x1f".join(flags), REAL=str(driver),
               SNAPSHOT=str(args.snapshot.resolve(strict=True)))
    return driver, env


def compile_targets(root, links, env, targets):
    links.mkdir()
    command = ["cargo", "build", "--locked", "--offline", "--message-format=json-render-diagnostics", *targets]
    records = subprocess.check_output(command, env=dict(env, LINKS=str(links)), cwd=root, text=True, timeout=3600)
    return list(map(json.loads, records.splitlines()))


def build(work, args):
    driver, env = setup(work, args)
    links = work / "links"
    records = compile_targets(capture.ROOT, links, env, ["-p", args.package, "--bin", args.package])
    return driver, links, records


def native_artifacts(records, previous=None):
    programs = {}
    for row in records:
        if row["reason"] != "compiler-artifact":
            continue
        kind, = row["target"]["kind"]
        if kind in ("lib", "rlib"):
            continue
        file, = map(Path, row["filenames"])
        require(previous is not None or not row["fresh"], f"cached native artifact {file}")
        require(kind in ("bin", "custom-build", "proc-macro", "example") and file not in programs,
                f"unexpected artifact {row}")
        digest = sha256_file(file)
        if kind in ("bin", "example"):
            require(digest == sha256_file(Path(row["executable"])), "published executable changed")
        programs[file] = dict(package=row["package_id"], kind=kind, sha256=digest,
                              target=row["target"]["name"], fresh=row["fresh"])
    if previous is not None:
        require(programs.keys() == previous.keys(), "native artifact set changed")
        for file, artifact in programs.items():
            old = previous[file]
            require(all(artifact[k] == old[k] for k in ("package", "kind", "target")), f"changed identity {file}")
            if artifact["fresh"]:
                require(artifact["sha256"] == old["sha256"], f"cached artifact changed {file}")
    return programs


def artifacts(records, *, require_macro=False):
    programs = native_artifacts(records)
    require(not any(r["kind"] == "example" for r in programs.values()), "unexpected example")
    require(sum(r["kind"] == "bin" for r in programs.values()) == 1
            and any(r["kind"] == "custom-build" for r in programs.values()),
            "expected one application and at least one build script")
    if require_macro:
        require(any(r["kind"] == "proc-macro" for r in programs.values()), "missing proc-macro library")
    return programs


EXAMPLES = {"link_snapshot": "bald-validate-capture", "capture_lto": "bald-validate-lto"}


def artifact_key(programs, output, package):
    if output in programs:
        return output
    # Cargo publishes the binary under its target name, while rustc
    # links the crate name in the per-unit output directory. The graph
    # campaign also publishes two named examples in debug/examples.
    # check() still compares every image digest with the published file.
    for file, artifact in programs.items():
        if artifact["kind"] == "bin" and file.name == (package or artifact["target"]):
            root = file.parent / "build" / file.name
        elif (artifact["kind"] == "bin" and artifact["target"] == file.name
              and (package, file.name) in {("ripgrep", "rg"), ("native-pair", "left"), ("native-pair", "right")}):
            root = file.parent / "build" / package
        elif (package is None and artifact["kind"] == "example"
              and file.parent.name == "examples" and file.name in EXAMPLES):
            root = file.parent.parent / "build" / EXAMPLES[file.name]
        else:
            continue
        if output.is_relative_to(root):
            parts = output.relative_to(root).parts
            if (len(parts) == 3 and parts[0] not in (".", "..")
                    and parts[1:] == ("out", file.name.replace("-", "_"))):
                return file
    raise ValueError(f"duplicate or unexpected native link {output}")


def proc_macro_controls(args, pin):
    require(sha256_file(args.destination / "manifest.json") == pin, "capture changed before controls")
    manifest = json.loads((args.destination / "manifest.json").read_bytes())
    metadata, declarations = [], []
    for row in manifest["files"]:
        if not row["sha256"] or not row["path"].endswith((".rcgu.o", "/rmeta.o")):
            continue
        elf = capture.Elf((args.destination / row["sha256"]).read_bytes())
        if row["path"].endswith("/rmeta.o"):
            data = capture.section(elf, ".rustc")
            metadata.append((row, data["offset"] + data["size"] - 1))
            continue
        for index, data in enumerate(elf.sections):
            if not data["name"].startswith(".data.rel.ro.__rustc_proc_macro_decls_"):
                continue
            pointer, = [table["offset"] + 16 for table in elf.sections
                        if table["type"] == 4 and table["info"] == index
                        and [(at, kind) for at, kind, _, _ in elf.relocations(table)] == [(0, 1)]]
            declarations.append((row, data["offset"] + 8, pointer))
    (meta, payload), = metadata
    (decl, count, pointer), = declarations
    return capture.stale_objects(args, manifest, [
        ("compiler metadata", meta, payload, "changed contents of (.rustc)"),
        ("declaration count", decl, count, "changed contents"),
        ("declaration pointer", decl, pointer, "contradiction: "),
    ])


def check(links, driver, programs, report, args):
    from concurrent.futures import ThreadPoolExecutor

    report.update(planned_links=len(programs), verified_links=0, status="blocked")
    captures = {}
    items = []
    for directory in sorted(links.iterdir()):
        report["current"] = dict(checker="capture", evidence=str(directory))
        dest = directory / "image"
        pin = (directory / "pin").read_text().strip()
        path = dest / "manifest.json"
        require(sha256_file(path) == pin, f"bad pin {path}")
        manifest = json.loads(path.read_bytes())
        require(manifest["driver"] == str(driver) and manifest["driver_sha256"] == report["driver_sha256"],
                "linker identity mismatch")
        argv = manifest["record"]["argv"]
        require(argv.count("-o") == 1, "missing or duplicate output argument")
        output = Path(argv[argv.index("-o") + 1])
        file = artifact_key(programs, output, args.package)
        expected = programs.pop(file)
        stage = dict(checker="artifact", pin=pin, target=expected["target"],
                     package=expected["package"], kind=expected["kind"],
                     sha256=expected["sha256"])
        report["current"] = stage
        captures[file] = (dest, pin)
        require(expected["sha256"] == manifest["output_sha256"], f"artifact mismatch {output}")
        items.append((dest, pin, expected, stage))
    require(not programs, f"missing native links {list(programs)}")

    def verify_one(item):
        dest, pin, expected, stage = item
        local_args = argparse.Namespace(**vars(args), destination=dest)
        stage["checker"] = args.validator.name
        row = None
        try:
            row = capture.survey.replay(expected["package"], dest, pin, local_args)
            row.update(expected)
            if row["status"] == "verified" and not row["blockers"]:
                controls = proc_macro_controls if row["kind"] == "proc-macro" else capture.rust_main_controls
                stage["checker"] = controls.__name__
                row["controls"] = controls(local_args, pin)
                require(row["controls"], "no auxiliary controls checked")
                return row, stage, True, None
            return row, stage, False, None
        except Exception as exc:
            return row, stage, False, exc

    workers = min(4, os.cpu_count() or 4, len(items))
    if workers <= 1:
        results = [verify_one(item) for item in items]
    else:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            results = list(pool.map(verify_one, items))
    for row, stage, ok, exc in results:
        report["current"] = stage
        if row is not None:
            report["links"].append(row)
            print(row["package"], row["kind"], row.get("diagnostic") or row.get("error", row["status"]), flush=True)
        if exc is not None:
            raise exc
        if ok:
            report["verified_links"] += 1
        else:
            report.setdefault("first_failure", dict(stage, reason=row.get("error") or row.get("diagnostic")
                                                    or str(row["blockers"])))
        del report["current"]
    if "first_failure" not in report:
        report["status"] = "verified"
    return captures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", choices=("bald", "bald-elf", "bald-lto-build"), default="bald")
    for name in ("linker", "snapshot", "validator", "json"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.set_defaults(timeout=600, runs=0)
    args = parser.parse_args()
    return verify(args)


def verify(args):
    report = dict(schema="bald.cargo.v1", package=args.package, links=[], status="blocked")
    try:
        report.update(driver_sha256=sha256_file(args.linker), validator_sha256=sha256_file(args.validator))
        with tempfile.TemporaryDirectory() as temp:
            driver, links, records = build(Path(temp), args)
            programs = artifacts(records, require_macro=args.package == "bald-elf")
            check(links, driver, programs, report, args)
        require(report["validator_sha256"] == sha256_file(args.validator), "validator changed")
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError, KeyError, IndexError) as e:
        step = report.pop("current", dict(checker="cargo", package=args.package))
        report.setdefault("first_failure", dict(step, reason=str(e)))
        report["status"] = "blocked"
        print(f"{step['checker']} failed: {e}", flush=True)
    finally:
        save_json(args.json, report)
    print(f"{report.get('verified_links', 0)}/{report.get('planned_links', '?')} native links checked")
    return 0 if report["status"] == "verified" else 1


if __name__ == "__main__":
    raise SystemExit(main())
