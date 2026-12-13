#!/usr/bin/env python3
"""Validate each native executable in a fresh Cargo build, including build scripts.

Run only on trusted sources. Cargo executes intermediate programs before
this offline check. Rust proc-macro DSOs are listed separately and unchecked.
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


def build(work, args):
    driver = work / "ld.bfd"
    driver.symlink_to(args.linker.resolve(strict=True))
    shim = work / "shim"
    shim.mkdir()
    wrapper = shim / "ld.bfd"
    wrapper.write_text("""#!/bin/sh
set -eu
for arg do
    if [ "$arg" = -shared ]; then
        exec "$REAL" "$@"
    fi
done
dir=$(mktemp -d "$LINKS/XXXXXXXX")
exec "$SNAPSHOT" run "$dir/image" "$REAL" "$@" > "$dir/pin"
""")
    wrapper.chmod(0o700)
    flags = ["-Clink-self-contained=-linker", "-Clinker=cc", "-Clink-arg=-B" + str(shim) + "/",
             "-Clink-arg=-Wl,--no-incremental,--no-fork", "-Clink-arg=-fno-use-linker-plugin",
             "-Clink-arg=-fuse-ld=bfd"]
    env = {k: v for k, v in os.environ.items() if not k.startswith(("BALD_", "CARGO_PROFILE_"))}
    links = work / "links"
    links.mkdir()
    env.update(CARGO_INCREMENTAL="0", CARGO_PROFILE_DEV_DEBUG="0", CARGO_TARGET_DIR=str(work / "target"),
               CARGO_ENCODED_RUSTFLAGS="\x1f".join(flags), REAL=str(driver), LINKS=str(links),
               SNAPSHOT=str(args.snapshot.resolve(strict=True)))
    command = ["cargo", "build", "--locked", "--offline", "--message-format=json-render-diagnostics",
               "-p", args.package, "--bin", args.package]
    records = subprocess.check_output(command, env=env, cwd=capture.ROOT, text=True, timeout=3600)
    return driver, links, list(map(json.loads, records.splitlines()))


def artifacts(records):
    programs, excluded = {}, []
    for row in records:
        if row["reason"] != "compiler-artifact":
            continue
        kind, = row["target"]["kind"]
        if kind in ("lib", "rlib"):
            continue
        file, = map(Path, row["filenames"])
        require(not row["fresh"], f"cached native artifact {file}")
        if kind == "proc-macro":
            excluded.append(dict(package=row["package_id"], kind=kind, sha256=sha256_file(file)))
            continue
        require(kind in ("bin", "custom-build") and file not in programs, f"unexpected artifact {row}")
        digest = sha256_file(file)
        if kind == "bin":
            require(digest == sha256_file(Path(row["executable"])), "published executable changed")
        programs[file] = dict(package=row["package_id"], kind=kind, sha256=digest)
    require(sum(r["kind"] == "bin" for r in programs.values()) == 1 and len(programs) > 1,
            "expected one application and at least one build script")
    return programs, excluded


def artifact_key(programs, output, package):
    if output in programs:
        return output
    # Cargo publishes the binary under its package name, while rustc
    # links the crate name in the per-unit output directory. Only allow
    # this translation for the one requested application. check() still
    # compares the captured image digest with the published artifact.
    for file, artifact in programs.items():
        if artifact["kind"] == "bin" and file.name == package:
            root = file.parent / "build" / package
            if output.is_relative_to(root):
                parts = output.relative_to(root).parts
                if (len(parts) == 3 and parts[0] not in (".", "..")
                        and parts[1:] == ("out", package.replace("-", "_"))):
                    return file
    raise ValueError(f"duplicate or unexpected native link {output}")


def check(links, driver, programs, report, args):
    for directory in sorted(links.iterdir()):
        args.destination = directory / "image"
        pin = (directory / "pin").read_text().strip()
        path = args.destination / "manifest.json"
        require(sha256_file(path) == pin, f"bad pin {path}")
        manifest = json.loads(path.read_bytes())
        require(manifest["driver"] == str(driver) and manifest["driver_sha256"] == report["driver_sha256"],
                "linker identity mismatch")
        argv = manifest["record"]["argv"]
        require(argv.count("-o") == 1, "missing or duplicate output argument")
        output = Path(argv[argv.index("-o") + 1])
        expected = programs.pop(artifact_key(programs, output, args.package))
        require(expected["sha256"] == manifest["output_sha256"], f"artifact mismatch {output}")
        row = capture.survey.replay(expected["package"], args.destination, pin, args)
        row.update(expected)
        report["links"].append(row)
        print(row["package"], row["kind"], row.get("diagnostic") or row.get("error", row["status"]), flush=True)
        if row["status"] == "verified" and not row["blockers"]:
            row["controls"] = capture.rust_main_controls(args, pin)
    require(not programs, f"missing native links {list(programs)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", choices=("bald", "bald-elf", "bald-lto-build"), default="bald")
    for name in ("linker", "snapshot", "validator", "json"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.set_defaults(timeout=600, runs=0)
    args = parser.parse_args()
    report = dict(package=args.package, links=[], driver_sha256=sha256_file(args.linker),
                  validator_sha256=sha256_file(args.validator))
    with tempfile.TemporaryDirectory() as temp:
        driver, links, records = build(Path(temp), args)
        programs, report["excluded"] = artifacts(records)
        check(links, driver, programs, report, args)
    require(report["validator_sha256"] == sha256_file(args.validator), "validator changed")
    save_json(args.json, report)
    verified = sum(bool(row.get("controls")) for row in report["links"])
    print(f"{verified}/{len(report['links'])} executable links checked, {len(report['excluded'])} DSOs excluded")
    return 0 if verified == len(report["links"]) else 1


if __name__ == "__main__":
    raise SystemExit(main())
