#!/usr/bin/env python3
"""Check all three Linux perf/floors programs as static musl links.

Each compiler record is replayed through the capture shim. The validator
sees only the relocated frozen link. Runtime smoke probes and deliberate
semantic corruptions happen separately from validation measurements.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from elf_facts import Elf
from script_support import load_script, save_json, sha256_file
from static_elf_verification import require, section

capture = load_script("capture-validator-app.py")
survey = load_script("validator-corpus.py")
ROOT = Path(__file__).resolve().parents[1]
PROGRAMS = ("input-map-floor", "input-read-floor", "output-copy-floor")


def corruptions(image, obj):
    """Use the original object to find a PLT32 field inside main."""
    before, after = Elf(obj), Elf(image)
    symbols = before.symbols(section(before, ".symtab"))
    main, = [s for s in symbols if s["name"] == "main"]
    fields = [offset - main["value"]
              for s in before.sections if s["type"] == 4 and s["info"] == main["shndx"]
              for offset, kind, i, addend in before.relocations(s)
              if kind == 4 and addend == -4 and symbols[i]["name"] == "pthread_create"
              and main["value"] < offset <= main["value"] + main["size"] - 4]
    require(fields, "expected a direct pthread_create call")
    output = after.symbols(section(after, ".symtab"))

    def symbol(name):
        row, = [s for s in output if s["name"] == name]
        text = after.sections[row["shndx"]]
        return row["value"], text["offset"] + row["value"] - text["addr"]

    # Test copied application code and code from the selected libc member.
    for name in ("worker", "pthread_create"):
        _, at = symbol(name)
        bad = bytearray(image)
        bad[at] ^= 1
        yield name, "unrelocated byte", bad

    # A well-formed call to another selected libc function.
    base, start = symbol("main")
    field = start + fields[0]
    pc = base + fields[0] + 4
    disp = int.from_bytes(image[field:field + 4], "little", signed=True)
    require(image[field - 1] == 0xe8 and pc + disp == symbol("pthread_create")[0], "unexpected call site")
    bad = bytearray(image)
    bad[field:field + 4] = (symbol("pthread_join")[0] - pc).to_bytes(4, "little", signed=True)
    yield "pthread_create redirected to pthread_join", "expected target", bad


def controls(directory, manifest, obj, args):
    # Re-pin only the changed image in a separate bundle. A stale digest
    # or missing blob is a harness failure, not a semantic rejection.
    image = (directory / manifest["output_sha256"]).read_bytes()
    checks = []
    with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
        damaged = Path(tmp)
        for blob in directory.iterdir():
            if blob.name != "manifest.json":
                os.link(blob, damaged / blob.name)
        for label, reason, bad in corruptions(image, obj):
            digest = hashlib.sha256(bad).hexdigest()
            with (damaged / digest).open("xb") as f:
                f.write(bad)
            path = damaged / "manifest.json"
            path.write_text(json.dumps(dict(manifest, output_sha256=digest)))
            result = subprocess.run([args.validator, "--replay-capture", damaged, sha256_file(path)],
                                    capture_output=True, text=True, timeout=args.timeout)
            require(result.returncode == 1 and reason in result.stderr, f"{label}: {result}")
            checks.append(label)
    return checks


def execute(work, name):
    output = work / "scratch.bin"
    run = subprocess.run([work / "app", "1", output], input=f"{name}.o\n", cwd=work, text=True,
                         check=True, capture_output=True, timeout=30)
    if name == "output-copy-floor":
        require(run.stdout.count("threads=1  cold") == 5 and not output.exists(), run.stdout)
    else:
        require("threads= 1" in run.stdout and "1 files" in run.stdout, run.stdout)


def probe(cc, name, args):
    source = ROOT / "perf/floors" / (name + ".c")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        driver = work / "ld.bfd"
        driver.symlink_to(args.linker.resolve(strict=True))
        obj = work / (name + ".o")
        subprocess.run([cc, "-O2", "-pthread", "-c", source, "-o", obj], check=True, cwd=work, timeout=60)
        record = ROOT / "scripts/route-capture-compiler.py"
        environment = dict(capture.apps.controlled_environment(), BALD_CAPTURE_COMPILER=cc, BALD_CAPTURE_DIR=str(work))
        subprocess.run([sys.executable, record, "-fno-use-linker-plugin", "-static", "-pthread",
                        "-Wl,--no-incremental,--no-fork", "-B", work, "-fuse-ld=bfd", obj.name, "-o", "app"],
                       cwd=work, env=environment, check=True, timeout=args.timeout)
        compiler, = work.glob("compiler-*.json")
        frozen = work / "frozen"
        pin = capture.freeze(compiler, sha256_file(compiler), driver, args.snapshot, frozen)
        bundle = json.loads((frozen / "manifest.json").read_bytes())
        require(bundle["output_sha256"] == sha256_file(work / "app"), "compiler replay changed the image")
        observed = [f for f in bundle["files"] if f["sha256"]]
        compiled, = [f["sha256"] for f in observed if Path(f["path"]) == obj]
        require(compiled == sha256_file(obj), "compiler probe used a different object")
        libc, = [f["sha256"] for f in observed if Path(f["path"]).name == "libc.a"]
        execute(work, name)
        original = obj.read_bytes()
        for path in [obj, driver, work / "app"]:
            path.unlink()
        row = survey.replay(name, frozen, pin, args)
        require(row["status"] == "verified" and not row["blockers"], str(row))
        row.update(libc_sha256=libc, source_sha256=sha256_file(source), controls=controls(frozen, bundle, original, args))
        return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", action="append", help="musl-gcc driver, repeat for each SDK")
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--snapshot", type=Path, required=True, help="link_snapshot example binary")
    parser.add_argument("--validator", type=Path, required=True)
    parser.add_argument("--json", type=Path, help="local result and per-run samples")
    parser.add_argument("--runs", type=int, default=3, help="samples per metric, 0 to omit timing and GNU time")
    parser.set_defaults(timeout=120, max_ms=None, max_rss_kib=None)
    args = parser.parse_args()
    if args.runs < 0:
        parser.error("--runs must be nonnegative")
    report = dict(validator_sha256=sha256_file(args.validator), programs=[])
    for requested in args.cc or ["musl-gcc"]:
        compiler = shutil.which(requested)
        if not compiler:
            parser.error(f"musl compiler not found: {requested}")
        version = subprocess.check_output([compiler, "--version"], text=True, timeout=30).splitlines()[0]
        for name in PROGRAMS:
            row = probe(Path(compiler).absolute(), name, args)
            row["compiler"] = version
            report["programs"].append(row)
            print(name, row["libc_sha256"][:12], row["replay_bytes"], "replay bytes,",
                  len(row["controls"]), "rejections", row.get("samples", {}), flush=True)
    require(report["validator_sha256"] == sha256_file(args.validator), "validator changed during campaign")
    if args.json:
        save_json(args.json, report)


if __name__ == "__main__":
    main()
