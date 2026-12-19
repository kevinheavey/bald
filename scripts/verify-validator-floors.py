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
import re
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


def replacement_corruptions(cold, image):
    before, after = Elf(cold), Elf(image)
    symbols = section(after, ".symtab")
    marker, = [i for i, sym in enumerate(after.symbols(symbols)) if sym["name"] == "__FRAME_END__"]
    dep, = [sym for sym in before.symbols(section(before, ".symtab")) if sym["name"] == "dep"]
    text = section(after, ".text")
    site = text["offset"] + dep["value"] - text["addr"]
    extra = section(after, ".bald.text")
    require(image[site] == 0xe9 and extra["size"] and image[extra["offset"]] == 0xcc,
            "expected a forwarding jump and a retired first copy")
    for label, reason, offset in [
        ("wrong forwarding target", "invalid forwarding jump", site + 1),
        ("changed retired body", "unexplained retired code", extra["offset"]),
        ("moved CRT frame label", "__FRAME_END__", symbols["offset"] + marker * symbols["entsize"] + 8),
        ("wrong unwind row", "incorrect or unsorted search entry", section(after, ".eh_frame_hdr")["offset"] + 12),
    ]:
        bad = bytearray(image)
        bad[offset] ^= 1
        yield label, reason, bad


def controls(directory, manifest, cases, args, *, modes=False, history=()):
    # Re-pin only the changed image or command in a separate bundle. A stale digest
    # or missing blob is a harness failure, not a semantic rejection.
    checks = []
    with tempfile.TemporaryDirectory(dir=directory.parent) as tmp:
        damaged = Path(tmp)
        for blob in directory.iterdir():
            if blob.name != "manifest.json":
                os.link(blob, damaged / blob.name)

        def reject(label, changed, code, reason):
            path = damaged / "manifest.json"
            path.write_text(json.dumps(changed))
            command = survey.capture_command(args.validator, damaged, sha256_file(path), history)
            result = subprocess.run(command, capture_output=True, text=True, timeout=args.timeout)
            require(result.returncode == code and reason in result.stderr, f"{label}: {result}")
            checks.append(label)

        for label, reason, bad in cases:
            digest = hashlib.sha256(bad).hexdigest()
            with (damaged / digest).open("xb") as f:
                f.write(bad)
            reject(label, dict(manifest, output_sha256=digest), 1, reason)
        if modes:
            record = manifest["record"]
            argv = record["argv"].copy()
            argv.remove("--incremental")
            implicit = dict(record, argv=argv)
            reject("implicit layout", dict(manifest, record=implicit), 2, "explicit executable layout")
            full = dict(record, argv=argv + ["--no-incremental"])
            reject("full layout", dict(manifest, record=full), 1, "unexplained GOT entries")
    return checks


def execute(work, name, expected=0):
    output = work / "scratch.bin"
    run = subprocess.run([work / "app", "1", output], input=f"{name}.o\n", cwd=work, text=True,
                         capture_output=True, timeout=30)
    require(run.returncode == expected, f"{name}: expected {expected}, got {run.returncode}: {run.stderr}")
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
        cases = corruptions((frozen / bundle["output_sha256"]).read_bytes(), original)
        row.update(libc_sha256=libc, source_sha256=sha256_file(source), controls=controls(frozen, bundle, cases, args))
        return row


def history(cc, name, args):
    """Start a new compiler/linker process each time, sharing only the work tree."""
    source = (ROOT / "perf/floors" / (name + ".c")).read_text()
    require(source.rstrip().endswith("return 0;\n}"), "unexpected floor main")
    prefix = "extern int dep(void); extern int extra(void);\n" + source.rsplit("return 0;", 1)[0]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        driver = work / "ld.bfd"
        driver.symlink_to(args.linker.resolve(strict=True))
        shim = work / "shim"
        shim.mkdir()
        wrapper = shim / "ld.bfd"
        wrapper.write_text('#!/bin/sh\nexec "$SNAPSHOT" run-edits "$DEST" "$REAL" "$@" >"$DEST.pin"\n')
        wrapper.chmod(0o700)
        env = dict(capture.apps.controlled_environment(), SNAPSHOT=str(args.snapshot.resolve()), REAL=str(driver))
        env["BALD_CACHE"] = str(work / "cache")  # Not the controlled environment's 0: this history relinks.
        objects = [name + ".o", "dep.o"]
        stages = []

        def compile_one(unit, code):
            (work / (unit + ".c")).write_text(code)
            subprocess.run([cc, "-O2", "-pthread", "-c", unit + ".c", "-o", unit + ".o"],
                           cwd=work, env=env, check=True, timeout=args.timeout)

        def publish(label, route, expected):
            dest = work / label
            command = [cc, "-B", shim, "-fuse-ld=bfd", "-static", "-pthread",
                       "-Wl,--incremental,--eh-frame-hdr,--no-fork,--threads=1,--stats", "-o", "app", *objects]
            run = subprocess.run(command, cwd=work, env=dict(env, DEST=str(dest)), capture_output=True,
                                 text=True, timeout=args.timeout)
            routes = re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", run.stderr, re.M)
            require(run.returncode == 0 and routes == [route], f"{label}: {run.stderr}")
            if label == "structural":
                require("fast relink declined: proof: the command line changed" in run.stderr, run.stderr)
            manifest = json.loads((dest / "manifest.json").read_bytes())
            require(sha256_file(work / "app") == manifest["output_sha256"], f"{label}: unsealed output")
            observed = {Path(f["path"]): f["sha256"] for f in manifest["files"] if f["sha256"]}
            for obj in objects:
                require(observed[work / obj] == sha256_file(work / obj), f"{label}: unsealed {obj}")
            execute(work, name, expected)
            stages.append((label, route, expected))

        # Change only the exit status. Preserve each application's worker
        # and I/O paths, and observe the dependency after each new process.
        compile_one(name, prefix + "return 11 + dep();\n}\n")
        compile_one("dep", "int dep(void) { return 21; }\n")
        publish("cold", "startup", 32)
        publish("noop", "null-link", 32)
        compile_one(name, prefix + "return 12 + dep();\n}\n")
        publish("leaf", "patch-link", 33)
        compile_one("dep", "int dep(void) { return 22; }\n")
        publish("dependency", "patch-link", 34)
        compile_one(name, prefix + "return 12 + dep() + extra();\n}\n")
        compile_one("extra", "int extra(void) { return 6; }\n")
        objects.append("extra.o")
        publish("structural", "startup", 40)
        compile_one("dep", "int dep(void) { return 23; }\n")
        publish("after-fallback", "patch-link", 41)
        publish("restart", "null-link", 41)

        # Grow a dependency twice, leaving a jump in its original packed
        # slot, then restore it after a process restart.
        for label, size, value in [("move", 128, 24), ("move-again", 256, 25)]:
            compile_one("dep", f'int dep(void) {{ __asm__ volatile(".fill {size},1,0x90"); return {value}; }}\n')
            publish(label, "replace-link", value + 18)
        publish("moved-restart", "null-link", 43)
        compile_one("dep", "int dep(void) { return 23; }\n")
        publish("restore", "replace-link", 41)

        # The linker, output and current objects are unavailable at replay.
        for filename in [*objects, "app", "ld.bfd"]:
            (work / filename).unlink()
        previous = None
        rows = []
        history = []
        for label, route, expected in stages:
            dest = work / label
            pin = (work / (label + ".pin")).read_text().strip()
            if route == "startup":
                history.clear()
            row = survey.replay(name, dest, pin, args, history=history)
            require(row["status"] == "verified" and not row["blockers"],
                    f"{label}: {row.get('diagnostic')} {row.get('error')}")
            manifest = json.loads((dest / "manifest.json").read_bytes())
            image = (dest / row["output_sha256"]).read_bytes()
            row.update(stage=label, route=route, expected_exit=expected, controls=[])
            if route == "startup":
                baseline = image
            if previous is None:
                # Keep the command intact. A writable PT_GNU_RELRO must fail even
                # when the compiler explicitly requested -z relro.
                elf = Elf(image)
                index, = [i for i, segment in enumerate(elf.segments) if segment["type"] == 0x6474E552]
                bad = bytearray(image)
                bad[elf.phoff + index * elf.phentsize + 4] |= 2  # ELF64 p_flags, PF_W
                cases = [("writable RELRO", "invalid PT_GNU_RELRO", bad)]
                row["controls"] = controls(dest, manifest, cases, args, modes=True)
            elif route == "null-link":
                require(image == previous, f"{label}: changed no-op image")
            else:
                # A new object can change entry, extents or symbols first.
                reason = "contradiction:" if label == "structural" or route == "replace-link" else "unrelocated byte"
                cases = [("stale image", reason, previous)]
                if label == "move-again":
                    cases.extend(replacement_corruptions(baseline, image))
                row["controls"] = controls(dest, manifest, cases, args, history=history)
            history.append((dest, pin))
            previous = image
            rows.append(row)
        return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cc", action="append", help="musl-gcc driver, repeat for each SDK")
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--snapshot", type=Path, required=True, help="link_snapshot example binary")
    parser.add_argument("--validator", type=Path, required=True)
    parser.add_argument("--edits", action="store_true", help="also check a packed CRT incremental history")
    parser.add_argument("--json", type=Path, help="local result and per-run samples")
    parser.add_argument("--runs", type=int, default=3, help="samples per metric, 0 to omit timing and GNU time")
    parser.set_defaults(timeout=120, max_ms=None, max_rss_kib=None)
    args = parser.parse_args()
    if args.runs < 0:
        parser.error("--runs must be nonnegative")
    report = dict(validator_sha256=sha256_file(args.validator), programs=[])
    work_items = []
    for requested in args.cc or ["musl-gcc"]:
        compiler = shutil.which(requested)
        if not compiler:
            parser.error(f"musl compiler not found: {requested}")
        version = subprocess.check_output([compiler, "--version"], text=True, timeout=30).splitlines()[0]
        compiler_path = Path(compiler).absolute()
        for name in PROGRAMS:
            work_items.append((compiler_path, version, name))

    def run_item(item):
        compiler_path, version, name = item
        row = probe(compiler_path, name, args)
        row["compiler"] = version
        if args.edits:
            row["history"] = history(compiler_path, name, args)
        return name, row

    if args.runs == 0 and len(work_items) > 1:
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 4, len(work_items))) as pool:
            results = list(pool.map(run_item, work_items))
    else:
        results = [run_item(item) for item in work_items]
    for name, row in results:
        if args.edits:
            print(name, "verified", len(row["history"]), "incremental stages,",
                  sum(len(s["controls"]) for s in row["history"]), "negative controls", flush=True)
        report["programs"].append(row)
        print(name, row["libc_sha256"][:12], row["replay_bytes"], "replay bytes,",
              len(row["controls"]), "rejections", row.get("samples", {}), flush=True)
    require(report["validator_sha256"] == sha256_file(args.validator), "validator changed during campaign")
    if args.json:
        save_json(args.json, report)


if __name__ == "__main__":
    main()
