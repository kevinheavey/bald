#!/usr/bin/env python3
"""Build and validate Ninja 1.12.1 using g++ and clang++ on Linux x86-64.

Use --source ninja-build_1.12.1.orig.tar.gz, --snapshot path/to/link_snapshot,
--linker path/to/bald-elf, --validator path/to/bald-validate, --ninja path/to/ninja
and a fresh --destination. Tested with GCC 14.2 and Clang 18.1.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import json
import os
import re
from pathlib import Path
import struct
import subprocess
import sys
import tarfile
import tempfile

from elf_facts import Elf
from script_support import sha256_file
from static_elf_verification import require, section


# Debian pool/main/n/ninja-build/ninja-build_1.12.1.orig.tar.gz
NINJA_SHA256 = "821bdff48a3f683bc4bb3b6f0b5fe7b2d647cf65d52aeb63328c91a6c6df285a"


def read_manifest(capture):
    manifest = json.loads((capture / "manifest.json").read_bytes())
    # Ubuntu drivers request RELRO and sometimes eager binding. Hosted
    # replay checks both against the linked image, after capture.
    unexpected = set(manifest["unchecked"]) - {"-z relro", "-z now"}
    require(not unexpected, f"{capture}: unexpected options {sorted(unexpected)}")
    return manifest


def build(args, cc, source, jobs):
    root = args.destination / cc
    root.mkdir()
    with tarfile.open(fileobj=io.BytesIO(source)) as archive:
        archive.extractall(root, filter="data")
    work = root / "ninja-1.12.1"
    (root / "ld.bfd").symlink_to(args.linker)
    shim = root / "shim"
    shim.mkdir()
    wrapper = shim / "ld.bfd"
    wrapper.write_text('#!/bin/sh\nexec "$SNAPSHOT" run "$DEST" "$DRIVER" "$@" >"$DEST.pin"\n')
    wrapper.chmod(0o700)
    env = {k: v for k, v in os.environ.items()
           if k not in {"AR", "CFLAGS", "CPPFLAGS", "CXXFLAGS", "NINJA_STATUS"} and not k.startswith("BALD_")}
    # A relative -B avoids embedding a shell-quoted destination in build.ninja.
    env.update(CXX=cc, LDFLAGS="-B../shim/ -fuse-ld=bfd -Wl,--no-incremental,--no-fork",
               DEST=str(root / "capture"), DRIVER=str(root / "ld.bfd"), SNAPSHOT=str(args.snapshot))
    subprocess.run([sys.executable, "configure.py"], cwd=work, env=env, timeout=60, check=True)
    subprocess.run([args.ninja, f"-j{jobs}", "ninja"], cwd=work, env=env, timeout=600, check=True)
    manifest = read_manifest(root / "capture")
    require(sha256_file(work / "ninja") == manifest["output_sha256"], f"{cc} captured a different output")
    return work, root / "capture", env


def exercise(work, name="ninja"):
    exe = work / name
    version = subprocess.check_output([exe, "--version"], cwd=work, timeout=10)
    require(version.strip() == b"1.12.1", f"wrong version {version!r}")
    subprocess.run([exe, "-n", "ninja"], cwd=work, timeout=10, check=True)
    demo = work / f"demo-{name}"
    demo.mkdir()
    (demo / "build.ninja").write_text(
        "rule copy\n  command = cp $in $out\nbuild mid: copy src\nbuild result: copy mid\ndefault result\n")
    (demo / "src").write_bytes(b"ninja\n")
    for run in range(2):
        output = subprocess.check_output([exe], cwd=demo, timeout=10)
        require((demo / "result").read_bytes() == b"ninja\n", "wrong output from built Ninja")
        if run:
            require(b"no work to do" in output, f"unexpected rebuild {output!r}")


def replay(validator, capture, expected=None, initial=None):
    pin = capture.with_suffix(".pin").read_text().strip()
    command = [validator, "--replay-capture", capture, pin]
    if initial is not None:
        command.extend(["--after", initial, initial.with_suffix(".pin").read_text().strip()])
    result = subprocess.run(command, capture_output=True, text=True, timeout=120)
    report = (result.stdout + result.stderr).strip()
    if expected is None:
        require(result.returncode == 0 and result.stdout.startswith("verified "), report)
    else:
        require(result.returncode == 1 and result.stderr.startswith("contradiction:") and expected in result.stderr,
                f"expected contradiction containing {expected!r}, got {report}")
    return report


def swap_rows(elf, data):
    # The LLVM table points at strings, GCC at local code labels. Keep
    # S + A - row_offset for each target while exchanging the two rows.
    rela = section(elf, ".rela.rodata")
    a, b = elf.relocations(rela)[1:3]
    require(a[1] == b[1] == 2 and b[0] == a[0] + 4 and rela["entsize"] == 24, "expected adjacent PC32 entries")
    require((a[2], a[3] - a[0]) != (b[2], b[3] - b[0]), "indistinct PC32 entries")
    for i, row, other in [(1, a, b), (2, b, a)]:
        struct.pack_into("<Iq", data, rela["offset"] + 24 * i + 12, other[2], other[3] + row[0] - other[0])


def mutate(work, name, data):
    if name == "version":
        symbol = "_ZNKSt5ctypeIcE8do_widenEc@GLIBCXX_3.4"
        elf = Elf(data)
        table = section(elf, ".symtab")
        index, = (i for i, s in enumerate(elf.symbols(table)) if s["name"] == symbol and s["bind"] == 2)
        start, = elf.u("I", table["offset"] + index * table["entsize"])
        data[elf.sections[table["link"]]["offset"] + start + len(symbol) - 1] = ord("5")
        return "wrong output definition version"
    if name == "code":
        data[section(Elf(data), ".text")["offset"]] ^= 1
        return "unrelocated byte"
    # Change the exact selected archive member in place without touching
    # the archive index, the set of imported names or member lengths.
    member = "gtest-all.o" if name == "rtti" else "build/lexer.o"
    obj = bytearray((work / member).read_bytes())
    require(data.count(obj) == 1, f"expected a unique {member} member")
    at = data.index(obj)
    elf = Elf(obj)
    if name == "rtti":
        # Swap two packed exception type pointers, preserving alignment,
        # all declarations, and the set of references.
        rela = section(elf, ".rela.data")
        symbols = elf.symbols(section(elf, ".symtab"))
        rows = elf.relocations(rela)[:2]
        require([(at, kind, add) for at, kind, _, add in rows] == [(0, 1, 0), (8, 1, 0)]
                and all(symbols[i]["name"].startswith("_ZTI") for _, _, i, _ in rows), "expected indirect RTTI array")
        for i, (_, _, symbol, _) in enumerate(reversed(rows)):
            struct.pack_into("<I", obj, rela["offset"] + i * 24 + 12, symbol)
        reason = "relocation type 1 at"
    elif name == "switch":
        swap_rows(elf, obj)
        reason = "relocation type 2 at"
    else:
        strings = section(elf, ".rodata.str1.1")
        pos = elf.body(strings).index(b"'subninja'\0")
        obj[strings["offset"] + pos + 1] ^= 1
        reason = "missing aligned"
    data[at:at + len(obj)] = obj
    return reason


def reject(validator, work, capture, name, initial=None, *, quiet=False):
    # Re-seal just the differing input or executable. A failed digest
    # check is never a passing control.
    with tempfile.TemporaryDirectory(dir=capture.parent) as temp:
        dest = Path(temp) / name
        dest.mkdir()
        record = json.loads((capture / "manifest.json").read_bytes())
        entry, key = record, "output_sha256"
        if name != "version":
            filename = {"code": "ninja.o", "rtti": "libgtest.a"}.get(name, "libninja.a")
            entry, = (f for f in record["files"] if f["sha256"] and Path(f["path"]).name == filename)
            key = "sha256"
        data = bytearray((capture / entry[key]).read_bytes())
        reason = mutate(work, name, data)
        for path in capture.iterdir():
            if path.name != "manifest.json":
                os.link(path, dest / path.name)
        entry[key] = hashlib.sha256(data).hexdigest()
        with (dest / entry[key]).open("xb") as file:
            file.write(data)
        manifest = dest / "manifest.json"
        manifest.write_text(json.dumps(record))
        dest.with_suffix(".pin").write_text(sha256_file(manifest))
        report = replay(validator, dest, reason, initial)
        if not quiet:
            print(" ", name, report, flush=True)
        return report


def weak_version(validator, work, env, log):
    # The default build ID covers .strtab too. Re-link with that exact
    # descriptor as a literal, requiring an identical image and a successful
    # replay before changing just the regular symbol's diagnostic suffix.
    elf = Elf((work / "ninja").read_bytes())
    descriptor = elf.body(section(elf, ".note.gnu.build-id"))[16:]
    require(len(descriptor) == 20, "expected the GNU driver's 20-byte build ID")
    with tempfile.TemporaryDirectory(dir=work.parent) as temp:
        dest = Path(temp) / "literal"
        exe = Path(temp) / "ninja"
        subprocess.run(["g++", "-Lbuild", *env["LDFLAGS"].split(), f"-Wl,--build-id=0x{descriptor.hex()}",
                        "-o", exe, "build/ninja.o", "-lninja"], cwd=work, env=dict(env, DEST=str(dest)),
                       check=True, timeout=120)
        digest = json.loads((dest / "manifest.json").read_bytes())["output_sha256"]
        require(digest == sha256_file(exe) == sha256_file(work / "ninja"), "literal build ID changed Ninja")
        with ThreadPoolExecutor(max_workers=2) as pool:
            f_replay = pool.submit(replay, validator, dest)
            f_reject = pool.submit(reject, validator, work, dest, "version", quiet=True)
            f_replay.result()
            log(" ", "version", f_reject.result())


def reject_stale(validator, capture, initial, previous, *, quiet=False):
    with tempfile.TemporaryDirectory(dir=capture.parent) as temp:
        dest = Path(temp) / "stale"
        dest.mkdir()
        record = json.loads((capture / "manifest.json").read_bytes())
        for path in capture.iterdir():
            if path.name != "manifest.json":
                os.link(path, dest / path.name)
        if not (dest / previous.name).exists():
            os.link(previous, dest / previous.name)
        record["output_sha256"] = previous.name
        manifest = dest / "manifest.json"
        manifest.write_text(json.dumps(record))
        dest.with_suffix(".pin").write_text(sha256_file(manifest))
        report = replay(validator, dest, "", initial)
        if not quiet:
            print("  stale", report, flush=True)
        return report


def edit(work, name, old, new):
    path = work / "src" / name
    data = path.read_text()
    require(data.count(old) == 1, f"unexpected edit site in {path}")
    path.write_text(data.replace(old, new))


def archive_input(manifest, expected):
    entries = [f["sha256"] for f in manifest["files"] if Path(f["path"]).name == "libninja.a" and f["sha256"]]
    require(entries == [expected], f"wrong libninja.a capture {entries}, expected {expected}")


def test_publication(args, work, env, inputs, stage, expected_archive, previous, jobs, log):
    root = work.parent / "gtest"
    exe = root / "ninja_test"
    capture = root / str(stage)
    route = {0: "startup", 3: "replace-link", 4: "null-link"}[stage]
    result = subprocess.run(["clang++", "-B../shim/", "-fuse-ld=bfd", "-Wl,--no-fork,--incremental,--stats",
                             "-o", exe, *inputs], cwd=work, capture_output=True, text=True, timeout=180,
                            env=dict(env, DEST=str(capture), BALD_CACHE=str(root / "cache")))
    capture.with_suffix(".log").write_text(result.stdout + result.stderr)
    routes = re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", result.stderr, re.M)
    require(result.returncode == 0 and routes == [route], f"ninja_test #{stage}: expected {route}, got {result.stderr}")
    manifest = read_manifest(capture)
    archive_input(manifest, expected_archive)
    digest = manifest["output_sha256"]
    require(digest == sha256_file(exe), "inconsistent ninja_test capture")
    initial = root / "0" if previous else None
    if stage == 3:
        require(previous.name != digest, "archive edit left ninja_test unchanged")
    if stage == 4:
        require(previous.name == digest, "restart rewrote ninja_test")
    with ThreadPoolExecutor(max_workers=max(2, jobs)) as pool:
        f_replay = pool.submit(replay, args.validator, capture, initial=initial)
        f_tests = pool.submit(run_tests, exe, env, f"tests-{stage}", quiet=True)
        f_stale = None
        f_switch = None
        f_rtti = None
        if stage == 3:
            f_stale = pool.submit(reject_stale, args.validator, capture, initial, previous, quiet=True)
            f_switch = pool.submit(reject, args.validator, work, capture, "switch", initial, quiet=True)
            f_rtti = pool.submit(reject, args.validator, root, capture, "rtti", initial, quiet=True)
        log("ninja_test", stage, route, f_replay.result())
        if stage == 3:
            log("  stale", f_stale.result())
            log(" ", "switch", f_switch.result())
            log(" ", "rtti", f_rtti.result())
        log(f_tests.result())
    return capture / digest


def history(args, cc, work, env, jobs, log, test_inputs=None):
    # Reuse the cold build's objects. Each step runs a new compiler
    # driver process and captures its actual linker command.
    root = work.parent
    env = dict(env, BALD_CACHE=str(root / "cache"), BALD_INTERNAL_REPLACE_SPACING="0")
    previous = None
    prior_test = None
    archive = sha256_file(work / "build/libninja.a")
    archive_input(json.loads((root / "capture/manifest.json").read_bytes()), archive)
    if test_inputs:
        archive_input(json.loads((root / "gtest/capture/manifest.json").read_bytes()), archive)
    initial = None
    # GCC 14 emits an object larger than the inspection limit. Require
    # a real fallback followed by successful archive re-placement.
    leaf = "startup" if cc == "g++" else "replace-link"
    with ThreadPoolExecutor(max_workers=max(2, jobs)) as pool:
        for stage, route in enumerate(["startup", "null-link", leaf, "replace-link", "null-link"]):
            if stage == 2:
                edit(work, "ninja.cc", "usage: ninja [options] [targets...]", "usage: ninja [options] [outputs...]")
            if stage == 3:
                edit(work, "version.cc", '"1.12.1"', '"1.12.2"')
            if stage in (2, 3):
                target = "build/ninja.o" if stage == 2 else "build/libninja.a"
                subprocess.run([args.ninja, f"-j{jobs}", target], cwd=work, env=env, timeout=180, check=True)
            if stage == 3:
                updated = sha256_file(work / "build/libninja.a")
                require(updated != archive, "version edit left libninja.a unchanged")
                archive = updated
            dest = root / str(stage)
            result = subprocess.run([cc, "-Lbuild", "-B../shim/", "-fuse-ld=bfd", "-Wl,--no-fork,--incremental,--stats",
                                     "-o", "ninja", "build/ninja.o", "-lninja"], cwd=work, env=dict(env, DEST=str(dest)),
                                    capture_output=True, text=True, timeout=180)
            dest.with_suffix(".log").write_text(result.stdout + result.stderr)
            routes = re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", result.stderr, re.M)
            require(result.returncode == 0 and routes == [route], f"{cc} #{stage}: expected {route}, got {result.stderr}")
            if stage == 2 and route == "startup":
                require("InspectionBytePolicy" in result.stderr, f"unexpected GCC fallback: {result.stderr}")
            exe = work / "ninja"
            manifest = read_manifest(dest)
            archive_input(manifest, archive)
            digest = manifest["output_sha256"]
            require(digest == sha256_file(exe), f"{cc} #{stage}: inconsistent capture")
            if stage in (2, 3):
                require(previous.name != digest, f"{cc} #{stage}: edit left output unchanged")
            if route == "null-link":
                require(previous.name == digest, "restart rewrote ninja")
            version = subprocess.check_output([exe, "--version"], cwd=work, timeout=10)
            require(version.strip() == (b"1.12.2" if stage >= 3 else b"1.12.1"), f"unexpected version {version!r}")
            help_result = subprocess.run([exe, "--help"], cwd=work, capture_output=True, timeout=10)
            require(help_result.returncode == 1, "unexpected Ninja help exit code")
            help_text = help_result.stdout + help_result.stderr
            require((b"[outputs...]" if stage >= 2 else b"[targets...]") in help_text, "wrong Ninja help")
            f_replay = pool.submit(replay, args.validator, dest, initial=initial)
            f_stale = pool.submit(reject_stale, args.validator, dest, initial, previous, quiet=True) if stage in (2, 3) else None
            f_switch = pool.submit(reject, args.validator, work, dest, "switch", initial, quiet=True) if stage == 3 else None
            log(cc, stage, route, f_replay.result())
            if f_stale is not None:
                log("  stale", f_stale.result())
            if f_switch is not None:
                log(" ", "switch", f_switch.result())
            if test_inputs and stage in (0, 3, 4):
                # The leaf edit affects only ninja.o. Both consumers must
                # read precisely the same archive across the shared edit.
                prior_test = test_publication(args, work, env, test_inputs, stage, archive, prior_test, jobs, log)
                log("  shared libninja.a", archive)
            if route == "startup":
                initial = dest
            previous = dest / digest


def lld_link(args, work, env, jobs, log):
    # Reuse the exact Clang objects. LLD places backward archive pulls
    # differently and interleaves imported pointer writes with GOT slots.
    root = work.parent
    capture = root / "capture-lld"
    (root / "shim/ld.lld").symlink_to("ld.bfd")
    (root / "ld.lld").symlink_to(args.linker)
    env = dict(env, DRIVER=str(root / "ld.lld"), DEST=str(capture))
    subprocess.run(["clang++", "-B../shim/", "-fuse-ld=lld", "-Wl,--no-incremental,--no-fork",
                    "-o", "ninja-lld", "build/ninja.o", "build/libninja.a"],
                   cwd=work, env=env, check=True, timeout=120)
    manifest = read_manifest(capture)
    require(sha256_file(work / "ninja-lld") == manifest["output_sha256"],
            "wrong ld.lld capture")
    with ThreadPoolExecutor(max_workers=max(2, jobs)) as pool:
        f_replay = pool.submit(replay, args.validator, capture)
        f_exercise = pool.submit(exercise, work, "ninja-lld")
        f_rejects = [(name, pool.submit(reject, args.validator, work, capture, name, quiet=True))
                     for name in ("code", "switch", "string")]
        log("clang++ ld.lld", f_replay.result())
        f_exercise.result()
        for name, future in f_rejects:
            log(" ", name, future.result())


def google_test(args, work, env, jobs, log):
    # Use Ninja's upstream Linux ninja_test target, with the same hidden
    # symbols and disabled RTTI as its library. Leave exceptions enabled.
    data = args.gtest.read_bytes()
    require(hashlib.sha256(data).hexdigest() == "2f54382b5d13d6cd0be2afc524f1e510d37f8ba78c2d439c5bea64ef37e30d01",
            "wrong GoogleTest 1.16.0 source archive")
    root = work.parent / "gtest"
    root.mkdir()
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(root, filter="data")
    lib = root / "googletest-1.16.0/googletest"
    listing = (work / "CMakeLists.txt").read_text().split("add_executable(ninja_test", 1)[1].split(")", 1)[0]
    sources = re.findall(r"^    (src/[a-z_]+\.cc)$", listing, re.M)
    require(len(sources) == 20, "unexpected Ninja test sources")
    env = dict(env, DEST=str(root / "capture"))

    def compile_object(path):
        obj = root / (path.stem + ".o")
        subprocess.run(["clang++", "-std=c++17", "-I", lib / "include", "-I", lib, "-I.", "-O1",
                        "-fno-rtti", "-fvisibility=hidden", "-DUSE_PPOLL", "-c", path, "-o", obj],
                       cwd=work, env=env, check=True, timeout=120)
        return obj

    all_sources = [lib / "src/gtest-all.cc", *(Path(src) for src in sources)]
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        compiled = list(pool.map(compile_object, all_sources))
    static = root / "libgtest.a"
    subprocess.run(["ar", "crs", static, compiled[0]], check=True, timeout=30)
    objects = compiled[1:]
    exe = root / "ninja_test"
    inputs = [*objects, "build/libninja.a", static, "-pthread"]
    subprocess.run(["clang++", *env["LDFLAGS"].split(), "-o", exe, *inputs],
                   cwd=work, env=env, check=True, timeout=120)
    capture = root / "capture"
    manifest = read_manifest(capture)
    require(sha256_file(exe) == manifest["output_sha256"], "wrong test capture")
    with ThreadPoolExecutor(max_workers=max(2, jobs)) as pool:
        f_replay = pool.submit(replay, args.validator, capture)
        f_reject = pool.submit(reject, args.validator, root, capture, "rtti", quiet=True)
        f_tests = pool.submit(run_tests, exe, env, "tests", quiet=True)
        log("ninja_test", f_replay.result())
        log(" ", "rtti", f_reject.result())
        log(f_tests.result())
    return inputs


def run_tests(exe, env, label, *, quiet=False):
    root = exe.parent
    # Omit the subprocess suite with its intentional signals and 1024+
    # simultaneous child processes. Require the remaining suites to run.
    with (root / f"{label}.log").open("xb") as log:
        subprocess.run([exe, "--gtest_filter=-SubprocessTest.*", f"--gtest_output=json:{label}.json"],
                       cwd=root, env=env, stdout=log, stderr=subprocess.STDOUT, check=True, timeout=120)
    result = json.loads((root / f"{label}.json").read_bytes())
    cases = [case for suite in result["testsuites"] for case in suite["testsuite"]]
    require(len(cases) == 381 and not result["failures"] and all(case["result"] == "COMPLETED" for case in cases),
            "incomplete Ninja tests")
    message = "ninja_test passed 381 tests (excluding SubprocessTest)"
    if not quiet:
        print(message, flush=True)
    return message


def check_compiler(args, cc, source, jobs, *, emit=None):
    def log(*parts):
        line = " ".join(str(part) for part in parts)
        if emit is None:
            print(line, flush=True)
        else:
            emit.append(line)

    work, capture, env = build(args, cc, source, jobs)
    with ThreadPoolExecutor(max_workers=max(2, jobs)) as pool:
        f_replay = pool.submit(replay, args.validator, capture)
        f_exercise = pool.submit(exercise, work)
        f_rejects = [(name, pool.submit(reject, args.validator, work, capture, name, quiet=True))
                     for name in ("code", "switch", "string")]
        log(cc, f_replay.result())
        f_exercise.result()
        for name, future in f_rejects:
            log(" ", name, future.result())
    if cc == "g++":
        weak_version(args.validator, work, env, log)
    if cc == "clang++" and args.lld:
        lld_link(args, work, env, jobs, log)
    test_inputs = google_test(args, work, env, jobs, log) if cc == "clang++" and args.gtest else None
    if args.edits:
        history(args, cc, work, env, jobs, log, test_inputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("source", "snapshot", "linker", "validator", "ninja", "destination"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    parser.add_argument("--compiler", choices=("g++", "clang++"), action="append")
    parser.add_argument("--edits", action="store_true", help="also check a leaf edit and an archive edit")
    parser.add_argument("--lld", action="store_true", help="also link the cold Clang inputs via ld.lld")
    parser.add_argument("--gtest", type=Path,
                        help="build ninja_test with clang++ and googletest_1.16.0.orig.tar.gz, "
                             "including archive replacement and restart when paired with --edits")
    args = parser.parse_args()
    if (args.gtest or args.lld) and args.compiler and "clang++" not in args.compiler:
        parser.error("--gtest and --lld need the clang++ profile")
    args.linker = args.linker.resolve(strict=True)
    args.snapshot = args.snapshot.resolve(strict=True)
    args.ninja = args.ninja.resolve(strict=True)
    source = args.source.read_bytes()
    require(hashlib.sha256(source).hexdigest() == NINJA_SHA256, "wrong Ninja 1.12.1 source archive")
    args.destination = args.destination.resolve()
    args.destination.mkdir()
    compilers = tuple(args.compiler or ("g++", "clang++"))
    total_jobs = min(4, os.cpu_count() or 2)
    if len(compilers) == 1:
        check_compiler(args, compilers[0], source, total_jobs)
    else:
        per_compiler = max(1, total_jobs // len(compilers))
        logs = {cc: [] for cc in compilers}
        with ThreadPoolExecutor(max_workers=len(compilers)) as pool:
            futures = {cc: pool.submit(check_compiler, args, cc, source, per_compiler, emit=logs[cc])
                       for cc in compilers}
            error = None
            for cc in compilers:
                try:
                    futures[cc].result()
                except Exception as exc:
                    if error is None:
                        error = exc
                for line in logs[cc]:
                    print(line, flush=True)
            if error is not None:
                raise error


if __name__ == "__main__":
    main()
