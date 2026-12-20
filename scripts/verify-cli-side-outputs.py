"""Observe time-trace destinations and split-debug files at the linker output."""

import argparse
import itertools
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import zlib

from elf_facts import Elf
from reference_lld import EXE, reference_lld
from linker_survey import linker_alias


def run(command, flags, work):
    return subprocess.run([*command, *flags], cwd=work, capture_output=True, timeout=20,
                          env={**os.environ, "BALD_CACHE": "0", "BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL": "0"})


def trace_json(data):
    events = json.loads(data)["traceEvents"]
    return any(event.get("ph") == "X" and event.get("name") and "dur" in event for event in events)


def clean(work):
    for child in work.iterdir():
        if child.is_dir():
            shutil.rmtree(child)
        else:
            child.unlink()


def output(mode, image):
    return ["/out:" + image] if mode == "coff" else ["-o", image]


def trace_link(command, flags, work, image, destination):
    clean(work)
    result = run(command, flags, work)
    if result.returncode:
        raise AssertionError((command, flags, result.stderr))
    expected = {image}
    if destination == "-":
        data = result.stdout
    elif destination is None:
        data = None
    else:
        expected.add(destination)
        data = (work / destination).read_bytes()
    if (destination != "-" and result.stdout) or (data is not None and not trace_json(data)):
        raise AssertionError((command, flags, destination, result.stdout[:120]))
    if {p.name for p in work.iterdir()} != expected or not (work / image).stat().st_size:
        raise AssertionError((command, flags, expected, list(work.iterdir())))


def trace_histories(mode, command, driver_flags, obj, work):
    # A mutable output name with an existing extension distinguishes a late
    # append from capturing a stale -o or replacing its extension.
    first, last = "old.bin", "final.v1.bin"
    base = [*driver_flags, str(obj)]
    options = [
        (["--time-trace"], last + ".time-trace.json"),
        (["--time-trace="], last + ".time-trace.json"),
        (["--time-trace=first.json"], "first.json"),
        (["--time-trace=二.json"], "二.json"),
        (["--time-trace=-"], "-"),
    ]
    if mode == "elf":
        options += [(["--plugin-opt=time-trace=plugin.json"], "plugin.json"),
                    (["-plugin-opt", "time-trace="], last + ".time-trace.json")]
    count = 0
    trace_link(command, [*base, *output(mode, last)], work, last, None)
    count += 1
    for (earlier, _), (later, dest) in itertools.product(options, repeat=2):
        for before in (False, True):
            arguments = [*output(mode, first), *earlier, *base]
            newer = output(mode, last)
            arguments.extend([*newer, *later] if before else [*later, *newer])
            trace_link(command, arguments, work, last, dest)
            count += 1
    return count


def inferred_image(mode, command, flags, obj, work):
    clean(work)
    shutil.copyfile(obj, work / "input.obj")
    cmd = [*flags, "--time-trace", "input.obj"]
    result = run(command, cmd, work)
    if mode == "wasm":
        if result.returncode <= 0 or b"no output file specified" not in result.stderr or set(work.iterdir()) != {work / "input.obj"}:
            raise AssertionError((command, cmd, result.stderr, list(work.iterdir())))
        return
    name = {"coff": "input.exe", "mingw": "a.exe"}.get(mode, "a.out")
    trace = name + ".time-trace.json"
    if (result.returncode or {p.name for p in work.iterdir()} != {"input.obj", name, trace}
            or not trace_json((work / trace).read_bytes())):
        raise AssertionError((command, cmd, result.stderr, list(work.iterdir())))


def debug_link(command, flags, work, expected, trace=None):
    clean(work)
    result = run(command, flags, work)
    if result.returncode:
        raise AssertionError((command, flags, result.stderr))
    files = {p.name for p in work.iterdir()}
    if trace is not None and not trace_json((work / trace).read_bytes()):
        raise AssertionError((command, flags, trace))
    if files != {"new.bin"} | ({expected} if expected else set()) | ({trace} if trace else set()):
        raise AssertionError((command, flags, files, expected))
    elf = Elf((work / "new.bin").read_bytes())
    sections = {s["name"]: s for s in elf.sections}
    if not expected:
        assert ".gnu_debuglink" not in sections and ".debug_info" in sections
        return
    debug = (work / expected).read_bytes()
    payload = elf.body(sections[".gnu_debuglink"])
    name = os.fsencode(expected) + bytes(1)
    padded = (len(name) + 3) & ~3
    if (".debug_info" in sections or payload != name.ljust(padded, bytes(1)) + struct.pack("<I", zlib.crc32(debug))
            or not any(s["name"] == ".debug_info" and s["size"] for s in Elf(debug).sections)):
        raise AssertionError((command, flags, expected, payload))


def debug_histories(command, obj, work, *, with_trace):
    options = [None, "--separate-debug-file", "--separate-debug-file=one.dbg", "--separate-debug-file=二.sym",
               "--separate-debug-file="]
    count = 0
    for a, b in itertools.product(options, repeat=2):
        history = [f for f in (a, b) if f]
        expected = (history[-1].partition("=")[2] or "new.bin.dbg") if history else None
        debug_link(command, ["-e", "entry", "-o", "old.bin", *([a] if a else []), str(obj),
                             *([b] if b else []), "-o", "new.bin"], work, expected)
        count += 1
    if not with_trace:
        return count
    # Both bare requests replace the earlier names. Verify both side-file
    # formats in the same link, with the final -o after the requests.
    for reverse in (False, True):
        first = ["--separate-debug-file=kept.sym", "--time-trace=old.json"]
        second = ["--separate-debug-file", "--time-trace"]
        if reverse:
            first.reverse()
            second.reverse()
        debug_link(command, ["-e", "entry", "-o", "old", *first, str(obj), *second, "-o", "new.bin"],
                   work, "new.bin.dbg", trace="new.bin.time-trace.json")
        count += 1
    return count


def trace_image_named_dash(mode, command, flags, obj, work, *, stream_dash):
    signature = {"elf": b"\x7fELF", "coff": b"MZ", "mingw": b"MZ",
                 "macho": b"\xcf\xfa\xed\xfe", "wasm": b"\0asm"}[mode]
    for image in ("-", "./-", "sub/-"):
        stream = stream_dash and image == "-"
        default = "out.time-trace.json" if stream else str(Path(image + ".time-trace.json"))
        for last in ("--time-trace", "--time-trace=", "--time-trace=kept.json"):
            clean(work)
            (work / "sub").mkdir()
            dest = "kept.json" if last.endswith("kept.json") else default
            args = [*flags, "--time-trace=old.json", str(obj), last, *output(mode, image)]
            result = run(command, args, work)
            if result.returncode:
                raise AssertionError((command, args, result.stderr))
            expected = {dest}
            if stream:
                linked = result.stdout
            else:
                expected.add(str(Path(image)))
                linked = (work / image).read_bytes()
                if result.stdout:
                    raise AssertionError((command, args, "unexpected stdout", result.stdout[:60]))
            actual = {str(p.relative_to(work)) for p in work.rglob("*") if p.is_file()}
            if actual != expected or not linked.startswith(signature) or not trace_json((work / dest).read_bytes()):
                raise AssertionError((command, args, actual, expected, linked[:20]))
    return 9


def native_trace_operands(command, obj, work):
    base = ["-e", "entry", "-o", "image", str(obj), "--time-trace=old.json"]
    for words, expected in [
        (["--time-trace-file", "-o"], "-o"),
        (["-time-trace-file", "--separate-debug-file"], "--separate-debug-file"),
        (["--time-trace-file", ""], "image.time-trace.json"),
        (["--time-trace-file="], "image.time-trace.json"),
        (["--time-trace-file=other.json"], "other.json"),
    ]:
        trace_link(command, [*base, *words], work, "image", expected)
    clean(work)
    result = run(command, [*base, "--time-trace-file"], work)
    if result.returncode <= 0 or b"requires an argument" not in result.stderr or list(work.iterdir()):
        raise AssertionError((command, "missing trace-file operand", result.stderr))
    return 6


def rooted_outputs(command, obj, work):
    # Both namespaces are inside the fixture. Observe every file in both,
    # including any path retained after a later request switches back to default.
    for default_trace, default_debug in itertools.product((False, True), repeat=2):
        clean(work)
        shutil.copyfile(obj, work / "in.o")
        logical = work / "outputs"
        logical.mkdir()
        root = work / "root"
        physical = root / logical.relative_to(logical.anchor)
        physical.mkdir(parents=True)
        flags = ["-e", "entry", "in.o", "-o", str(logical / "image"),
                 "--time-trace=" + str(logical / "named.json"),
                 "--separate-debug-file=" + str(logical / "named.sym")]
        if default_trace:
            flags.append("--time-trace")
        if default_debug:
            flags.append("--separate-debug-file")
        result = run(command, [*flags, "--chroot", str(root)], work)
        trace = "image.time-trace.json" if default_trace else "named.json"
        debug = "image.dbg" if default_debug else "named.sym"
        if (result.returncode or list(logical.iterdir()) or {p.name for p in physical.iterdir()} != {"image", debug, trace}
                or not trace_json((physical / trace).read_bytes())):
            raise AssertionError((command, flags, result.stderr, list(logical.iterdir()), list(physical.iterdir())))
    return 4


def survey(bald, mold, top):
    work = top / "work"
    work.mkdir()
    aliases = {}
    for name in ("ld.lld", "ld64.lld", "lld-link", "wasm-ld", "bald", "ld.bfd"):
        alias = top / (name + EXE)
        linker_alias(bald, alias)
        aliases[name] = [alias, "--no-fork"]
    count = 0
    for mode, target, driver, flags in [
        ("elf", "x86_64-linux-gnu", "ld.lld", ["-e", "entry"]),
        ("macho", "arm64-apple-macos11", "ld64.lld", ["-arch", "arm64", "-platform_version", "macos", "11", "11", "-dylib"]),
        ("coff", "x86_64-windows-msvc", "lld-link", ["/entry:entry", "/subsystem:console", "/nodefaultlib"]),
        ("wasm", "wasm32", "wasm-ld", ["--no-entry", "--export=entry"]),
        ("mingw", "x86_64-windows-gnu", "ld.lld", ["-m", "i386pep", "-e", "entry", "--subsystem", "console"]),
    ]:
        obj = top / (mode + ".o")
        subprocess.run(["clang", "--target=" + target, "-g", "-x", "c", "-c", "-", "-o", obj],
                       input=b"int entry(void) { return 7; }", check=True)
        # With -m i386pep, automatic Bald uses the GNU PE driver.
        # GNU opens a regular file named "-" while LLVM streams the image.
        commands = [(aliases[driver], True), (aliases["bald"], mode != "mingw")]
        if mode == "mingw":
            commands.append((aliases["ld.bfd"], False))
        if mode in ("elf", "macho", "coff"):
            commands.append(([reference_lld(driver)], True))
        for cmd, stream_dash in commands:
            count += trace_histories(mode, cmd, flags, obj, work)
            count += trace_image_named_dash(mode, cmd, flags, obj, work, stream_dash=stream_dash)
            inferred_image(mode, cmd, flags, obj, work)
            count += 1
        if mode == "elf":
            for cmd in (aliases["bald"], aliases["ld.bfd"]):
                count += native_trace_operands(cmd, obj, work)
            for cmd in (aliases[driver], aliases["bald"]):
                count += debug_histories(cmd, obj, work, with_trace=True)
                if os.name == "posix":
                    count += rooted_outputs(cmd, obj, work)
            count += debug_histories([mold], obj, work, with_trace=False)
    return count


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--linker", type=Path, required=True)
    p.add_argument("--mold", default="mold", help="reference mold executable for --separate-debug-file")
    args = p.parse_args()
    mold = shutil.which(args.mold)
    if not mold:
        p.error("mold is required for the split-debug comparison")
    with tempfile.TemporaryDirectory() as temp:
        print(f"{survey(args.linker.resolve(strict=True), mold, Path(temp))} side-output links passed")
