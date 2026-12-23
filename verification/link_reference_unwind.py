"""Read the generated unwind index and unwind through real Rust and C++ frames."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_reference import named_sections
from link_reference_frame_audit import audit
from link_reference_tools import assemble, at, check_link, execute, refuse_flips, require, run, symbols

ROOT = Path(__file__).resolve().parent


def index(path, names, shared=False):
    data = path.read_bytes()
    [frame] = named_sections(data, ".eh_frame")
    [header] = named_sections(data, ".eh_frame_hdr")
    va, off, size = struct.unpack_from("<QQQ", data, frame+16)
    base, pos, length = struct.unpack_from("<QQQ", data, header+16)
    require(at(data, base) == pos and at(data, va) == off, "missing unwind load")
    ph = struct.unpack_from("<Q", data, 32)[0]
    count = struct.unpack_from("<H", data, 56)[0]
    [p] = [p for p in range(ph, ph+56*count, 56) if struct.unpack_from("<I", data, p)[0] == 0x6474e550]
    require(struct.unpack_from("<I6Q", data, p+4) == (4, pos, base, base, length, length, 4),
            "wrong PT_GNU_EH_FRAME")
    tags, delta, n = struct.unpack_from("<IiI", data, pos)
    require((tags, base+4+delta, n, length) == (0x3b031b01, va, len(names), 12+8*len(names)),
            "wrong unwind header")
    # Walk record lengths independently from the sorted data-relative pointers.
    records = []
    cursor = 24
    changes = [p+8, pos, pos+8, off+8]
    if not shared:
        # With the table, an unwinder needs neither the segment's flags nor where the records start and end.
        changes.extend([p+4, pos+4, off+size-4])
    while cursor < size-4:
        r = off+cursor
        width, back, relative, span = struct.unpack_from("<IIiI", data, r)
        require(back == cursor+4 and width >= 16 and width % 4 == 0 and span, "malformed FDE")
        records.append((va+cursor+8+relative, va+cursor))
        changes.extend([r+4, r+8, r+12, r+16, r+width+3])
        cursor += 4+width
        if not shared or cursor < size-4:
            # Before the end, one more byte is only another DW_CFA_nop.
            changes.append(r)
    require(cursor+4 == size and data[off+cursor:off+size] == bytes(4), "missing terminator")
    entries = []
    for i in range(n):
        r = pos+12+i*8
        pc, fde = struct.unpack_from("<ii", data, r)
        entries.append((pc+base, fde+base))
        changes.extend([r, r+4])
    if shared:
        table = {name: (int(value, 16), kind) for value, kind, name in
                 (line.split() for line in run("nm", "-D", "--defined-only", path).splitlines())}
    else:
        table = symbols(path)
    require(entries == sorted(records), "inconsistent unwind table")
    require([pc for pc, _ in entries] == sorted(table[name][0] for name in names), "wrong live keys")
    return changes


def checked(ref, out, args, names, shared=False):
    run(ref, "-o", out, *args)
    check_link(ref, out, *args)
    repeat = out.with_suffix(".repeat")
    run(ref, "-o", repeat, *args)
    data = out.read_bytes()
    require(data == repeat.read_bytes(), "unstable unwind table")
    changes = index(out, names, shared)
    if shared:
        return refuse_flips(ref, out, args, changes)
    for offset in changes:
        bad = bytearray(data)
        bad[offset] ^= 1
        Path("bad").write_bytes(bad)
        run(ref, "--check", "bad", *args, failure="does not satisfy")


def mixed(ref):
    start = assemble("start", """
        .globl _start
        _start:
            call live
            mov %eax,%edi
            mov $60,%eax
            syscall
    """)
    obj = assemble("mixed", """
        .section .text.dead,"ax",@progbits
        .globl dead
        dead:
            .cfi_startproc
            ret
            .cfi_endproc
        .section .text.live,"ax",@progbits
        .globl live
        live:
            .cfi_startproc
            mov $42,%eax
            ret
            .cfi_endproc
        .globl sibling
        sibling:
            .cfi_startproc
            ret
            .cfi_endproc
    """)
    run("ar", "rcs", "frames.a", obj)
    for gc, source in [(True, obj), (True, "frames.a"), (False, obj)]:
        flags = ["--gc-sections"] if gc else ["--eh-frame-hdr"]
        out = Path(f"mix-{gc}-{source.replace('.', '-')}")
        checked(ref, out, [*flags, start, source], ["live", "sibling"] + ([] if gc else ["dead"]))
        require(("dead" in symbols(out)) != gc, "FDE retained dead code")
        execute(out, 42)


def libraries(ref, bald):
    from link_dynamic_unwind import compare, pie
    # No frame registration by the host. Exceptions must cross both DSOs.
    tools = [ref, "ld.bfd"] + ([bald] if bald else [])
    if shutil.which("ld.lld"):
        tools.append("ld.lld")
    for tool in tools:
        root = Path(tool).name
        Path(root).mkdir()
        with chdir(root):
            for lib, obj, deps, names in [
                ("librust.so", "rust.o", [], ["rust_step"]),
                ("libcpp.so", "cpp.o", ["librust.so"], ["cpp_step", "discarded"]),
            ]:
                inputs = ["-shared", "-soname", lib, "--eh-frame-hdr", "../"+obj]
                args = [*inputs, *deps]
                if tool == ref:
                    checked(ref, Path(lib), args, names, True)
                else:
                    run(tool, "--hash-style=both", "-o", lib, *args)
                providers = [Path("..", ref.name, x) for x in deps]
                compare(ref, Path(lib), [*inputs, *providers])
            for env in [[], ["LD_BIND_NOW=1"]]:
                for folder in [Path.cwd(), Path.cwd()/"bare"]:
                    run("env", f"LD_LIBRARY_PATH={folder}", *env,
                        "../host", "--shared", folder/"libcpp.so")
    pie(ref, tools)


def languages(ref, bald, shared):
    run("rustc", "--edition=2024", "--crate-type=staticlib", ROOT/"link_unwind_host.rs",
        "-o", "host.a")
    run("g++", "-std=c++17", "-O2", ROOT/"link_unwind_host.cc", "host.a",
        "-lpthread", "-ldl", "-lm", "-o", "host")
    run("rustc", "--edition=2024", "--crate-type=lib", "--emit=obj", "-Copt-level=2",
        "-Crelocation-model=pic" if shared else "-Crelocation-model=static", "-Cforce-unwind-tables=y", "-o", "rust.o", "-", source="""
        #![no_std]
        #[unsafe(no_mangle)]
        pub extern "C-unwind" fn rust_step(cb: extern "C-unwind" fn(i32) -> i32, n: i32) -> i32 {
            cb(n + 1) + 1
        }
    """)
    flags = ["-O2", "-fPIC"] if shared else ["-ffunction-sections", "-O0", "-fno-pic"]
    run("g++", *flags, "-x", "c++", "-c", "-o", "cpp.o", "-",
        source="""
        using Callback = int (*)(int);
        extern "C" int rust_step(Callback, int);
        extern "C" int discarded() { return 9; }
        extern "C" int cpp_step(Callback cb, int n) { return rust_step(cb, n+1) + 1; }
    """)
    if shared:
        return libraries(ref, bald)
    args = ["-e", "cpp_step", "--eh-frame-hdr", "--gc-sections", "cpp.o", "rust.o"]
    checked(ref, Path("lean"), args, ["cpp_step", "rust_step"])
    audit(ref, "lean", args)
    run("./host", "lean")
    from link_reference_script_frames import check_script_languages
    check_script_languages(ref, args)
    for linker in ["ld.bfd"] + ([bald] if bald else []):
        run(linker, "-static", "-o", "other", *args)
        audit(ref, "other", args)
        run("./host", "other")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--shared", action="store_true", help="test shared libraries via dlopen")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if not args.shared:
            mixed(ref)
            from link_reference_script_frames import check_script_frames
            check_script_frames(ref, bald)
            from link_reference_declared_runtime import check_declared_runtime
            check_declared_runtime(ref, bald)
        languages(ref, bald, args.shared)
    profile = "shared libraries" if args.shared else "static frame GC"
    print(f"Lean {profile}, search tables, C++ exceptions and Rust panics passed")


if __name__ == "__main__":
    main()
