"""Link a rustc PIE with panic handling, local-exec TLS and Drop in the executable."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import sections
from link_libc import INTERP
from link_libc_mixed import scan
from link_libc_throw import changed_input, unread_table
from link_libc_unwind_compare import directory
from link_reference_tools import (
    at, compare_file, compare_linked, hosted, refuse_flips, require, run, symbol_name, symbols,
)
from link_reference_tls import tls_header


SOURCE = Path(__file__).with_suffix(".rs").resolve()


def execute(path, report):
    for mode in [None, "LD_BIND_NOW", "LD_BIND_NOT"]:
        env = dict(os.environ, RUST_BACKTRACE="0")
        for key in ["LD_BIND_NOW", "LD_BIND_NOT", "LD_LIBRARY_PATH"]:
            env.pop(key, None)
        if mode:
            env[mode] = "1"
        for args, value in [([], 57), (["panic"], 42)]:
            p = subprocess.run([path.resolve(), *args], capture_output=True, timeout=10, env=env)
            require((p.returncode, p.stdout) == (value, b""), (path, args, mode, p))
            if report and args:
                require(b"expected panic" in p.stderr and SOURCE.name.encode() in p.stderr, p)
            else:
                require(not p.stderr, p)


def relocations(data, label):
    off, size = sections(data)[label]
    return list(struct.iter_unpack("<QQq", data[off:off+size]))


def linked(runtime, *inputs):
    # The runtime is a dynamic library with thread-local variables, and frames that libgcc_s unwinds.
    return hosted("-rpath", runtime.parent, *inputs, runtime, "-lgcc_s", INTERP)


def got_fields(source, path, sites, standard):
    """Where the program refers to the GOT for the object, from the symbol of each input section."""
    data = path.read_bytes()
    names = symbols(path)
    sec = sections(source)
    places = {}
    for i in range(sec[".symtab"][1]//24):
        section, value = struct.unpack_from("<HQ", source, sec[".symtab"][0]+24*i+6)
        name = symbol_name(source, sec, i, False).decode()
        if name in names and section:
            places[section] = names[name][0]-value
    fields = []
    slots = {}
    loads = []
    for i, (name, (pos, _)) in enumerate(sec.items(), 1):
        # The compiler inlines lang_start into main. No call reaches the function itself.
        if not name.startswith(".text.") or ".rela"+name not in sec or "10lang_start" in name:
            continue
        for offset, info, _ in relocations(source, ".rela"+name):
            if info % 2**32 != 9:
                continue
            address = places[i]+offset
            p = at(data, address)
            fields.append(p)
            width = 2 if source[pos+offset-2:pos+offset] == b"\xff\x15" else 3
            if width == 3:
                loads.append(p-3)
            require(data[p-width:p] == source[pos+offset-width:pos+offset], "changed opcode")
            dest = address+4+struct.unpack_from("<i", data, p)[0]
            require(slots.setdefault(info >> 32, dest) == dest, "distinct slots for repeated call")
    require(len(slots) == len(set(slots.values())) < len(fields) and set(slots.values()) <= sites,
            "incorrect GOT slot sharing")
    if standard:
        require(loads, "missing indirect allocator load")
    return fields, loads


def inspect(ref, args, obj, path, runtime, standard):
    data = path.read_bytes()
    sec = sections(data)
    dynamic = run("readelf", "-Wd", path)
    require("RUNPATH" in dynamic and runtime.name in dynamic, "missing Rust dependency")
    listing = run("readelf", "-Wr", path)
    for name in ["rust_eh_personality", "_Unwind_Resume@GCC_3.0", "catch_unwind", "rust_dealloc"]:
        require(name in listing, name)
    _, template, size, length, _ = tls_header(data)
    require(size == length == 4 and data[template:template+4] == struct.pack("<I", 41),
            "incorrect thread-local counter")
    rows = relocations(data, ".rela.dyn")
    sites = {site for site, info, _ in rows if info % 2**32 == 6}
    targets = [target for _, info, target in rows if info == 8]
    require(targets, "missing data pointer")
    for target in targets:
        at(data, target)
    if standard:
        require("lang_start_internal" in listing and "args_os" in listing, "missing Rust startup")
    fields, loads = got_fields(obj.read_bytes(), path, sites, standard)
    frames = directory(data)[2].values()
    key, fde, cie = min((row for row in frames if data[row[2]+9:row[2]+13] == b"zPLR"), key=lambda row: row[1])
    rela = sec[".rela.dyn"][0]
    lsda = sec[".gcc_except_table"][0]
    # The symbol of a GOT entry, and the target of a relative pointer.
    entry, = [i for i, (site, *_) in enumerate(rows) if site == min(sites)]
    relative = max(i for i, (_, info, _) in enumerate(rows) if info == 8)
    flips = [*loads, fields[0]-1, fields[-1], template+1, lsda+2, cie+19, fde+4, fde+17, key+4,
             rela+8, rela+24*entry+12, rela+24*relative+16]
    if standard:
        broken = bytearray(obj.read_bytes())
        cies, records = scan(broken)
        # A real record boundary in the same section, but the wrong CIE.
        p, other = next((p, other) for p, cie, _ in records for other in cies if cie != other and other < p)
        struct.pack_into("<I", broken, p+4, p+4-other)
        changed_input(ref, path, broken, *linked(runtime, "bad.o"))
    refuse_flips(ref, path, args, flips)


def invalid(ref, obj, path, runtime):
    args = linked(runtime, "bad.o")
    data = obj.read_bytes()
    sec = sections(data)
    rows = relocations(data, ".rela.text.main")
    i, offset = next((i, r[0]) for i, r in enumerate(rows) if r[1] % 2**32 == 9)
    table, size = sec[".gcc_except_table.main"]
    actions = data.index(b"\x7f\0\x01\0", table, table+size)
    pointer = next(label for label in sec if label.startswith(".rela.data.rel.ro."))
    personality = sec[".rela.data.DW.ref.rust_eh_personality"][0]+16
    for pos in [actions, actions+2, personality, sec[".text.main"][0]+offset-2,
                sec[".rela.text.main"][0]+i*24+16, sec[pointer][0]]:
        bad = bytearray(data)
        bad[pos] ^= 1
        if pos in (actions, actions+2, personality):
            unread_table(ref, bad, *args)
        else:
            changed_input(ref, path, bad, *args)
    bad = bytearray(runtime.read_bytes())
    start, size = sections(bad)[".dynstr"]
    bad[bad.index(b"rust_eh_personality\0", start, start+size)] ^= 1
    Path("bad.so").write_bytes(bad)
    run(ref, "-o", "bad", *linked(Path("bad.so"), obj),
        failure="undefined reference to `rust_eh_personality'")
    run(ref, "-o", "bad", *hosted(obj), failure="undefined reference to ")


def replay(ref, bald, rustc, libdir, runtime, report, standard):
    path = Path(("std-" if standard else "c-")+("panic" if report else "resume"))
    obj = path.with_suffix(".o")
    flags = ["--cfg", "report"] if report else []
    if not standard:
        flags.extend(["--cfg", "c_entry", "-Cforce-unwind-tables=n"])
    run(rustc, "--edition=2024", "-Copt-level=2", "-Cprefer-dynamic", "-Cpanic=unwind",
        "-Crelocation-model=pie", "--emit=obj", *flags, SOURCE, "-o", obj)
    args = linked(runtime, obj)
    for mode, out in [([], path), (["-z", "now"], path.with_suffix(".now")),
                      (["-z", "relro", "-z", "pack-relative-relocs"], path.with_suffix(".packed"))]:
        run(ref, "-o", out, *mode, *args)
        compare_file(ref, out, *mode, *args)
        execute(out, report)
        if out.suffix == ".packed":
            require(".relr.dyn" in sections(out.read_bytes()), "missing packed Rust pointers")
    inspect(ref, args, obj, path, runtime, standard)
    for linker, extra in [("gnu", ["-fuse-ld=bfd"])] + ([("bald", ["-B./bin/"])] if bald else []):
        other = path.with_suffix("."+linker)
        run("gcc", *extra, "-pie", "-Wl,-rpath,"+str(libdir), "-o", other, obj, runtime, "-lgcc_s")
        execute(other, report)
        compare_linked(ref, other)
    if not report and not standard:
        invalid(ref, obj, path, runtime)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    # Resolve the toolchain before leaving the repository with its rust-toolchain pin.
    rustc = Path(run("rustc", "--print", "sysroot").strip()) / "bin" / "rustc"
    libdir = Path(run("rustc", "--print", "target-libdir").strip())
    [runtime] = libdir.glob("libstd-*.so")
    with tempfile.TemporaryDirectory() as directory, chdir(directory):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        for standard in [False, True]:
            for report in [False, True]:
                replay(ref, bald, rustc, libdir, runtime, report, standard)
    print("Lean Rust PIEs passed lang_start, panic, catch_unwind, Drop, thread_local!, GOT and pointer checks")


if __name__ == "__main__":
    main()
