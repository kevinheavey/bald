"""Link a rustc PIE with panic handling, local-exec TLS and Drop in the executable."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import damaged, sections
from link_libc import ARGS
from link_reference_tools import at, require, run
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


def frames(data, standard):
    sec = sections(data)
    off, size = sec[".eh_frame"]
    header, length = sec[".eh_frame_hdr"]
    pos = off
    cies = []
    records = []
    while pos < off+size-4:
        n, back = struct.unpack_from("<II", data, pos)
        require(n >= 16 and n%4 == 0, "invalid Rust frame extent")
        if back == 0:
            cies.append(pos)
        else:
            require(pos+4-back == cies[-1], "backlink to wrong CIE group")
            pc = pos+8+struct.unpack_from("<i", data, pos+8)[0]
            records.append((pc, pos))
        pos += 4+n
    require(pos == off+size-4 and length == 12+len(records)*8, "invalid frame count")
    keys = [(header+pc, header+fde) for pc, fde in
            struct.iter_unpack("<ii", data[header+12:header+length])]
    require(keys == sorted(records), "unsorted or incomplete Rust index")
    names = [data[p+9:p+14].split(b"\0", 1)[0] for p in cies]
    require(names == ([b"zR", b"zPLR"] if standard else [b"zPLR"]), names)
    return cies[-1]-off


def got_fields(source, data, sites, standard):
    # Replay the packing of the individual .text.* contributions after the startup stub.
    headers, = struct.unpack_from("<Q", source, 40)
    code, _ = sections(data)[".text"]
    cursor = code+33
    fields = []
    slots = {}
    loads = []
    sec = sections(source)
    for i, (name, (pos, length)) in enumerate(sec.items(), 1):
        if not name.startswith(".text.") or not length:
            continue
        alignment, = struct.unpack_from("<Q", source, headers+64*i+48)
        cursor = (cursor+alignment-1)//alignment*alignment
        if ".rela"+name in sec:
            for offset, info, _ in relocations(source, ".rela"+name):
                if info % 2**32 != 9:
                    continue
                p = cursor+offset
                fields.append(p-code)
                width = 2 if source[pos+offset-2:pos+offset] == b"\xff\x15" else 3
                if width == 3:
                    loads.append(p-code-3)
                require(data[p-width:p] == source[pos+offset-width:pos+offset], "changed opcode")
                dest = at(data, p+4+struct.unpack_from("<i", data, p)[0])
                require(slots.setdefault(info >> 32, dest) == dest, "distinct slots for repeated call")
        cursor += length
    require(len(sites) == len(slots) < len(fields) and set(slots.values()) == set(sites),
            "incorrect GOT slot sharing")
    if standard:
        require(loads, "missing indirect allocator load")
    return fields, loads


def inspect(ref, args, obj, path, runtime, standard):
    data = path.read_bytes()
    sec = sections(data)
    dynamic = run("readelf", "-Wd", path)
    require("RUNPATH" in dynamic and runtime.name in dynamic, "missing Rust dependency")
    symbols = run("readelf", "-Wr", path)
    for name in ["rust_eh_personality", "_Unwind_Resume@GCC_3.0", "catch_unwind", "rust_dealloc"]:
        require(name in symbols, name)
    _, template, size, length, _ = tls_header(data)
    require(size == length == 4 and data[template:template+4] == struct.pack("<I", 41),
            "incorrect thread-local counter")
    rows = relocations(data, ".rela.dyn")
    got, width = sec[".got"]
    sites = [at(data, site) for site, info, _ in rows if info % 2**32 == 6]
    require(sites == list(range(got, got+width, 8)), "incomplete GOT")
    targets = [target for _, info, target in rows if info == 8]
    require(targets and all(at(data, target) < len(data) for target in targets), "unmapped data pointer")
    if standard:
        require("lang_start_internal" in symbols and "args_os" in symbols, "missing Rust startup")
    fields, loads = got_fields(obj.read_bytes(), data, sites, standard)
    cie = frames(data, standard)
    changes = [(".text", off) for off in loads]
    changes.extend([
        (".text", fields[0]-1), (".text", fields[-1]), (".got", width-1), (".tdata", 1),
        (".gcc_except_table", 2), (".eh_frame", cie+19), (".eh_frame", cie+49),
        (".eh_frame_hdr", 24), (".rela.dyn", 8), (".rela.dyn", 24+12),
        (".rela.dyn", 24*len(rows)-8),
    ])
    if standard:
        changes.extend([(".eh_frame", 28), (".eh_frame", cie+36), (".eh_frame", cie+4)])
        # A real record boundary in the same section, but the wrong CIE.
        broken = bytearray(obj.read_bytes())
        first = sections(broken)[".eh_frame"][0]
        struct.pack_into("<I", broken, first+cie+36, cie+36)
        Path("wrong-group.o").write_bytes(broken)
        run(ref, "-o", "bad", *args[:-1], "wrong-group.o", failure="invalid exception FDE")
        require(not Path("bad").exists(), "accepted cross-group FDE")
    for label, delta in changes:
        damaged(ref, path, args, label, delta, "uncaught exception")


def invalid(ref, args, obj, runtime):
    data = obj.read_bytes()
    sec = sections(data)
    rows = relocations(data, ".rela.text.main")
    i, offset = next((i, r[0]) for i, r in enumerate(rows) if r[1] % 2**32 == 9)
    table, size = sec[".gcc_except_table.main"]
    actions = data.index(b"\x7f\0\x01\0", table, table+size)
    pointer = next(label for label in sec if label.startswith(".rela.data.rel.ro."))
    for pos in [actions, actions+2, sec[".text.main"][0]+offset-2,
                sec[".rela.text.main"][0]+i*24+16, sec[pointer][0],
                sec[".rela.data.DW.ref.rust_eh_personality"][0]+16]:
        bad = bytearray(data)
        bad[pos] ^= 1
        Path("bad.o").write_bytes(bad)
        run(ref, "-o", "bad", *args[:-1], "bad.o", failure="uncaught exception")
        require(not Path("bad").exists(), "published invalid Rust input")
    bad = bytearray(runtime.read_bytes())
    start, size = sections(bad)[".dynstr"]
    bad[bad.index(b"rust_eh_personality\0", start, start+size)] ^= 1
    Path("bad.so").write_bytes(bad)
    run(ref, "-o", "bad", *args[:-2], "bad.so", obj, failure="Rust")
    run(ref, "-o", "bad", *ARGS, obj, failure="uncaught exception")
    run(ref, "-o", "bad", "-rpath", "", *args[2:], failure="invalid RUNPATH")


def replay(ref, bald, rustc, libdir, runtime, report, standard):
    path = Path(("std-" if standard else "c-")+("panic" if report else "resume"))
    obj = path.with_suffix(".o")
    flags = ["--cfg", "report"] if report else []
    if not standard:
        flags.extend(["--cfg", "c_entry", "-Cforce-unwind-tables=n"])
    run(rustc, "--edition=2024", "-Copt-level=2", "-Cprefer-dynamic", "-Cpanic=unwind",
        "-Crelocation-model=pie", "--emit=obj", *flags, SOURCE, "-o", obj)
    args = ["-rpath", libdir, *ARGS, "--rust-std", runtime, obj]
    for mode, out in [([], path), (["-z", "now"], path.with_suffix(".now"))]:
        run(ref, "-o", out, *mode, *args)
        run(ref, "--check", out, *mode, *args)
        execute(out, report)
    inspect(ref, args, obj, path, runtime, standard)
    for linker, extra in [("gnu", ["-fuse-ld=bfd"])] + ([("bald", ["-B./bin/"])] if bald else []):
        other = path.with_suffix("."+linker)
        run("gcc", *extra, "-pie", "-Wl,-rpath,"+str(libdir), "-o", other, obj, runtime, "-lgcc_s")
        execute(other, report)
    if not report and not standard:
        invalid(ref, args, obj, runtime)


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
