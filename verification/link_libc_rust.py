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


def inspect(ref, args, obj, path, runtime):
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
    [(_, _, target)] = [row for row in rows if row[1] == 8]
    require(at(data, target) < len(data), "unmapped data pointer")
    source = obj.read_bytes()
    indirect = [info >> 32 for label in sections(source) if label.startswith(".rela.text.")
                for _, info, _ in relocations(source, label) if info % 2**32 == 9]
    require(len(sites) == len(set(indirect)) < len(indirect), "GOT slot sharing")
    code, size = sec[".text"]
    calls = [p for p in range(code, code+size-5) if data[p:p+2] == b"\xff\x15"]
    targets = [at(data, p+6+struct.unpack_from("<i", data, p+2)[0]) for p in calls]
    require(len(calls) == len(indirect) and set(targets) == set(sites), "bad indirect call")
    for label, delta in [(".text", calls[0]-code), (".text", calls[-1]-code+2),
                         (".got", width-1), (".tdata", 1), (".gcc_except_table", 2),
                         (".eh_frame", 19), (".eh_frame", 49), (".eh_frame_hdr", 24),
                         (".rela.dyn", 8), (".rela.dyn", 24+12),
                         (".rela.dyn", 24*len(rows)-8)]:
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


def replay(ref, bald, rustc, libdir, runtime, report):
    path = Path("panic" if report else "resume")
    obj = path.with_suffix(".o")
    flags = ["--cfg", "report"] if report else []
    run(rustc, "--edition=2024", "-Copt-level=2", "-Cprefer-dynamic", "-Cpanic=unwind",
        "-Crelocation-model=pie", "-Cforce-unwind-tables=n", "--emit=obj", *flags, SOURCE, "-o", obj)
    args = ["-rpath", libdir, *ARGS, "--rust-std", runtime, obj]
    for mode, out in [([], path), (["-z", "now"], path.with_suffix(".now"))]:
        run(ref, "-o", out, *mode, *args)
        run(ref, "--check", out, *mode, *args)
        execute(out, report)
    inspect(ref, args, obj, path, runtime)
    for linker, extra in [("gnu", ["-fuse-ld=bfd"])] + ([("bald", ["-B./bin/"])] if bald else []):
        other = path.with_suffix("."+linker)
        run("gcc", *extra, "-pie", "-Wl,-rpath,"+str(libdir), "-o", other, obj, runtime, "-lgcc_s")
        execute(other, report)
    if not report:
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
        for report in [False, True]:
            replay(ref, bald, rustc, libdir, runtime, report)
    print("Lean Rust PIEs passed panic, catch_unwind, Drop, thread_local!, GOT and pointer checks")


if __name__ == "__main__":
    main()
