"""Execute Rust spawn, scoped threads, join after panic, and TLS destruction."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import damaged, frame_index, sections
from link_dynamic_objects import link
from link_libc import ARGS
from link_reference_tls import tls_header
from link_reference_tools import rela_entries, require, run, symbol_name


SOURCE = Path(__file__).with_suffix(".rs").resolve()


def execute(path):
    for env in [{}, {"LD_BIND_NOW": "1", "RUST_MIN_STACK": "3145728"}, {"LD_BIND_NOT": "1"}]:
        proc = subprocess.run([path.resolve()], env=env, capture_output=True, timeout=15)
        require((proc.returncode, proc.stdout, proc.stderr) == (42, b"", b""), (path, env, proc))


def inspect(ref, path, args, mutate):
    data = path.read_bytes()
    sec = sections(data)
    frame_index(data, True)
    _, off, size, _, _ = tls_header(data)
    require(size >= 4 and struct.pack("<I", 23) in data[off:off+size], "missing TLS value")
    # The generated stack-size code uses a shared libstd static. Multiple
    # RIP-relative loads must share the address of the same object.
    syms, length = sec[".dynsym"]
    names = {i: symbol_name(data, sec, i, True) for i in range(length//24)}
    [index] = [i for i, name in names.items() if b"spawn_unchecked" in name and name.endswith(b"MIN")]
    info = syms+24*index+4
    require(struct.unpack_from("<BBHQQ", data, info) == (0x11, 0, 0, 0, 0), "wrong data symbol")
    [(row, slot, kind, _, addend)] = [r for r in rela_entries(data, sec, ".rela.dyn") if r[3] == index]
    got, n = sec[".got"]
    require(kind == 6 and addend == 0 and got <= slot < got+n, "wrong data relocation")
    text, n = sec[".text"]
    loads = [p for p in range(text+3, text+n-3)
             if data[p-3] in (0x48, 0x4c) and data[p-2] == 0x8b and data[p-1] & 0xc7 == 5
             and p+4+struct.unpack_from("<i", data, p)[0] == slot]
    require(len(loads) >= 2, "expected repeated stack-size loads")
    if mutate:
        for label, delta in [(".dynsym", info-syms), (".rela.dyn", row-sec[".rela.dyn"][0]+12),
                             (".text", loads[-1]-text), (".tdata", 0)]:
            damaged(ref, path, args, label, delta, "uncaught exception")
    return names[index]


def invalid_runtime(ref, runtime, args, name):
    data = runtime.read_bytes()
    sec = sections(data)
    syms, length = sec[".dynsym"]
    base, n = sec[".dynstr"]
    offset = data.index(name+b"\0", base, base+n)-base
    [p] = [p for p in range(syms, syms+length, 24) if struct.unpack_from("<I", data, p)[0] == offset]
    require(data[p+4] == 0x11, "expected a strong Rust data export")
    for size in [0, 2**64-1]:
        bad = bytearray(data)
        struct.pack_into("<Q", bad, p+16, size)
        Path("bad.so").write_bytes(bad)
        run(ref, "-o", "bad", *args, "bad.so", "worker.o", failure="unresolved import")
        require(not Path("bad").exists(), "accepted invalid libstd object extent")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    rustc = Path(run("rustc", "--print", "sysroot").strip()) / "bin" / "rustc"
    libdir = Path(run("rustc", "--print", "target-libdir").strip())
    [runtime] = libdir.glob("libstd-*.so")
    with tempfile.TemporaryDirectory() as directory, chdir(directory):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        run(rustc, "--edition=2024", "-Copt-level=2", "-Cprefer-dynamic", "-Cpanic=unwind",
            "-Crelocation-model=pie", "--emit=obj", SOURCE, "-o", "worker.o")
        base = ["-rpath", libdir, *ARGS, "--rust-std"]
        for i, flags in enumerate([[], ["-z", "now", "-z", "relro", "-z", "pack-relative-relocs"]]):
            out = Path(f"worker-{i}")
            options = [*flags, *base, runtime, "worker.o"]
            link(ref, out, options)
            execute(out)
            name = inspect(ref, out, options, not i)
            if not i:
                invalid_runtime(ref, runtime, base, name)
        for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
            run("gcc", option, "-pie", "-Wl,-rpath,"+str(libdir), "-o", "other",
                "worker.o", runtime, "-lgcc_s")
            execute(Path("other"))
            run(ref, "--compare-unwind", "other", *options)
    print("Rust thread creation, TLS destruction, panic joins and libstd data imports passed")


if __name__ == "__main__":
    main()
