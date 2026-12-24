"""Execute Rust spawn, scoped threads, join after panic, and TLS destruction."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc_rust import linked
from link_reference_tls import tls_header
from link_reference_tools import compare_linked, named_sections, refuse_flips, rela_entries, require, run, symbol_name


SOURCE = Path(__file__).with_suffix(".rs").resolve()


def execute(path):
    for env in [{}, {"LD_BIND_NOW": "1", "RUST_MIN_STACK": "3145728"}, {"LD_BIND_NOT": "1"}]:
        proc = subprocess.run([path.resolve()], env=env, capture_output=True, timeout=15)
        require((proc.returncode, proc.stdout, proc.stderr) == (42, b"", b""), (path, env, proc))


def inspect(ref, path, args, mutate):
    data = path.read_bytes()
    sec = sections(data)
    _, off, size, _, _ = tls_header(data)
    require(size >= 4 and struct.pack("<I", 23) in data[off:off+size], "missing TLS value")
    # The generated stack-size code uses a shared libstd static. Multiple
    # RIP-relative loads must share the address of the same object.
    syms, length = sec[".dynsym"]
    names = {i: symbol_name(data, sec, i, True) for i in range(length//24)}
    [index] = [i for i, name in names.items() if b"spawn_unchecked" in name and name.endswith(b"MIN")]
    require(struct.unpack_from("<BBHQQ", data, syms+24*index+4) == (0x11, 0, 0, 0, 0), "wrong data symbol")
    [(row, slot, kind, _, addend)] = [r for r in rela_entries(data, sec, ".rela.dyn") if r[3] == index]
    require(kind == 6 and addend == 0, "wrong data relocation")
    [h] = named_sections(data, ".text")
    base, text, n = struct.unpack_from("<QQQ", data, h+16)
    loads = [p for p in range(text+3, text+n-3)
             if data[p-3] in (0x48, 0x4c) and data[p-2] == 0x8b and data[p-1] & 0xc7 == 5
             and base+p-text+4+struct.unpack_from("<i", data, p)[0] == slot]
    require(len(loads) >= 2, "expected repeated stack-size loads")
    if mutate:
        refuse_flips(ref, path, args, [syms+24*index, row+12, loads[-1], sec[".tdata"][0]])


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
        for i, flags in enumerate([[], ["-z", "now", "-z", "relro", "-z", "pack-relative-relocs"]]):
            out = Path(f"worker-{i}")
            options = linked(runtime, *flags, "worker.o")
            link(ref, out, options)
            execute(out)
            inspect(ref, out, options, not i)
        for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
            run("gcc", option, "-pie", "-Wl,-rpath,"+str(libdir), "-o", "other",
                "worker.o", runtime, "-lgcc_s")
            execute(Path("other"))
            compare_linked(ref, "other")
    print("Rust thread creation, TLS destruction, panic joins and libstd data imports passed")


if __name__ == "__main__":
    main()
