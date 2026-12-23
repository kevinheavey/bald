"""Cross Rust and C++ frames in both directions on two independent threads."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc import INTERP
from link_libc_unwind_compare import directory
from link_reference_tools import (
    compare_linked, hosted, refuse_copies, refuse_linked, rela_entries, require, run, symbol_name,
)


RUST = Path(__file__).with_suffix(".rs").resolve()
CPP = RUST.with_suffix(".cc")
NAMES = [b"rust_eh_personality", b"__gxx_personality_v0"]


def execute(path):
    for env in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
        proc = subprocess.run([path.resolve()], env=env, capture_output=True, timeout=10)
        require((proc.returncode, proc.stdout, proc.stderr) == (42, b"", b""), (path, env, proc))


def inspect(ref, path, args, names, *, compare=False):
    data = path.read_bytes()
    sec = sections(data)
    # The first frame of each CIE with a personality, and the address of that CIE.
    cies = {}
    for pc, (_, fde, cie) in directory(data)[2].items():
        if data[cie+9:cie+14] == b"zPLR\0":
            address = pc-struct.unpack_from("<i", data, fde+8)[0]-8-fde+cie
            cies.setdefault(cie, []).append((fde, address))
    cies = [(cie, *min(cies[cie])) for cie in sorted(cies)]
    slots = [address+19+struct.unpack_from("<i", data, cie+19)[0] for cie, _, address in cies]
    pointers = {site: (p, symbol_name(data, sec, idx, True), addend)
                for p, site, kind, idx, addend in rela_entries(data, sec, ".rela.dyn") if kind == 1}
    require([pointers[site][1:] for site in slots] == [(name, 0) for name in names] and
            sum(name in NAMES for _, name, _ in pointers.values()) == 2, "missing, duplicate or crossed personalities")

    if compare:
        compare_linked(ref, path)

    copies = []

    def refuse(changed):
        copies.append(changed)
        if compare:
            Path("crossed").write_bytes(changed)
            refuse_linked(ref, "crossed")

    # Both CIEs have the same format. A backlink to the earlier CIE
    # or a pointer to the other valid slot must still be rejected.
    buf = bytearray(data)
    back = cies[1][1]+4
    struct.pack_into("<I", buf, back, back-cies[0][0])
    refuse(buf)
    for i, (cie, fde, address) in enumerate(cies):
        buf = bytearray(data)
        struct.pack_into("<i", buf, cie+19, slots[1-i]-address-19)
        refuse(buf)
        buf = bytearray(data)
        buf[fde+17] ^= 1
        refuse(buf)
    # Swap the symbol indices while preserving the absolute requests
    # at both original sites.
    p, q = [pointers[site][0]+12 for site in slots]
    buf = bytearray(data)
    buf[p:p+4], buf[q:q+4] = buf[q:q+4], buf[p:p+4]
    refuse(buf)
    refuse_copies(Path(ref).with_name("LinkReferenceCompare"), path, data, copies, args)


def replay(ref, bald, clang, rustc, libdir, runtime):
    run(rustc, "--edition=2024", "--crate-type=lib", "-Copt-level=2", "-Cprefer-dynamic",
        "-Cpanic=unwind", "-Crelocation-model=pie", "--emit=obj", RUST, "-o", "rust.o")
    for cc in ["g++", clang]:
        run(cc, "-std=c++17", "-O2", "-fPIE", "-c", "-x", "c++", "-", "-o", "cpp.o",
            source=CPP.read_text())
        for i, flags in enumerate([["-z", "lazy"], ["-z", "now", "-z", "pack-relative-relocs"]]):
            order = -1 if i else 1
            files = ["rust.o", "cpp.o"][::order]
            args = hosted(*flags, "-z", "relro", "-rpath", libdir, *files, runtime, "-lgcc_s", INTERP)
            out = Path(f"pie-{Path(cc).name}-{i}")
            link(ref, out, args)
            execute(out)
            inspect(ref, out, args, NAMES[::order], compare=cc == "g++" and not i)
            gc = Path(str(out) + "-gc")
            link(ref, gc, ["--gc-sections", *args])
            execute(gc)
            inspect(ref, gc, ["--gc-sections", *args], NAMES[::order], compare=cc == clang and i == 1)
            for option in ["-fuse-ld=bfd"] + (["-B./bin/"] if bald else []):
                run("g++", option, "-pie", "-pthread", "-Wl,-rpath,"+str(libdir), "-o", "other",
                    *files, runtime, "-lgcc_s")
                execute(Path("other"))
                compare_linked(ref, "other")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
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
        replay(ref, bald, args.clang, rustc, libdir, runtime)
    print("Rust Drop and C++ destructors passed across both personalities on two threads")


if __name__ == "__main__":
    main()
