"""Cross Rust and C++ frames in both directions on two independent threads."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import damaged, frame_groups, sections
from link_dynamic_objects import link
from link_libc import ARGS
from link_reference_tools import rela_entries, require, run, symbol_name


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
    frame, _ = sec[".eh_frame"]
    cies = frame_groups(data, True, 2)
    slots = [frame+i+19+struct.unpack_from("<i", data, frame+i+19)[0] for i in cies]
    pointers = [(p, site, symbol_name(data, sec, idx, True), addend)
                for p, site, kind, idx, addend in rela_entries(data, sec, ".rela.dyn") if kind == 1]
    require([(site, name, addend) for _, site, name, addend in pointers if name in NAMES] ==
            [(site, name, 0) for site, name in zip(slots, names, strict=True)] and
            slots[0] != slots[1], "missing, duplicate or crossed personalities")

    if compare:
        run(ref, "--compare-unwind", path, *args)

    def refuse(changed):
        Path("crossed").write_bytes(changed)
        run(ref, "--check", "crossed", *args, failure="uncaught exception")
        if compare:
            run(ref, "--compare-unwind", "crossed", *args, failure="uncaught exception")

    # Both CIEs have the same format. A backlink to the earlier CIE
    # or a pointer to the other valid slot must still be rejected.
    buf = bytearray(data)
    back = frame+cies[1]+32+4
    struct.pack_into("<I", buf, back, back-frame-cies[0])
    refuse(buf)
    for i, cie in enumerate(cies):
        field = frame+cie+19
        buf = bytearray(data)
        struct.pack_into("<i", buf, field, slots[1-i]-field)
        refuse(buf)
        damaged(ref, path, args, ".eh_frame", cie+32+17, "uncaught exception")
    # Swap the symbol indices while preserving the absolute requests
    # at both original sites.
    p, q = [p+12 for p, _, name, _ in pointers if name in NAMES]
    buf = bytearray(data)
    buf[p:p+4], buf[q:q+4] = buf[q:q+4], buf[p:p+4]
    refuse(buf)


def replay(ref, bald, clang, rustc, libdir, runtime):
    run(rustc, "--edition=2024", "--crate-type=lib", "-Copt-level=2", "-Cprefer-dynamic",
        "-Cpanic=unwind", "-Crelocation-model=pie", "--emit=obj", RUST, "-o", "rust.o")
    base = ["-rpath", libdir, *ARGS, "--rust-std", runtime]
    for cc in ["g++", clang]:
        run(cc, "-std=c++17", "-O2", "-fPIE", "-c", "-x", "c++", "-", "-o", "cpp.o",
            source=CPP.read_text())
        for i, flags in enumerate([["-z", "lazy"], ["-z", "now", "-z", "pack-relative-relocs"]]):
            order = -1 if i else 1
            files = ["rust.o", "cpp.o"][::order]
            args = [*flags, "-z", "relro", *base, *files]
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
                run(ref, "--compare-unwind", "other", *args)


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
