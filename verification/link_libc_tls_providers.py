"""Follow imported TLS through independently linked PIEs and their own providers."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic_objects import link
from link_dynamic_tls_compare import evidence
from link_libc import ARGS, exercise
from link_libc_tls_imports import build
from link_reference_frame_audit import without_sections
from link_reference_tls import tls_header
from link_reference_tools import at, execute, require, run


LIBS = ["x.so", "y.so"]
OBJS = ["local.o", "main.o", "general.o", "desc.o"]
OPTS = ["-rpath", "$ORIGIN", *ARGS]


def provider(ref, name, decl):
    run("gcc", "-fPIC", "-c", "-x", "c", "-", "-o", name+".o", source="__thread int "+decl+";")
    link(ref, name+".so", ["-shared", "-soname", name+".so", name+".o"])


def damage(ref, out, options, peers):
    image = out.read_bytes()
    syms, rows = evidence(image)
    require((b"x", 18) in rows and (b"y", 18) in rows, "missing relaxed TLS requests")

    def bad(pos, value):
        data = bytearray(image)
        struct.pack_into("<I", data, pos, value % 2**32)
        Path("changed").write_bytes(data)
        run(ref, "--compare-tls", "changed", *options, "--against", *peers,
            failure="uncaught exception")

    # Redirect a correctly typed TPOFF64 to a second valid provider.
    bad(rows[b"x", 18][0]+12, syms[b"y"][0])
    # Keep the same size, same direct-call opcode and a valid callee.
    names = {name: int(v, 16) for v, _, name in
             (line.split() for line in run("nm", "--defined-only", out).splitlines())}
    main = names["main"]
    start = at(image, main)
    calls = [i for i in range(256) if image[start+i:start+i+2] == b"\x67\xe8" and
             main+i+6+struct.unpack_from("<i", image, start+i+2)[0] == names["gd_x"]]
    require(calls, "expected a relaxed gd_x call")
    bad(start+calls[0]+2, names["desc_y"]-(main+calls[0]+6))

    # Changing the ELF layout is fine. Changing the selected data or
    # definition width with the same SONAME and symbol is observable.
    dso = peers[0].read_bytes()
    _, init, _, _, _ = tls_header(dso, reference=False)
    for pos in [init, evidence(dso)[0][b"x"][1]+16]:
        data = bytearray(dso)
        data[pos] ^= 1
        Path("changed.so").write_bytes(data)
        run(ref, "--compare-tls", out, *options, "--against", "changed.so", peers[1],
            failure="different TLS provider")
    run(ref, "--compare-tls", out, *options, "--against", *peers[::-1],
        failure="different runtime dependency order")


def compare(ref, cc, indirect, driver, peers):
    build(cc, indirect)
    extra = ["-z", "pack-relative-relocs", "-z", "now"] if indirect else []
    options = [*OPTS, *extra, *OBJS, *LIBS]
    out = peers[0].parent / "other"
    run("gcc", driver, "-pie", *extra, "-Wl,-rpath,$ORIGIN", "-o", out, *OBJS, *peers, "-pthread")
    exercise(out, b"")
    run(ref, "--compare-tls", out, *options, "--against", *peers)
    if cc == "gcc" and not indirect:
        run(ref, "--compare-unwind", out, *options, "--against", *peers)
        damage(ref, out, options, peers)
        originals = [p.read_bytes() for p in peers]
        for peer, data in zip(peers, originals):
            peer.write_bytes(without_sections(data))
        run(ref, "--compare-tls", out, *options, "--against", *peers)
        exercise(out, b"")
        for peer, data in zip(peers, originals):
            peer.write_bytes(data)


def shadow(ref, tool, driver, folder):
    # A second library supplies an identical x at offset zero. The
    # object address must still be associated with the first owner.
    run("gcc", "-O2", "-fPIC", "-x", "c", "-c", "-o", "one.o", "-",
        source="extern __thread int x; int main(void){return x+5;}")
    run("gcc", "-fPIC", "-x", "c", "-c", "-o", "z.o", "-", source="__thread int z=37;")
    peers = [folder / "x.so", folder / "alias.so"]
    for p in peers:
        run(tool, "-shared", "-soname", p.name, "-o", p, "x.o")
    out = folder / "only"
    run("gcc", driver, "-pie", "-Wl,-rpath,$ORIGIN,--no-as-needed", "-o", out, "one.o", *peers)
    options = [*OPTS, "one.o", "x.so", "alias.so"]
    run(ref, "--compare-tls", out, *options, "--against", *peers)
    execute(out, 42)
    run(tool, "-shared", "-soname", "x.so", "-o", peers[0], "z.o")
    execute(out, 42)
    run(ref, "--compare-tls", out, *options, "--against", *peers, failure="different TLS provider")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        tools = [("ld.bfd", "-fuse-ld=bfd", Path("gnu"))]
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
            tools.append((bald, "-B./bin/", Path("bald")))
        provider(ref, "x", "x=37")
        provider(ref, "y", "y __attribute__((aligned(128)))")
        link(ref, "alias.so", ["-shared", "-soname", "alias.so", "x.o"])
        for tool, driver, folder in tools:
            folder.mkdir()
            peers = [folder / lib for lib in LIBS]
            for peer in peers:
                run(tool, "-shared", "-soname", peer.name, "-o", peer, peer.stem+".o")
            for cc in ["gcc", args.clang]:
                for indirect in [False, True]:
                    compare(ref, cc, indirect, driver, peers)
            shadow(ref, tool, driver, folder)
    print("Independent PIEs passed imported TLS, relaxation, provider identity and initialization checks")


if __name__ == "__main__":
    main()
