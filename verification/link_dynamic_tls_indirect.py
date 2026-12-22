"""Check TLSGD with GOTPCREL or GOTPCRELX resolver calls, alone and next to PLT32."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import damaged, sections
from link_dynamic_tls_use import PROBE, SOURCE, compare_library
from link_reference_tools import rela_entries, require, run, symbol_name


CALL = b"\x66\x48\xff\x15"
DIRECT = b"\x66\x66\x48\xe8"
LEA = b"\x66\x48\x8d\x3d"
HELPER = b"__tls_get_addr"


def build(cc, name, flags, src):
    run(cc, "-O2", "-fPIC", *flags, "-x", "c", "-c", "-o", name, "-", source=src)


def malformed(ref, args, obj, expected):
    data = Path(obj).read_bytes()
    sec = sections(data)
    rows = list(rela_entries(data, sec, ".rela.text"))
    _, off, kind, target, _ = rows[0]
    p, call, k, idx, _ = rows[1]
    require(kind == 19 and call == off+8 and k == expected and
            symbol_name(data, sec, idx, False) == HELPER, ("unexpected GD input", rows))
    site = sec[".text"][0]+call
    for at, fmt, value in [(p+8, "I", 4), (p+8, "I", 42), (p+12, "I", target),
                           (p, "Q", call-1), (p+16, "q", -5),
                           (site-4, "4s", DIRECT), (site-1, "B", 0x25), (site, "B", 1)]:
        bad = bytearray(data)
        struct.pack_into("<"+fmt, bad, at, value)
        Path("bad.o").write_bytes(bad)
        run(ref, "-o", "invalid", *args, "bad.o", "tls.so", failure="uncaught exception")
        require(not Path("invalid").exists(), "published invalid GD pair")


def inspect(ref, out, args, mixed):
    data = out.read_bytes()
    sec = sections(data)
    got, size = sec[".got"]
    require(size == 40 and data[got:got+size] == bytes(size), "resolver plus two GD tuples")
    slots = {}
    for p, site, kind, idx, addend in rela_entries(data, sec, ".rela.dyn"):
        name = symbol_name(data, sec, idx, True)
        require(addend == 0 and (name, kind) not in slots, "invalid or duplicate GD entry")
        slots[name, kind] = site
        if name == HELPER:
            require(kind == 6 and site == got, "resolver GLOB_DAT")
            damaged(ref, out, args, ".gnu.version", idx*2, "uncaught exception")
            damaged(ref, out, args, ".rela.dyn", p-sec[".rela.dyn"][0]+12, "uncaught exception")
    require(set(slots) == {(HELPER, 6), *((n, k) for n in (b"x", b"y") for k in (16, 17))},
            ("unexpected dynamic rows", slots))
    require({slots[n, 16] for n in (b"x", b"y")} == {got+8, got+24} and
            all(slots[n, 17] == slots[n, 16]+8 for n in (b"x", b"y")), "misplaced TLS tuples")
    require((".rela.plt" in sec) == mixed, "incorrect resolver PLT policy")
    require(run("readelf", "-Wr", out).count("__tls_get_addr@GLIBC_2.3 ") == 1+mixed,
            "incorrect resolver version")
    text, length = sec[".text"]
    fields = [p for p in range(text+4, text+length-11) if data[p-4:p] == LEA]
    require(len(fields) == 4, ("unexpected GD count", fields))
    direct = 0
    for p in fields:
        target = p+4+struct.unpack_from("<i", data, p)[0]
        require(target in (got+8, got+24), "wrong GD target")
        code = data[p+4:p+8]
        dest = p+12+struct.unpack_from("<i", data, p+8)[0]
        if mixed and code == DIRECT:
            direct += 1
            require(dest == sec[".plt"][0]+16, "wrong PLT target")
        else:
            require(code == CALL and dest == got, "wrong indirect call")
            damaged(ref, out, args, ".text", p+8-text, "uncaught exception")
    require(direct == int(mixed), "missing direct call")
    damaged(ref, out, args, ".text", fields[0]+6-text, "uncaught exception")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    tools = [ref, "ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as root, chdir(root):
        build("gcc", "vars.o", [], "__thread int x=42; __thread int y;")
        run(ref, "-o", "tls.so", "-shared", "-soname", "tls.so", "vars.o")
        address = "int *addr_tls(void) { return &x; }"
        build("gcc", "direct.o", ["-fplt"], "extern __thread int x;\n"+address)
        for i, (cc, flags) in enumerate([("gcc", []), (args.clang, []),
                                         ("gcc", ["-Wa,-mrelax-relocations=no"])]):
            build(cc, "indirect.o", ["-fno-plt", *flags], SOURCE)
            build(cc, "part.o", ["-fno-plt", *flags], SOURCE.replace(address, ""))
            options = ["-shared", "-soname", "uses.so"]
            malformed(ref, options, "indirect.o", 9 if flags else 41)
            for mixed in [False, True]:
                objs = ["direct.o", "part.o"] if mixed else ["indirect.o"]
                link_args = ["-z", "relro", "-z", "now" if mixed else "lazy", *options, *objs, "tls.so"]
                for tool in tools:
                    out = Path(f"uses-{i}-{int(mixed)}-{Path(tool).name}.so")
                    compare_library(ref, tool, out, link_args)
                    if tool == ref:
                        run(ref, "--check", out, *link_args)
                        inspect(ref, out, link_args, mixed)
                    run("env", f"LD_LIBRARY_PATH={Path.cwd()}", sys.executable, "-c", PROBE,
                        str(out.resolve()), "42", "0")
    print("Direct and indirect TLSGD resolver calls, mixed slots, mutations and three threads passed")


if __name__ == "__main__":
    main()
