"""Mix GD, IE and TLSDESC with regular calls, GOT pointers and frame records."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import sections
from link_dynamic_tls_use import PROBE, compare_library
from link_reference_tools import assemble, compare_file, refuse_flips, rela_entries, require, run, symbol_name


ORDINARY = """
int base = 13;
int *volatile ptr = &base;
int bias;
__attribute__((constructor)) static void init(void) { bias = *ptr; }
int adjust(int v) { return v + bias - 13; }
"""

GD = """
extern __thread int x, y;
extern int adjust(int);
int *addr_tls(void) { return &x; }
int read_tls(void) { return adjust(x+y); }
"""

IE = """
extern __thread int x, y;
extern int *addr_tls(void);
extern int *volatile ptr;
void update(int v) { y += (&x == addr_tls() && *ptr == 13) ? v : -1; }
"""

DESC = """
extern __thread int x, y;
extern int *addr_tls(void);
int *desc_x(void) { return &x; }
int check_y(void) { return &x == addr_tls() ? y : -1; }
"""

# A local PC32 patch covering the descriptor's call instruction. The
# relocation marker has zero width but ff 10 must remain executable.
OVERLAP = """
.text
.globl access_tls
.type access_tls,@function
access_tls:
    lea x@tlsdesc(%rip),%rax
1:  call *x@tlscall(%rax)
    .reloc 1b, R_X86_64_PC32, .text
    nop
    ret
"""


def compile_objects(cc):
    for obj, compiler, flags, source in [
        ("ordinary", cc, [], ORDINARY),
        ("gd", cc, [], GD),
        ("ie", cc, ["-ftls-model=initial-exec"], IE),
        ("desc", "gcc", ["-mtls-dialect=gnu2"], DESC),
    ]:
        run(compiler, "-O2", "-fPIC", "-ffunction-sections", "-fdata-sections",
            "-fasynchronous-unwind-tables", *flags, "-x", "c", "-c", "-o", obj+".o", "-", source=source)


def inspect(ref, output, args):
    data = output.read_bytes()
    sec = sections(data)
    got, size = sec[".got"]
    tls, ordinary, changes = {}, set(), []
    for p, site, kind, idx, _ in rela_entries(data, sec, ".rela.dyn"):
        name = symbol_name(data, sec, idx, True)
        if kind in (16, 17, 18, 36):
            require((name, kind) not in tls, "duplicate TLS slot")
            tls[name, kind] = site
        else:
            ordinary.add(kind)
        changes.append(p+8)
    if ".relr.dyn" in sec:
        table, length = sec[".relr.dyn"]
        require(length == 8 and struct.unpack_from("<Q", data, table)[0] == sec[".init_array"][0],
                "wrong packed callback relocation")
        changes.extend([table, sec[".init_array"][0]])
        ordinary.add(8)
    require(ordinary == {1, 6, 8}, "missing dynamic pointer, GOT or callback relocation")
    require(set(tls) == {(n, k) for n in (b"x", b"y") for k in (16, 17, 18, 36)},
            "missing TLS model")
    require(all(got <= site and site+(8 if kind == 18 else 16) <= got+size
                for (_, kind), site in tls.items() if kind != 17), "TLS slot outside the GOT")
    calls = [symbol_name(data, sec, idx, True)
             for _, _, _, idx, _ in rela_entries(data, sec, ".rela.plt")]
    require(calls.count(b"__tls_get_addr") == 1 and b"adjust" in calls and b"addr_tls" in calls,
            "missing or duplicate PLT entry")
    require(".eh_frame_hdr" in sec and ".init_array" in sec, "missing frames or constructor")
    start, length = sec[".text"]
    for code in [b"\x66\x48\x8d\x3d", b"\xff\x10"]:
        changes.append(data.index(code, start, start+length))
    # Redirect a complete GD request to the correct name's descriptor.
    p = changes[-2]+4
    off, = struct.unpack_from("<i", data, p)
    [key] = [n for (n, k), site in tls.items() if k == 16 and site == p+4+off]
    bad = bytearray(data)
    struct.pack_into("<i", bad, p, tls[key, 36] - p - 4)
    Path("damaged").write_bytes(bad)
    compare_file(ref, "damaged", *args, failure="link-reference: ")
    refuse_flips(ref, output, args, changes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    ref = args.ref.resolve()
    tools = [ref, "ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as root, chdir(root):
        lib = "libvars.so"
        run("gcc", "-fPIC", "-c", "-x", "c", "-", "-o", "vars.o",
            source="__thread int x = 42; __thread int y;")
        run(ref, "-o", lib, "-shared", "-soname", lib, "vars.o")
        files = ["ordinary.o", "gd.o", "ie.o", "desc.o"]
        for cc in ("gcc", args.clang):
            compile_objects(cc)
            for i, objects in enumerate([files, files[::-1]]):
                options = ["-z", "relro"]
                if i:
                    options += ["-z", "pack-relative-relocs"]
                options += ["-shared", "-soname", "consumer.so", *objects, lib]
                for tool in tools:
                    out = Path(f"{Path(cc).name}-{i}-{Path(tool).name}.so")
                    full = compare_library(ref, tool, out, options)
                    if tool == ref:
                        inspect(ref, out, full)
                        require((".relr.dyn" in sections(out.read_bytes())) == bool(i), "wrong RELR policy")
                        compare_file(ref, out, *(a for a in full if a != "ordinary.o"), failure="link-reference: ")
                    for env in [[], ["LD_BIND_NOW=1"]]:
                        run("env", f"LD_LIBRARY_PATH={Path.cwd()}", *env, sys.executable, "-c", PROBE,
                            str(out.resolve()), "42", "1")
        obj = assemble("overlap", OVERLAP)
        args = ["-shared", "-soname", "bad.so", obj, lib]
        # Two relocations change one instruction. No file can mean that, whoever writes it.
        run(ref, "-o", "refused", *args, failure="the output does not mean what the command says")
        run("ld.bfd", "-o", "invalid", *args)
        compare_file(ref, "invalid", *args, failure="link-reference: ")
    print("Packed TLS consumers passed across objects, access models, constructors and threads")


if __name__ == "__main__":
    main()
