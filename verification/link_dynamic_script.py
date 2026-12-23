"""Check version-script exports, inheritance and runtime behavior against GNU ld, LLD and Bald."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_dynamic import execute, sections
from link_dynamic_needed import needed
from link_dynamic_objects import compile_c, link
from link_dynamic_versions import CALLER, LOOKUP, PROVIDER
from link_libc import INTERP
from link_reference_tools import assemble, compare_file, require, run, versioned


SCRIPT = """
/* Definitions can be used in a different order by the input. */
API_1 { global: base; api_*; op; offset; local: *; };
API_2 { global: api_?ate; op; offset; } API_1;
FINAL { global: wrapper; } API_2 API_1;
EMPTY {}; # No symbol selects this node.
"""

CHECK = """import ctypes as c, sys
lib = c.CDLL(sys.argv[1])
""" + LOOKUP + """
print(lib.wrapper(), int(bool(find(lib._handle, b'wrapper', b'API_2'))))
print(int(bool(find(lib._handle, b'api_rate', b'API_2'))))
print(int(bool(find(lib._handle, b'api_other', b'API_1'))))
"""

IMPLEMENTATION = """
long base = 10;
int api_rate(void) {return 3;}
int api_other(void) {return 6;}
int helper(void) {return 39;}
"""

EXPECTED = {"base@@API_1", "api_rate@@API_2", "api_other@@API_1", "wrapper@@FINAL",
            "op@API_1", "op@@API_2", "offset@API_1", "offset@@API_2"}


def exports(path):
    rows = run("readelf", "--dyn-syms", "-W", path).splitlines()
    return {r.split()[7] for r in rows if " GLOBAL " in r and r.split()[6] not in ("ABS", "UND")}


def definitions(image):
    loc = sections(image)
    strings, _ = loc[".dynstr"]
    p, size = loc[".gnu.version_d"]
    end = p + size
    result = []
    while p < end:
        _, flags, idx, count, _, first, step = struct.unpack_from("<HHHHIII", image, p)
        labels = []
        q = p + first
        for _ in range(count):
            offset, delta = struct.unpack_from("<II", image, q)
            labels.append(image[strings+offset:].split(b"\0", 1)[0].decode())
            q += delta
        result.append((idx, flags, labels, p))
        if not step:
            break
        p += step
    return result


def corrupt(ref, path, args):
    image = path.read_bytes()
    nodes = definitions(image)
    # Keep the hashes and strings valid, but let two versions exchange their symbols.
    edited = bytearray(image)
    first, second = nodes[1][3]+4, nodes[2][3]+4
    edited[first:first+2], edited[second:second+2] = edited[second:second+2], edited[first:first+2]
    Path("swapped").write_bytes(edited)
    compare_file(ref, "swapped", *args, failure="link-reference: ")


def check(ref, bald, flavor):
    gnu = flavor == "ld.bfd"
    Path("versions.map").write_text(SCRIPT if gnu else SCRIPT.replace(" API_2 API_1;", " API_2;"))
    tools = [("lean", [ref, "--flavor", flavor]), ("system", [flavor])]
    if bald:
        tools.append(("bald", [bald, "--flavor", flavor]))
    for name, cmd in tools:
        out = Path("libmap.so")
        out.unlink(missing_ok=True)
        args = ["-shared", "-soname", out.name, "--version-script=versions.map",
                "impl.o", "wrapper.o", "aliases.o"]
        run(*cmd, "-o", out, *args)
        if name == "lean":
            compare_file(ref, out, "--flavor", flavor, *args)
            if gnu:
                corrupt(ref, out, args)
        # LLD leaves out the parents, which no loader reads.
        nodes = [(1, 1, ["libmap.so"]), (2, 0, ["API_1"]),
                 (3, 0, ["API_2", "API_1"] if gnu else ["API_2"]),
                 (4, 0, ["FINAL", "API_1", "API_2"] if gnu else ["FINAL"]),
                 (5, 2 if gnu else 0, ["EMPTY"])]
        found = [node[:3] for node in definitions(out.read_bytes())]
        require(found == nodes, (flavor, name, found, nodes))
        require(exports(out) == EXPECTED, (flavor, name, exports(out), EXPECTED))
        for env in [[], ["LD_BIND_NOW=1"], ["LD_PRELOAD=./override.so"]]:
            obs = run("env", "-i", *env, sys.executable, "-c", CHECK, "./libmap.so")
            require(obs == "14 7\n20 1\n14 7\n42 0\n1\n1\n", (flavor, name, obs))
        app = "app-"+flavor+"-"+name
        link(ref, app, ["-pie", "--dynamic-linker", INTERP, "start.o", out])
        execute(app, 42)
        anon = Path(app+".so")
        args = ["-shared", "-soname", anon.name, "--version-script", "anonymous.map",
                "wrapper.o", "impl.o"]
        run(*cmd, "-o", anon, *args)
        require(exports(anon) == {"wrapper"} and ".gnu.version_d" not in sections(anon.read_bytes()),
                (flavor, name, exports(anon)))


def mixed(ref):
    # A map assigns a local definition the version requested from a
    # second regular input. LLD only does so after it has chosen the
    # definition of the reference, which is that of the library.
    Path("local.map").write_text("DATA_1 { global: base; };")
    compile_c("gcc", "use.o", """
        extern long wanted;
        __asm__(".symver wanted,base@DATA_1");
        long *chosen = &wanted;
    """)
    link(ref, "supply.so", ["-shared", "-soname", "supply.so", versioned("DATA_1"), "impl.o"])
    args = ["-shared", "-soname", "mix.so", "--version-script", "local.map", "use.o", "impl.o",
            "--as-needed", "supply.so"]
    for tool in [ref, "ld.lld"]:
        run(tool, "-o", "mix.so", *args)
        compare_file(ref, "mix.so", *args)
        require(needed("mix.so") == ["supply.so"], (tool, needed("mix.so")))
    args = ["-shared", "-soname", "consumer.so", "--version-script", "consumer.map", "use.o",
            "--as-needed", "supply.so"]
    Path("consumer.map").write_text("REF { global: chosen; }; MORE {} REF;")
    link(ref, "consumer.so", args)
    require(needed("consumer.so") == ["supply.so"], "lost a versioned dependency")
    tags = run("readelf", "-WV", "consumer.so")
    require("Name: DATA_1" in tags and "Version: 4" in tags, tags)


def rejected(ref):
    for text, obj, failure in [
        ("V {}; V {};", "impl.o", "duplicate version node"),
        ("V {} W; W {} V;", "impl.o", "unknown or duplicate version parent"),
        ("V {}; W {} V V;", "impl.o", "unknown or duplicate version parent"),
        ("{}; W {};", "impl.o", "mixed anonymous"),
        ("V { global: base other; };", "impl.o", "expected a semicolon"),
        ("V { global: \"api*; };", "impl.o", "unterminated quoted version pattern"),
        ("V {}; /* comment", "impl.o", "unterminated version script comment"),
        ("API_1 {};", "aliases.o", "version API_2 of op is not in a version script"),
    ]:
        Path("bad.map").write_text(text)
        run(ref, "-o", "bad", "-shared", "-soname", "bad.so", "--version-script", "bad.map",
            obj, failure=failure)
    require(not Path("bad").exists(), "published an invalid version map")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        assemble("aliases", PROVIDER)
        assemble("start", CALLER)
        compile_c("gcc", "impl.o", IMPLEMENTATION)
        compile_c("gcc", "wrapper.o", """
            extern int helper(void), api_rate(void);
            int wrapper(void) {return helper()+api_rate();}
        """)
        compile_c("gcc", "override.o", "int helper(void) {return 4;}")
        link(ref, "override.so", ["-shared", "-soname", "override.so", "override.o"])
        Path("anonymous.map").write_text("{global: wrapper; local: *;};")
        for flavor in ["ld.bfd", "ld.lld"]:
            check(ref, bald, flavor)
        mixed(ref)
        rejected(ref)
    print("Lean version scripts matched GNU and LLD exports, inheritance, lookup and local binding")


if __name__ == "__main__":
    main()
