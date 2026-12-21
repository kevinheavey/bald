"""Compare independently linked callers and providers down to the destination bytes."""

import argparse
from contextlib import chdir
from pathlib import Path
import subprocess
import sys
import tempfile

from link_dynamic_objects import link
from link_dynamic_versions import PROVIDER
from link_libc import INTERP
from link_reference_tools import assemble, require, run


LEAF = """
.text
.globl finish
.type finish,@function
finish: mov %edi, %eax
        ret
.size finish,.-finish
"""

CALLS = """
    mov $17, %edi
    call previous@PLT
    mov %eax, %edi
    call *current@GOTPCREL(%rip)
    mov %eax, %edi
    call op@PLT
    mov %eax, %edi
    call finish@PLT
"""

NAMES = """
.symver previous,op@API_1
.symver current,op@API_2
"""

START = ".text\n.globl _start\n_start:\n"+CALLS+"""
    mov %eax, %edi
    mov $60, %eax
    syscall
"""+NAMES
SHARED = """
.text
.globl run_calls
.type run_calls,@function
run_calls:
    sub $8, %rsp
"""+CALLS+"""
    add $8, %rsp
    ret
.size run_calls, .-run_calls
"""+NAMES

API = "libapi.so"
LAST = "last.so"


def build(tool, ref, out, args):
    if tool == ref:
        link(ref, out, args)
    else:
        run(tool, "-o", out, *args)


def address(path, name):
    rows = run("readelf", "-W", "--dyn-syms", path).splitlines()
    row, = [r for r in rows if r.endswith(" "+name)]
    return int(row.split()[1], 16)


def libraries(tool, ref, base, padding):
    base.mkdir()
    obj = assemble("api", ".text\n.fill "+str(padding)+",1,0x90\n"+PROVIDER)
    end = assemble("finish", ".text\n.fill "+str(padding+7)+",1,0x90\n"+LEAF)
    build(tool, ref, base/API, ["-shared", "-soname", API, "--version-script=api.map", obj])
    build(tool, ref, base/LAST, ["-shared", "-soname", LAST, end])


def execute(out, shared):
    for mode in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
        cmd = [out.resolve()]
        if shared:
            cmd = [sys.executable, "-c", "import ctypes as c,sys; sys.exit(c.CDLL(sys.argv[1]).run_calls())", *cmd]
        p = subprocess.run(cmd, env=mode, text=True, capture_output=True, cwd="/", timeout=10)
        require((p.returncode, p.stdout, p.stderr) == (42, "", ""), (out, mode, p))


def negative(ref, out, args, other):
    def api(name, source, more=()):
        obj = assemble("changed", source)
        link(ref, name, ["-shared", "-soname", API, "--version-script", "api.map", obj, *more])
        return name

    def compare(path, reason="selected functions differ", last=other/LAST):
        run(ref, "--compare-code", out, *args, "--against", path, last, failure=reason)

    # The unmodified alternate caller still has the same relocated sites,
    # versions and executable instructions for every negative control.
    compare(api("body.so", PROVIDER.replace("lea 4", "lea 5")))
    compare(api("short.so", PROVIDER.replace(".size current,.-current", ".size current,0")),
            "expected a sized function")
    compare(api("alias.so", PROVIDER.replace("op@@", "op@")))
    compare(api("weak.so", PROVIDER.replace(".globl previous, current", ".globl previous\n.weak current")))
    compare(api("edge.so", PROVIDER, [other/LAST]), "dynamic dependency graphs differ")
    # The body of op@@API_2 is byte-identical, but gets selected from
    # a different library. The original provider still declares API_2.
    link(ref, "second.so", ["-shared", "-soname", LAST, "--version-script=api.map",
                            assemble("also", PROVIDER+LEAF)])
    compare(api("moved.so", PROVIDER.replace("op@@", "different@@")), last="second.so")
    run(ref, "--compare-code", out, *args, "--against", other/API, failure="dependency")


def test(ref, tools):
    Path("api.map").write_text("API_1 {}; API_2 {} API_1;\n")
    assemble("pie", START)
    assemble("shared", SHARED)
    first = Path("first")
    libraries(ref, ref, first, 0)
    for i, (name, tool) in enumerate(tools):
        other = Path(name)
        libraries(tool, ref, other, 53+i)
        for lib, symbol in [(API, "op@API_1"), (API, "op@@API_2"), (LAST, "finish")]:
            require(address(first/lib, symbol) != address(other/lib, symbol), (name, symbol))
        for kind, options in [("pie", ["-pie", "--dynamic-linker", INTERP]),
                              ("shared", ["-shared", "-soname", "calls.so"])]:
            flags = ["-rpath", "$ORIGIN", *options, kind+".o"]
            args = flags+[first/API, first/LAST]
            if i == 0:
                link(ref, first/kind, args)
                execute(first/kind, kind == "shared")
            for mode in ["now", "lazy"]:
                out = other/(kind+"-"+mode)
                build(tool, ref, out, ["-z", mode, *flags, other/API, other/LAST])
                # Both SONAMEs move to other model biases as well as other file positions.
                run(ref, "--compare-code", out, *args, "--against", other/LAST, other/API)
                run(ref, "--compare-scope", out, *args, "--against", other/LAST, other/API)
                execute(out, kind == "shared")
                if i == 0 and kind == "pie" and mode == "lazy":
                    negative(ref, out, args, other)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("bfd", "ld.bfd"), ("lld", "ld.lld"), ("lean", ref)]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        test(ref, tools)
    print("Lean independent caller and provider layouts matched selected versions and executable bytes")


if __name__ == "__main__":
    main()
