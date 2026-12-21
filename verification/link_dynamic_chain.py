"""Exercise nested imported calls and scalar reads under independent placements."""

import argparse
from contextlib import chdir
from pathlib import Path
import tempfile

from link_dynamic_code import build
from link_dynamic_objects import compile_c
from link_dynamic_scope import execute, library
from link_libc import INTERP
from link_reference_tools import assemble, run


START = """
.globl _start
_start:
    call wrapper@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
"""

WRAP = """
.globl wrapper
.type wrapper,@function
wrapper:
    sub $8,%rsp
    call answer@PLT
    add $8,%rsp
    ret
.size wrapper,.-wrapper
"""

ANSWER = """
.globl answer
.type answer,@function
answer:
    mov $42,%eax
    ret
.size answer,.-answer
"""

PIE = ["-rpath", "$ORIGIN", "-pie", "--dynamic-linker", INTERP]
WRAPPER = "wrap.so"
LEAF = "answer.so"
DATA = "data.so"


def chain(tool, ref, d, variant, *, data=False, now=False, answer="answer.o", expected=42):
    d.mkdir()
    flags = ["-z", "now" if now else "lazy"]
    deps = []
    if data:
        build(tool, ref, d/DATA, flags+library(DATA, variant+"-data.o"))
        deps.append(d/DATA)
    build(tool, ref, d/LEAF, flags+library(LEAF, answer, *deps))
    deps.insert(0, d/LEAF)
    runtime = ["--runtime", d/DATA] if data and tool == ref else []
    build(tool, ref, d/WRAPPER, flags+library(WRAPPER, variant+".o", d/LEAF)+runtime)
    inputs = PIE+["start.o", d/WRAPPER]
    opts = [*inputs, "--runtime", *deps] if tool == ref else ["-rpath-link", d, *inputs]
    build(tool, ref, d/"app", flags+opts)
    execute(d/"app", expected)
    return [*inputs, "--runtime", *deps], [d/WRAPPER, *reversed(deps)]


def check(ref, args, alt, files, failure=None):
    pair = [*args, "--against", *files]
    run(ref, "--compare-scope", alt/"app", *pair)
    run(ref, "--compare-exit", alt/"app", "42", *pair, failure=failure)


def test(ref, tools):
    Path(LEAF+".map").write_text("V1 { global: answer; };")
    Path(WRAPPER+".map").write_text("V2 { global: wrapper; };")
    Path(DATA+".map").write_text("V3 { global: cells; };")
    assemble("start", START)
    assemble("answer", ANSWER)
    assemble("changed", ANSWER.replace("$42", "$43"))
    assemble("same-status", ANSWER.replace("$42", "$298"))
    assemble("plt", WRAP)
    assemble("got", WRAP.replace("answer@PLT", "*answer@GOTPCREL(%rip)"))
    compile_c("gcc", "tail.o", "extern int answer(void); int wrapper(void){return answer();}")
    for variant, ty in [("plt", None), ("got", "long"), ("tail", "int")]:
        data = ty is not None
        if data:
            compile_c("gcc", variant+"-data.o", ty+" cells[] = {42,42};")
            for name, index in [("read", 1), ("other", 0), ("outside", 2)]:
                compile_c("gcc", name+".o", f"extern {ty} cells[]; {ty} answer(void){{return cells[{index}];}}")
        source = "read.o" if data else "answer.o"
        args, _ = chain(ref, ref, Path("ref-"+variant), variant, data=data, answer=source)
        for tag, tool in tools:
            d = Path(tag+"-"+variant)
            _, files = chain(tool, ref, d, variant, data=data, now=True, answer=source)
            check(ref, args, d, files)
        cases = [("other", 42)] if data else [("changed", 43), ("same-status", 42)]
        for obj, expected in cases:
            d = Path(obj+"-"+variant)
            _, files = chain(tools[-1][1], ref, d, variant, data=data, expected=expected, answer=obj+".o")
            check(ref, args, d, files, "selected functions differ")
        if data:
            # No native execution of the out-of-bounds load.
            out = d/"outside.so"
            build(ref, ref, out, library(LEAF, "outside.o", d/DATA))
            check(ref, args, d, [d/WRAPPER, d/DATA, out],
                  "read outside mapped object")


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
    print("Lean checked versioned PLT, GOT and tail calls, nested returns and imported scalar reads")


if __name__ == "__main__":
    main()
