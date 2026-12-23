"""Exercise nested imported calls and scalar reads under independent placements."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import tempfile

from link_dynamic_code import build
from link_dynamic_objects import compile_c
from link_dynamic_scope import execute, library
from link_libc import INTERP
from link_reference_tools import assemble, compare_file, run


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
    outputs = {}
    if data:
        outputs[d/DATA] = library(DATA, variant+"-data.o")
        build(tool, ref, d/DATA, flags+outputs[d/DATA])
        deps.append(d/DATA)
    # A caller passing an object pointer must import the data itself.
    # The other cases load the address in the leaf instead.
    direct = variant.startswith("forward")
    leaf_deps = [] if direct else deps
    outputs[d/LEAF] = library(LEAF, answer, *leaf_deps)
    build(tool, ref, d/LEAF, flags+outputs[d/LEAF])
    deps = [d/LEAF, *deps]
    wrapper_deps = deps if direct else [d/LEAF]
    runtime = ["--runtime", *leaf_deps] if leaf_deps and tool == ref else []
    outputs[d/WRAPPER] = library(WRAPPER, variant+".o", *wrapper_deps)
    build(tool, ref, d/WRAPPER, flags+outputs[d/WRAPPER]+runtime)
    inputs = PIE+["start.o", d/WRAPPER]
    opts = [*inputs, "--runtime", *deps] if tool == ref else ["-rpath-link", d, *inputs]
    build(tool, ref, d/"app", flags+opts)
    for path, args in {**outputs, d/"app": ["-rpath-link", d, *inputs]}.items():
        compare_file(ref, path, *flags, *args)
    execute(d/"app", expected)
    return [*inputs, "--runtime", *deps], [d/WRAPPER, *reversed(deps)]


def check(ref, args, alt, files, failure=None):
    pair = [*args, "--against", *files]
    run(ref, "--compare-exit", alt/"app", "42", *pair, failure=failure)


def forwarded(ref, tools, clang):
    # The pointer is in RDI and an independent integer argument in RSI.
    # GCC loads into RAX then adds RSI. Clang adds memory into RAX.
    assemble("forward", WRAP.replace("call answer@PLT", """
    mov cells@GOTPCREL(%rip),%rdi
    mov $2,%esi
    call answer@PLT"""))
    compile_c("gcc", "forward-data.o", "long cells[] = {40,40};")
    leaf = "long answer(long *p, long x){return p[1]+x;}"
    compile_c("gcc", "gcc.o", leaf)
    compile_c(clang, "clang.o", leaf)
    compile_c(clang, "wrong.o", leaf.replace("p[1]", "p[0]"))
    args, _ = chain(ref, ref, Path("ref-forward"), "forward", data=True, answer="gcc.o")
    for tag, tool in tools:
        for obj, error in [("clang", None), ("wrong", "event 3 (load offsets 8 and 0)")]:
            d = Path(f"{tag}-forward-{obj}")
            _, files = chain(tool, ref, d, "forward", data=True, now=True, answer=obj+".o")
            check(ref, args, d, files, error)


def long_runs(ref, tools):
    # Four instructions in the entry, four in the wrapper, and
    # 3+2*count in the leaf, including its final return.
    def loop(name, count, result=42):
        body = f"mov ${count},%ecx; 1: sub $1,%rcx; jne 1b; mov ${result},%eax"
        return assemble(name, ANSWER.replace("mov $42,%eax", body))

    n = 2500
    args, _ = chain(ref, ref, Path("ref-loop"), "plt", answer=loop("longer", n))
    for tag, tool in tools:
        alt = Path(tag+"-loop")
        _, files = chain(tool, ref, alt, "plt", now=True, answer=loop("shorter", 800))
        params = [*args, "--against", *files]
        cmd = [ref, "--compare-exit", alt/"app", "42"]
        run(*cmd, *params, failure="instruction budget exhausted")
        run(*cmd, "--max-steps", str(2*n+10), *params, failure="instruction budget exhausted")
        run(*cmd, "--max-steps", str(2*n+11), *params)
        run(*cmd, "--until-exit", *params)
    run(ref, "--compare-exit", "unused", "42", "--max-steps", "bad", failure="expected an instruction limit")
    wrong = Path("bad-loop")
    _, files = chain(ref, ref, wrong, "plt", answer=loop("changed-loop", 3200, 298))
    run(ref, "--compare-exit", wrong/"app", "42", "--until-exit", *args,
        "--against", *files, failure="event 3 (return values 42 and 298)")
    # The right run has an unsupported instruction while the left one
    # still needs more steps. Only a budget failure can trigger a retry.
    obj = assemble("unsupported", ANSWER.replace("mov $42,%eax", "ud2"))
    broken = wrong/"broken"
    build(ref, ref, broken, library(LEAF, obj))
    run(ref, "--compare-exit", wrong/"app", "42", "--until-exit", *args,
        "--against", wrong/WRAPPER, broken, failure="unsupported or incomplete execution")


def test(ref, tools, clang):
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
    forwarded(ref, tools, clang)
    long_runs(ref, tools)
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
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("bfd", "ld.bfd"), ("lld", "ld.lld"), ("lean", ref)]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        test(ref, tools, args.clang)
    print("Lean checked versioned PLT, GOT and tail calls, forwarded pointers, nested returns, long runs and imported scalar reads")


if __name__ == "__main__":
    main()
