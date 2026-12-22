"""Check every runtime symbol binding in two independently linked dependency diamonds."""

import argparse
from contextlib import chdir
from pathlib import Path
import subprocess
import tempfile

from link_dynamic_code import build
from link_dynamic_objects import compile_c, link
from link_dynamic_versions import PROVIDER
from link_libc import INTERP
from link_reference_tools import assemble, require, run


LEFT = """
extern int previous(int);
__asm__(".symver previous,op@API_1");
int left(int n) {return previous(n);}
"""

RIGHT = """
extern long cells[];
extern int op(int);
extern int optional(void) __attribute__((weak));
long *extra = &cells[1];
int right(int n) {return op(n) + *extra + (optional ? optional() : 0);}
"""

START = """
.text
.globl _start
_start:
    mov $17, %edi
    call left@PLT
    mov %eax, %edi
    call *right@GOTPCREL(%rip)
    mov %eax, %edi
    mov $60, %eax
    syscall
"""

COMMON = "common.so"
LHS = "left.so"
RHS = "right.so"
OPTS = ["-rpath", "$ORIGIN", "-pie", "--dynamic-linker", INTERP, "start.o"]


def library(name, *inputs):
    return ["-rpath", "$ORIGIN", "-shared", "-soname", name,
            "--version-script="+name+".map", *inputs]


def execute(app, expected=42, env=None):
    for mode in [{}, {"LD_BIND_NOW": "1"}, {"LD_BIND_NOT": "1"}]:
        result = subprocess.run([app.resolve()], env={**(env or {}), **mode}, cwd="/", timeout=10,
                                capture_output=True)
        require((result.returncode, result.stdout, result.stderr) == (expected, b"", b""), (app, mode, result))


def compile_right(obj, source):
    run("gcc", "-x", "c", "-O2", "-fPIC", "-fno-plt", "-c", "-o", obj, "-", source=source)


def diamond(tool, ref, base, when):
    base.mkdir()
    common, left, right = [base/name for name in [COMMON, LHS, RHS]]
    prefix = ["-z", when]
    build(tool, ref, common, prefix+library(COMMON, "provider.o", "data.o"))
    build(tool, ref, left, prefix+library(LHS, "left.o", common))
    build(tool, ref, right, prefix+library(RHS, "right.o", common))
    app = base/"app"
    options = OPTS+[left, right]
    if tool == ref:
        args = options+["--runtime", common]
    else:
        args = ["-rpath-link", base, *options]
    build(tool, ref, app, prefix+args)
    execute(app)


def test(ref, tools):
    Path(COMMON+".map").write_text("API_1 {}; API_2 { global: cells; } API_1;")
    Path(LHS+".map").write_text("LEFT { global: left; }; API_2 {};")
    Path(RHS+".map").write_text("RIGHT { global: right; extra; };")
    assemble("provider", PROVIDER)
    assemble("start", START)
    compile_c("gcc", "data.o", "long cells[2]={4,4};")
    compile_c("gcc", "left.o", LEFT)
    compile_right("right.o", RIGHT)
    base = Path("reference")
    diamond(ref, ref, base, "lazy")
    args = [*OPTS, base/LHS, base/RHS, "--runtime", base/COMMON, "--against"]
    for name, tool in tools:
        for mode in ["lazy", "now"]:
            other = Path(name+mode)
            diamond(tool, ref, other, mode)
            run(ref, "--compare-scope", other/"app", *args, other/COMMON, other/RHS, other/LHS)
    # Keep the same application, SONAMEs, direct references and dependency
    # order. Only a transitive lookup or its pointer addend changes.
    for i, (label, code) in enumerate([
        (LHS, LEFT.replace("op@API_1", "op@API_2")),
        (LHS, LEFT+'int optional(void){return 0;}'),
        (LHS, LEFT+'int also(int n){return n+4;} __asm__(".symver also,op@@API_2,remove");'),
        (RHS, RIGHT.replace("&cells[1]", "&cells[0]")),
        (RHS, RIGHT+"extern long offset; long *unused = &offset;"),
    ]):
        directory = Path(str(i))
        directory.mkdir()
        obj, path = str(i)+".o", directory/label
        if label == LHS:
            compile_c("gcc", obj, code)
        else:
            compile_right(obj, code)
        link(ref, path, library(label, obj, base/COMMON))
        execute(base/"app", 29 if i == 0 else 42,
                {"LD_LIBRARY_PATH": f"{directory.resolve()}:{base.resolve()}"})
        snapshots = [path if n == label else base/n for n in [LHS, RHS, COMMON]]
        run(ref, "--compare-scope", base/"app", *args, *snapshots,
            failure="dynamic scope bindings differ")
    run(ref, "--compare-scope", base/"app", *args, base/LHS, base/RHS, failure="dependency")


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
    print("Lean transitive bindings matched independently linked diamonds in eager and lazy modes")


if __name__ == "__main__":
    main()
