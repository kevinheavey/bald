"""Exercise archive, GC, forced roots, COMMON and direct DSO demand together."""
import argparse
import itertools
from pathlib import Path
import subprocess
import tempfile

from link_probe import HERE


def run(linker, tmp):
    def obj(name, source):
        subprocess.run(["as", "--64", "-o", name+".o"], cwd=tmp, check=True, text=True, input=source)

    def link(name, *args):
        subprocess.run([linker, *args, "-shared", "--hash-style=both", "-soname", name, "-o", name],
                       cwd=tmp, check=True)

    for k in "whfdcuty":
        obj(k, f""".data
.balign 8
.globl {k}
.type {k},@object
{k}: .quad 47
.size {k},8
""")
        link(k+".so", k+".o")
    obj("entry", """.data
.globl anchor
anchor: .quad m
.weak w
.quad w,h,c,t
.comm c,8,8
.section .data.dead,"aw"
.quad d
""")
    obj("m", """.data
.hidden m
.globl m
m: .quad f
.weak h
h: .quad 0
""")
    obj("x", """.data
.hidden x
.globl x
x: .quad y
""")
    subprocess.run(["ar", "crs", "lib.a", "x.o", "m.o"], cwd=tmp, check=True)
    (tmp / "defs.ld").write_text("t = 0xabcd;\n")
    lines = []
    for mode, gc, force, script, needed, rev in itertools.product(
            ["ld.bfd", "ld.lld"], [0, 1], ["-", "u", "x"], [0, 1], [0, 1], [0, 1]):
        flags = ["--flavor", mode, "--as-needed" if needed else "--no-as-needed"]
        if gc:
            flags.append("--gc-sections")
        if force != "-":
            flags.extend(["-u", force])
        if script:
            flags.extend(["-T", "defs.ld"])
        name = f"main{len(lines)}.so"
        order = "whfdcuty"[::-1 if rev else 1]
        link(name, *flags, "entry.o", "lib.a", *(k+".so" for k in order))
        lines.append(f"{name} {mode} {gc} {force} {script} {needed} {order}")
    (tmp / "manifest").write_text("\n".join(lines)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    with tempfile.TemporaryDirectory() as work:
        run(parser.parse_args().linker.resolve(), Path(work))
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynDemandReplay.lean",
                        work], check=True)
