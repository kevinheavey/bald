"""Versioned imports and hidden archive targets in the same .data and .rela.dyn."""
import argparse
import itertools
from pathlib import Path
import subprocess
import tempfile

from link_probe import HERE


def fixtures(linker, tmp):
    def obj(name, source):
        subprocess.run(["as", "--64", "-o", name+".o"], cwd=tmp, check=True, text=True, input=source)

    def link(name, *args):
        argv = [*args, "-shared", "--hash-style=both", "-soname", name, "-o", name]
        subprocess.run([linker, *argv], cwd=tmp, check=True)
        return argv

    for key, name in zip("fabl", ["foo", "foo", "bar", "lost"]):
        obj(key, f".data\n.globl {name}\n.type {name},@object\n{name}: .quad 88\n.size {name},8\n")
        (tmp / "version").write_text(f"V{key} {{ global: {name}; }};\n")
        link(key+".so", "--version-script=version", key+".o")
    obj("entry", """.data
.globl anchor
anchor: .quad m,bar+42,m+2
.section .data.dead,"aw"
.quad lost
""")
    obj("m", ".data\n.globl m\n.hidden m\nm: .quad foo,foo-3,n\n")
    obj("n", ".data\n.globl n\n.hidden n\nn: .quad foo+2,bar+6,m\n")
    for seq in ["mn", "nm"]:
        subprocess.run(["ar", "crs", seq+".a", *(k+".o" for k in seq)], cwd=tmp, check=True)
    return obj, link


def build(linker, tmp):
    _, link = fixtures(linker, tmp)
    lines = []
    for mode, seq, start, report, needed, order in itertools.product(
            ["ld.bfd", "ld.lld"], ["mn", "nm"], [0, 0x7000], [0, 1], [0, 1], ["fabl", "labf"]):
        flags = ["--flavor", mode, "--gc-sections", "--as-needed" if needed else "--no-as-needed"]
        if report:
            flags.append("--why-extract=why")
        if start:
            flags.append(f"--section-start=.data={start:#x}")
        name = f"main{len(lines)}.so"
        link(name, *flags, "entry.o", seq+".a", *(k+".so" for k in order))
        lines.append(f"{name} {mode} {seq} {start} {report} {needed} {order}")
    (tmp / "manifest").write_text("\n".join(lines)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    with tempfile.TemporaryDirectory() as work:
        build(parser.parse_args().linker.resolve(), Path(work))
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynPublishReplay.lean",
                        work], check=True)
