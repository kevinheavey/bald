"""Build an object, indexed archive and DSO for the combined Lean checker."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from link_probe import HERE


def build(linker, root):
    def obj(name, source):
        subprocess.run(["as", "--64", "-o", name], cwd=root, input=source, text=True, check=True)

    # Members form a cycle. s0 is unreachable unless forced. Its dead
    # section and every other .data.dead contribution must be swept.
    obj("entry.o", """.section .data.entry,"aw"
.globl anchor
anchor: .quad s1
.quad s1+3
.quad 0xabcdef
""")
    for i in range(10):
        obj(f"x{i}.o", f""".section .data.live{i},"aw"
.balign {8 << (i % 3)}
.quad {400+i}
.globl s{i}
.hidden s{i}
s{i}: .quad s{1+i%9}
.quad {17*i}
.section .data.dead{i},"aw"
.hidden dead{i}
.globl dead{i}
dead{i}: .quad s3
""")
    manifest = []
    for idx, order in enumerate(["0123456789", "0987654321", "7418529630"]):
        archive = f"lib{idx}.a"
        subprocess.run(["ar", "crs", archive, *(f"x{i}.o" for i in order)], cwd=root, check=True)
        for mode in ["ld.bfd", "ld.lld"]:
            for start in [0, 0x7000]:
                for report in [0, 1]:
                    for force, whole in [(0, 0), (1, 0), (0, 1)]:
                        name = f"link{len(manifest)}.so"
                        flags = ["--flavor", mode, "-shared", "--gc-sections", "--hash-style=both",
                                 "-soname", "combined.so", "-o", name]
                        if start:
                            flags.append(f"--section-start=.data={start:#x}")
                        if report:
                            flags.append("--why-extract=why")
                        if force:
                            flags.extend(["-u", "s0"])
                        if whole:
                            flags.append("--whole-archive")
                        subprocess.run([linker, *flags, "entry.o", archive], cwd=root, check=True)
                        manifest.append(f"{name} {archive} {mode} {start} {report} {force} {whole}")
    (root / "manifest").write_text("\n".join(manifest)+"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    with tempfile.TemporaryDirectory() as work:
        build(parser.parse_args().linker.resolve(), Path(work))
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynLinkReplay.lean",
                        work], check=True)


if __name__ == "__main__":
    main()
