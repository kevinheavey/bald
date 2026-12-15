"""Compare x86-64 lazy and eager retpolines and GNU descriptor stubs with Lean."""
import argparse
from pathlib import Path
import subprocess
import tempfile

from link_probe import HERE


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    linker = parser.parse_args().linker.resolve()
    with tempfile.TemporaryDirectory() as work:
        for n in [1, 2, 17, 64, 130]:
            asm = ".text\n.globl entry\nentry:\n"
            asm += "".join(f"call f{i}@PLT\n" for i in range(n))
            asm += "leaq t@tlsdesc(%rip),%rax\ncall *t@tlscall(%rax)\nret\n"
            subprocess.run(["as", "--64", "-o", "stub.o"], cwd=work, check=True,
                           input=asm, text=True)
            for mode in ["lazy", "now", "gnu", "ibt"]:
                if mode in ("lazy", "now"):
                    opts = ["ld.lld", "-z", "retpolineplt", "-z", mode]
                else:
                    opts = ["ld.bfd", "-z", "lazy"]
                    if mode == "ibt":
                        opts.extend(["-z", "ibtplt"])
                subprocess.run([linker, "--flavor", *opts, "-shared", "-soname", "stubs.so", "-o", f"{mode}{n}.so",
                                "stub.o"], cwd=work, check=True)
        subprocess.run(["lean", "-DwarningAsError=true", "--run", HERE / "DynPltExtraReplay.lean",
                        work], check=True)


if __name__ == "__main__":
    main()
