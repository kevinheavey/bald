"""Compare Bald output with the Aeneas-checked GNU hash contract."""
import argparse
import itertools
from pathlib import Path
import subprocess
import tempfile


def build(root, linker, count):
    if count == 32:
        names = ["collide_" + "".join(p) for p in itertools.product(("ax", "bW"), repeat=5)]
    else:
        names = ["dyn_" + str(i) + "_" + "a" * (i % 43) for i in range(count)]
    asm = ".text\ncall index_undef1@PLT\ncall index_undef2@PLT\n.data\n"
    asm += "".join(f".globl {name}\n{name}: .quad {n}\n" for n, name in enumerate(names))
    subprocess.run(["as", "--64", "-o", root / "names.o"], text=True, input=asm, check=True)
    for style in ("gnu", "both"):
        file = root / f"{count}-{style}.so"
        subprocess.run([linker, "-shared", "-soname", file.name, "--hash-style=" + style,
                        "-o", file, root / "names.o"], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for n in (0, 1, 5, 6, 7, 8, 17, 32, 129):
            build(Path(tmp), args.linker, n)
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynIndexReplay.lean", tmp], check=True)
