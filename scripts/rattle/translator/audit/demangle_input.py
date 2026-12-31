"""Join Bald's two spelling oracles without changing whitespace or symbol order."""
import subprocess
import sys
from pathlib import Path

DATA = Path(__file__).resolve().parents[4] / "crates/bald-itanium-demangle/tests/data"


def rows(filename):
    text = subprocess.check_output(["zstd", "-qdc", DATA / filename])
    return [line.split(b"\t", 1) for line in text.splitlines()]


def main():
    gnu = rows("libiberty.tsv.zst")
    llvm = rows("wasm-ld-23.tsv.zst")
    if len(gnu) != 14966 or len(gnu) != len(llvm):
        raise ValueError("review changed Bald corpus sizes")
    joined = bytearray()
    for (left, first), (right, second) in zip(gnu, llvm, strict=True):
        if left != right or b"\t" in first:
            raise ValueError(f"incompatible corpus row for {left!r}")
        joined.extend(b"\t".join([left, first, second]) + b"\n")
    sys.stdout.buffer.write(joined)


if __name__ == "__main__":
    main()
