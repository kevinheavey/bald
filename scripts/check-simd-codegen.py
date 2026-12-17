#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Check the Linux x86-64 release binary with GNU objdump. No AVX-512 CPU required."""

import argparse
import re
import subprocess
from pathlib import Path


def loops(binary: Path, symbol: str) -> list[dict[int, str]]:
    """Collect backwards branch ranges so a vectorized tail cannot mask a scalar loop."""
    command = ["objdump", "-dC", "-M", "intel", "--no-show-raw-insn", f"--disassemble={symbol}", str(binary)]
    assembly = subprocess.check_output(command, text=True)
    instructions = {}
    ranges = []
    for line in assembly.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\s+(.+)", line)
        if not match:
            continue
        address = int(match[1], 16)
        instruction = " ".join(match[2].split("#")[0].split())
        instructions[address] = instruction
        branch = re.match(r"j\w+ ([0-9a-f]+) ", instruction)
        if branch and (target := int(branch[1], 16)) < address and target in instructions:
            ranges.append({pc: op for pc, op in instructions.items() if pc >= target})
    if not ranges:
        raise SystemExit(f"No loops found in {symbol}. Check the symbol table and run {' '.join(command)}")
    return ranges


def check_hash(binary: Path) -> None:
    symbol = "bald_input_copy_hash::avx512::copy_hash"
    # The streaming stores use ZMM even when both arithmetic steps scalarize.
    # Look for the lane swap, split products and 47-bit scramble in one block loop.
    expected = {
        "stripe swap": (r"vpshufd zmm\d+,.*,0x4e$", 1),
        "high words": (r"vpsrlq zmm\d+,.*,0x20$", 2),
        "stripe and scramble products": (r"vpmuludq zmm", 3),
        "lane additions": (r"vpaddq zmm", 3),
        "scramble shift": (r"vpsrlq zmm\d+,.*,0x2f$", 1),
        "scramble product": (r"vpsllq zmm\d+,.*,0x20$", 1),
    }
    missing = []
    for loop in loops(binary, symbol):
        missing.append([
            name for name, (pattern, minimum) in expected.items()
            if sum(1 for op in loop.values() if re.match(pattern, op)) < minimum
        ])
    closest = min(missing, key=len)
    if closest:
        raise SystemExit(f"{symbol} missing AVX-512 arithmetic in the block loop: {', '.join(closest)}")
    print(f"{symbol} uses AVX-512 for accumulation and scrambling")


def check_rank(binary: Path) -> None:
    symbol = "bald_gc_pre::rank_and_renumber_popcnt"
    # Both building the prefix ranks and renumbering edges must use POPCNT.
    counted = [
        loop.keys() for loop in loops(binary, symbol)
        if any(op.startswith("popcnt ") for op in loop.values())
    ]
    if not any(a.isdisjoint(b) for a in counted for b in counted):
        raise SystemExit(f"{symbol} expected POPCNT in two separate loops")
    print(f"{symbol} uses POPCNT")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    check_hash(args.binary)
    check_rank(args.binary)


if __name__ == "__main__":
    main()
