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


def check_loop(
    binary: Path, symbol: str, expected: dict[str, tuple[str, int]], *, two_loops: bool = False
) -> None:
    """Require all instruction families in the same loop, allowing unrolling."""
    missing = []
    matched = []
    for loop in loops(binary, symbol):
        missing.append([
            name for name, (pattern, minimum) in expected.items()
            if sum(1 for op in loop.values() if re.match(pattern, op)) < minimum
        ])
        if not missing[-1]:
            matched.append(loop.keys())
    closest = min(missing, key=len)
    if not matched:
        raise SystemExit(f"{symbol} missing instructions in the block loop: {', '.join(closest)}")
    if two_loops and not any(a.isdisjoint(b) for a in matched for b in matched):
        raise SystemExit(f"{symbol} expected {', '.join(expected)} in two separate loops")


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
    check_loop(binary, symbol, expected)
    print(f"{symbol} uses AVX-512 for accumulation and scrambling")


def check_rank(binary: Path) -> None:
    symbol = "bald_gc_pre::rank_and_renumber_popcnt"
    # Both building the prefix ranks and renumbering edges must use POPCNT.
    check_loop(binary, symbol, {"POPCNT": (r"popcnt ", 1)}, two_loops=True)
    print(f"{symbol} uses POPCNT")


def check_digests(binary: Path) -> None:
    # Four groups of four big-endian words per SHA block. The output also
    # uses PSHUFB. Check both the main and padded loops so a vectorized
    # tail cannot hide a regression in the main loop.
    check_loop(binary, "bald_sha256::sha256_shani", {
        "four vector byte swaps": (r"pshufb xmm", 4),
        "64 SHA rounds": (r"sha256rnds2 xmm", 32),
        "packed additions": (r"paddd xmm", 30),
    }, two_loops=True)
    # One 128-byte block uses eight AES lanes or four pairs. LLVM can fold
    # unaligned loads into VAESENC and unroll multiple blocks together.
    check_loop(binary, "bald_output_digest::digest_chunk_aes", {
        "128-bit loads": (r"(?:movdqu|movups|aesenc) xmm\d+,XMMWORD PTR ", 8),
        "eight AES lanes": (r"aesenc xmm", 8),
    })
    check_loop(binary, "bald_output_digest::digest_x86::digest_chunk_vaes", {
        "256-bit loads": (r"(?:vmovdqu|vmovups|vaesenc) ymm\d+,(?:ymm\d+,)?YMMWORD PTR ", 4),
        "four VAES pairs": (r"vaesenc ymm", 4),
    })
    print("SHA-NI uses vector byte swaps and AES/VAES process full 128-byte blocks")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    args = parser.parse_args()
    check_hash(args.binary)
    check_rank(args.binary)
    check_digests(args.binary)


if __name__ == "__main__":
    main()
