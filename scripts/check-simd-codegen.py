#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Inspect the packaged Linux x86-64 linker or AArch64 release benchmarks with GNU objdump."""

import argparse
import re
import subprocess
from pathlib import Path


def disassemble(binary: Path, symbol: str, *, arm: bool = False) -> dict[int, str]:
    options = [] if arm else ["-M", "intel"]
    command = ["objdump", "-dC", *options, "--no-show-raw-insn", f"--disassemble={symbol}", str(binary)]
    assembly = subprocess.check_output(command, text=True)
    instructions = {}
    for line in assembly.splitlines():
        match = re.match(r"\s*([0-9a-f]+):\s+(.+)", line)
        if match:
            code = match[2].split("//" if arm else "#")[0]
            instructions[int(match[1], 16)] = " ".join(code.split())
    if not instructions:
        raise SystemExit(f"No instructions found in {symbol}. Check the symbol table and run {' '.join(command)}")
    return instructions


def loops(instructions: dict[int, str]) -> list[dict[int, str]]:
    """Collect backwards branch ranges so a vectorized tail cannot mask a scalar loop."""
    ranges = []
    for address, instruction in instructions.items():
        branch = re.match(r"(?:j\w+|b(?:\.\w+)?) ([0-9a-f]+) ", instruction)
        if branch and (target := int(branch[1], 16)) < address and target in instructions:
            ranges.append({pc: op for pc, op in instructions.items() if target <= pc <= address})
    return ranges


def check_loop(
    binary: Path,
    symbol: str,
    expected: dict[str, tuple[str, int]],
    *,
    two_loops: bool = False,
    arm: bool = False,
    limits: dict[str, tuple[str, int]] | None = None,
) -> None:
    """Require all instruction families in the same loop, allowing unrolling."""
    missing = []
    matched = []
    for loop in loops(disassemble(binary, symbol, arm=arm)):
        missing.append([
            name for name, (pattern, minimum) in expected.items()
            if sum(1 for op in loop.values() if re.match(pattern, op)) < minimum
        ])
        for name, (pattern, maximum) in (limits or {}).items():
            if sum(1 for op in loop.values() if re.match(pattern, op)) > maximum:
                missing[-1].append(name)
        if not missing[-1]:
            matched.append(loop.keys())
    if not missing:
        raise SystemExit(f"No loops found in {symbol}")
    closest = min(missing, key=len)
    if not matched:
        raise SystemExit(f"{symbol} failed block loop checks: {', '.join(closest)}")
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


def streaming_loop(instructions: dict[int, str], width: str, count: int, *, fused: bool = False) -> bool:
    """Require full-width loads, non-temporal stores and a subsequent fence."""
    load = re.compile(rf"v?mov(?:dqu\d*|dqa\d*|[au]p[sd]) {width.lower()}\d+,{width}WORD PTR ")
    store = re.compile(rf"v?movnt(?:dq|ps|pd) {width}WORD PTR ")
    for loop in loops(instructions):
        stores = [pc for pc, op in loop.items() if store.match(op)]
        if len(stores) < count:
            continue
        before = [op for pc, op in loop.items() if pc < stores[0]]
        if sum(bool(load.match(op)) for op in before) < count:
            continue
        if fused:
            # Look in the block loop that scrambles the hash. A store in
            # the residual loop alone or in an overlapping range won't do.
            if not any(op.startswith("vpsllq zmm") for op in loop.values()):
                continue
            # Storing before the hash load can stall on equal page offsets.
            if not all(any(op.startswith(kind) for op in before) for kind in ("vpshufd zmm", "vpmuludq zmm")):
                continue
            if sum(bool(load.match(op)) for op in before) < 2:
                continue
        if any(op == "sfence" and pc > stores[-1] for pc, op in instructions.items()):
            return True
    return False


def check_streaming(binary: Path) -> None:
    copy = "bald_output_bytes::streaming::copy"
    if not streaming_loop(disassemble(binary, copy), "ZMM", 4):
        raise SystemExit(f"{copy} lost its four loads before streaming stores or SFENCE")
    fused = "bald_input_copy_hash::avx512::copy_hash"
    if not streaming_loop(disassemble(binary, fused), "ZMM", 1, fused=True):
        raise SystemExit(f"{fused} lost its load-before-store sequence or SFENCE")
    # The staging copy is normally inlined into a Rayon worker. Find it
    # by the originating closure instead of pinning a full generic name.
    symbols = subprocess.check_output(["nm", "-C", "--defined-only", str(binary)], text=True)
    for line in symbols.splitlines():
        if re.search(r"bald_output_strtab::(?:stream|write)\b", line):
            _, kind, symbol = line.split(maxsplit=2)
            if kind in ("t", "T") and streaming_loop(disassemble(binary, symbol), "XMM", 1):
                print("String table, output and fused hash copies use streaming stores and SFENCE")
                return
    raise SystemExit("bald_output_strtab lost its streaming loop or SFENCE")


def check_rank(binary: Path) -> None:
    symbol = "bald_gc_pre::rank_and_renumber_popcnt"
    # Both building the prefix ranks and renumbering edges must use POPCNT.
    check_loop(binary, symbol, {"POPCNT": (r"popcnt ", 1)}, two_loops=True)
    print(f"{symbol} uses POPCNT")


def check_names(binary: Path) -> None:
    # Both targets of the cached bounded scanner must still be present.
    for feature, prefix, width in (("sse2", "", "xmm"), ("avx2", "v", "ymm")):
        check_loop(binary, f"bald_input_name::nul_len_{feature}", {
            "byte comparison": (rf"{prefix}pcmpeqb {width}", 1),
            "zero mask": (rf"{prefix}pmovmskb \w+,{width}", 1),
        })
    # Each half of the 16-byte GDB block contributes eight weighted
    # 32-bit terms. Check the vector loop separately from the scalar tail.
    check_loop(binary, "bald_output_gdb_hash::avx2::hash::__fearless_simd_kernel", {
        "widen bytes": (r"vpmovzxbd ymm", 2),
        "multiply by weights": (r"vpmulld ymm", 2),
        "sum both halves": (r"vpaddd ymm", 1),
    })
    print("Bounded name scans use SSE2 and AVX2 and the GDB hash uses AVX2")


def check_digests(binary: Path) -> None:
    # Four groups of four big-endian words per SHA block. One loop hashes the
    # whole blocks and the padding, of one message or of two together.
    for messages in (1, 2):
        check_loop(binary, f"bald_sha256::sha256_shani::<{messages}>", {
            "four vector byte swaps": (r"pshufb xmm", 4 * messages),
            "schedule windows": (r"palignr xmm\d+,.*,0x4$", 12 * messages),
            "second round pairs": (r"pshufd xmm\d+,.*,0xe$", 16 * messages),
            "64 SHA rounds": (r"sha256rnds2 xmm", 32 * messages),
            "packed additions": (r"paddd xmm", 30 * messages),
        })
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


def check_arm_digests(sha: Path, aes: Path) -> None:
    # One loop hashes the whole blocks and the padding, of one message or of
    # two together. Its rounds are written out: a loop over the groups indexes
    # the schedule in memory.
    for messages in (1, 2):
        check_loop(sha, f"bald_sha256::sha256_arm::<{messages}>", {
            "four vector byte swaps": (r"rev32 v\d+\.16b,", 4 * messages),
            "packed additions": (r"add v\d+\.4s,", 18 * messages),
            "64 SHA rounds": (r"sha256h ", 16 * messages),
            "second halves of the rounds": (r"sha256h2 ", 16 * messages),
            "first schedule steps": (r"sha256su0 ", 12 * messages),
            "second schedule steps": (r"sha256su1 ", 12 * messages),
        }, arm=True, limits={
            "no lane reconstruction": (r"fmov (?:s\d+, w|w\d+, s)|ld1 \{v\d+\.s\}\[", 0),
            "states and schedules in registers": (r"st[rp] q", 0),
        })
    symbol = "bald_output_digest::digest_arm::digest_chunk_aes"
    check_loop(aes, symbol, {
        "paired input loads": (r"ldp q", 4),
        "eight AES lanes": (r"aese v", 8),
        "MixColumns": (r"aesmc v", 8),
        "vector XOR": (r"eor v\d+\.16b,", 8),
    }, arm=True)
    # A multiple of 128 bytes can write all eight lanes straight from
    # registers, bypassing the stack buffer used for the partial block.
    pairs = 0
    for op in disassemble(aes, symbol, arm=True).values():
        if re.match(r"ld\w+ q|ret|b\b", op):
            pairs = 0
        elif re.match(r"stp q\d+, q\d+, \[x\d+", op):
            pairs += 1
            if pairs == 4:
                break
    else:
        raise SystemExit(f"{symbol} lost direct stores for complete blocks")
    print("AArch64 SHA-256 uses vector byte swaps and AES processes eight lanes")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("binary", nargs="?", type=Path, help="packaged Linux x86-64 linker")
    target.add_argument("--arm-digests", type=Path, nargs=2, metavar=("SHA", "AES"), help="AArch64 benchmarks")
    args = parser.parse_args()
    if args.arm_digests:
        check_arm_digests(*args.arm_digests)
        return
    check_hash(args.binary)
    check_streaming(args.binary)
    check_rank(args.binary)
    check_names(args.binary)
    check_digests(args.binary)


if __name__ == "__main__":
    main()
