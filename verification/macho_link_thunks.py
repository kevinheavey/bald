#!/usr/bin/env python3
"""Check the thunks that `MachoLinkMain` puts into arm64 programs with much code.

A `bl` reaches 128 MB. Programs whose functions lie close to that limit, or
all over a larger one, have to link. Each call in the output must then lead to its
symbol, and go through a thunk only if the symbol is out of reach.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import struct
import sys
import tempfile

import macho_link_programs as corpus

LINKER = Path(os.environ["LEAN_PATH"], "MachoLinkMain").resolve(strict=True)
REACH = 1 << 27
MB = 1 << 20
COLD = ".section __TEXT,__cold,regular,pure_instructions"


def function(name, calls):
    """Code that only makes calls. Its symbol marks the first of them."""
    return "\n".join([".p2align 2", f".globl _{name}", f"_{name}:", *(f" bl _{c}" for c in calls), " ret"])


def pad(n, size):
    """Code in pieces that leave room for thunks between them."""
    sizes = [16 * MB] * (size // (16 * MB)) + [size % (16 * MB)]
    return "\n".join(f".globl _pad{n}_{i}\n_pad{n}_{i}: .space {s}" for i, s in enumerate(sizes) if s)


def link(work, parts, status=0):
    work.mkdir()
    (work / "code.s").write_text("\n".join([".text", *parts, ".subsections_via_symbols", ""]))
    corpus.run(["clang", "--target=arm64-apple-macos13.0", "-c", "code.s"], work)
    return corpus.run([LINKER, "-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-dylib", "-undefined",
                       "dynamic_lookup", "code.o", "-o", "out"], work, status=status)


def signed(value, bits):
    return value - (1 << bits) if value >> (bits - 1) else value


def check(work, functions):
    """Follow every call, and return how many go through thunks."""
    image = work / "out"
    symbols = {}
    for line in corpus.run(["llvm-nm", "--defined-only", image]).splitlines():
        address, _, name = line.split()
        symbols[name[1:]] = int(address, 16)
    stubs = re.search(r"__stubs +\w+ (\w+)", corpus.run(["llvm-objdump", "-h", image]))
    direct = far = 0
    with open(image, "rb") as file:
        def words(address, n):
            # A library starts at zero, so that addresses in __TEXT are positions in the file.
            file.seek(address)
            return struct.unpack(f"<{n}I", file.read(4 * n))

        for name, calls in functions.items():
            for i, (callee, word) in enumerate(zip(calls, words(symbols[name], len(calls)))):
                at = symbols[name] + 4 * i
                wanted = symbols[callee] if callee in symbols else int(stubs[1], 16)
                if word >> 26 != 0b100101:
                    sys.exit(f"{work.name}: the call at {at:#x} is {word:#x}")
                target = at + 4 * signed(word & 0x3ffffff, 26)
                if -REACH <= wanted - at < REACH:
                    direct += 1
                else:
                    far += 1
                    page, low, jump = words(target, 3)
                    if page & 0x9f00001f != 0x90000010 or low & 0xffc003ff != 0x91000210 or jump != 0xd61f0200:
                        sys.exit(f"{work.name}: the call at {at:#x} leads to no thunk")
                    pages = signed((page >> 5 & 0x7ffff) << 2 | page >> 29 & 3, 21)
                    target = (target & ~4095) + 4096 * pages + (low >> 10 & 4095)
                if target != wanted:
                    sys.exit(f"{work.name}: the call of {callee} at {at:#x} leads to {target:#x}, not {wanted:#x}")
    return direct, far


def limit(work, distance, back):
    """One call over `distance` bytes, had the linker added nothing."""
    ends = {"first": [] if back else ["last"], "last": ["first"] if back else []}
    size = 4 * len(ends["first"]) + 4
    link(work, [function("first", ends["first"]), pad(0, distance - size), function("last", ends["last"])])
    return check(work, ends)


def scattered(work, seed):
    """Functions all over two sections. The last one's symbol comes from a library."""
    r = random.Random(seed)
    names = [f"f{i}" for i in range(10)]
    functions = {n: r.sample([*names, "elsewhere"], 4) for n in names}
    parts = []
    for i, n in enumerate(names):
        if i == 6:
            parts.append(COLD)
        parts += [function(n, functions[n]), pad(i, 4 * r.randrange(4 * MB, 10 * MB))]
    link(work, parts)
    return check(work, functions)


def whole(work):
    """No thunk can be near a call in the middle of a function that is too large."""
    big = ".p2align 2\n.globl _big\n_big: bl _last\n .space 0x8100000"
    text = link(work, [big, function("last", [])], 1)
    if "branch target is out of range" not in text:
        sys.exit(f"expected an error about the distance, not\n{text}")
    return 0, 0


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--cases", type=int, default=1, help="how many programs with functions all over")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temporary, ThreadPoolExecutor(2) as pool:
        work = Path(temporary).resolve()
        near = [(REACH - 4, False), (REACH, False), (REACH, True), (REACH + 4, True)]
        jobs = [pool.submit(scattered, work / f"scattered-{seed}", seed) for seed in range(args.seed, args.seed + args.cases)]
        jobs += [pool.submit(limit, work / f"{'back' if back else 'forward'}-{distance:#x}", distance, back)
                 for distance, back in near]
        jobs.append(pool.submit(whole, work / "whole"))
        direct, far = map(sum, zip(*(job.result() for job in jobs)))
    if far < 10 or direct < 10:
        sys.exit(f"saw only {far} calls through thunks and {direct} others")
    print(f"followed {far} calls through thunks and {direct} direct ones in {len(jobs) - 1} programs")


if __name__ == "__main__":
    main()
