"""Check the real COFF reader and both orders in the locked application."""
from pathlib import Path
import re
import subprocess
import sys

from dispatch import instructions
from record_check import compare
from verified import report


def inspect(program, language):
    symbols = subprocess.check_output(["nm", "-C", "--defined-only", program], text=True)
    for name, swaps in (("big_word", 1), ("little_word", 0)):
        hits = re.findall(rf"^[0-9a-f]+ [Tt] ((?:\w+::)?{name})$", symbols, re.M)
        if len(hits) != 1:
            raise ValueError(f"missing optimized reader {name}")
        body = instructions(program, hits[0])
        print(language, name, body, flush=True)
        # A fixed-width reader can use a single unaligned load. There
        # must be no per-byte loop, bounds checks or run-time selector.
        if (len(body) != swaps + 2 or body[-1] != "ret"
                or not re.fullmatch(r"mov\s+eax,DWORD PTR \[rdi\]", body[0])
                or swaps and not re.fullmatch(r"bswap\s+eax", body[1])):
            raise ValueError(f"unexpected optimized reader {name}")


def main(reach):
    capture = report(reach, "reach")
    names = ["bald_coff_types", "bytemuck", "bald_binary_read", "bald_id", "anyhow"]
    if {k.replace("-", "_") for k in capture["labels"]} != set(names):
        raise ValueError("not the COFF closure with whole-program validation")
    expected = b"orders 3297513674\n34404 9 75\n39 4294967294 6\nextended 655361\n"
    proved = compare(reach, capture, "bald-coff-types", names, "records", expected, inspect)
    print("65536 inputs in each byte order, header casts and extended relocation table matched twice, verdict", proved)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))
