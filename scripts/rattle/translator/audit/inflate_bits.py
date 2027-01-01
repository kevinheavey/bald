"""Compare the raw zlib-rs reader with a strict indexed reader and a mathematical stream."""
import argparse
from pathlib import Path
import re
import subprocess

import inflate_bits_cases as cases
import inflate_bits_source as source
import inflate_check


MUTATIONS = [
    ("(self.bits_used as usize) < n", "(self.bits_used as usize) <= n", "grind (more r.bytes.now r.ptr"),
    ("Err(ReturnCode::Ok);", "Err(ReturnCode::BufError);", "goal returns-then-ptr-end-clause-empty"),
    ("(63 ^ self.bits_used)", "(55 ^ self.bits_used)", "grind (advance b grind, count b grind)"),
    ("self.bit_buffer |= read", "self.bit_buffer ^= read", "impl-BitReader-a-refill-returns-clause-word k = grind"),
    ("self.bit_buffer >>= n;", "self.bit_buffer >>= 1;", "`impl-BitReader-a-drop_bits` has goals"),
    ("self.ptr - len as usize", "self.ptr", "goal returns-clause-cursor"),
    ("let value = value & ((1 << bits) - 1);", "let value = value & ((1 << bits) - 2);",
     "impl-BitReader-a-prime-sub-allowed k h = grind"),
    ("buf[len] = self.bit_buffer as u8;", "buf[len] = 0;", "grind (div-div-eq-div-mul h (2 ^ m) 256"),
    ("usize::min(buf.len(), self.bytes_remaining())", "usize::min(buf.len(), 0)",
     "k.min-number_of_bytes.result) r.bytes.now"),
    ("bytes_remaining_including_buffer() < 15", "bytes_remaining_including_buffer() <= 15",
     "goal returns-clause-cursor"),
    ("hold & ((1u64 << n) - 1)", "hold & ((1u64 << n) - 1) & 255", "grind (bit_and-two-pow-sub-one n s.bit_buffer"),
]


def machine(path):
    # Check the fully inlined strict client, which has no Rust CPU helper.
    asm = subprocess.check_output(["objdump", "-d", "--disassemble=inflate_bits::exercise", path], text=True)
    for op in (r"shlx\s+%r\w+,\(%r\w+,%r\w+,1\),%r\w+", r"shrx\s", r"xor\s+\$0x3f,", r"or\s+\$0x38,"):
        if not re.search(r"\b" + op, asm):
            raise ValueError(("review the inlined x86-64-v3 refill", op))
    print("inlined full-word load with BMI2 shift and cursor update", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    inflate_check.run(parser.parse_args().report.resolve(strict=True), source, cases, MUTATIONS, machine)
