"""Check live DEFLATE match bytes and all initialized bytes touched by wide copies."""
import argparse
from pathlib import Path
import re
import subprocess

import inflate_check
import inflate_writer_cases as cases
import inflate_writer_source as source


MUTATIONS = [
    ("if current + length + N < capacity", "if current + length + N <= capacity", "block.1 i, block.2 i"),
    ("if self.remaining() >= len + N", "if self.remaining() > len + N", "λ i p. grind (lengths, elements)))"),
    ("self.filled += buf.len();", "self.filled += 1;", "((grind lengths, λ i p. grind"),
    ("self.buf.as_mut_slice()[self.filled] = byte;", "self.buf.as_mut_slice()[self.filled] = 0;",
     "grind elements)"),
    ("                        buf[current + i] = buf[current - offset_from_end + i];",
     "                        buf[current + i] = buf[current - offset_from_end];",
     "λ i lt. grind (elements, prev.1 i)"),
    ("                    buf[current..][..length].fill(element);",
     "                    buf[current..][..length].fill(0);",
     "grind (lengths, elements, equal_copies)"),
    ("buf.copy_within(start..start + length, current);", "buf.copy_within(start..start + length, start);",
     "λ i lt. grind (lengths, elements), λ i p q h."),
    ("            let chunk = load_chunk::<N>(buf, src);", "            let chunk = load_chunk::<N>(buf, dst);",
     "prev.2 i, write.1 (i - n)"),
    ("            let chunk = load_chunk::<N>(window, src);",
     "            let chunk = load_chunk::<N>(window, 0);",
     "prev.1 i, write.1 (i - n)"),
    ("buf[pos..pos + N].try_into().unwrap()", "buf[..N].try_into().unwrap()",
     "drop-take p (p + g.N) k.args.buf.now"),
]


def machine(program):
    symbols = subprocess.check_output(["nm", program], text=True)
    names = re.findall(r" T (inflate_writer::impl-Writer::copy_match_help#[a-z0-9]+)$", symbols, re.M)
    asm = "".join(subprocess.check_output(
        ["objdump", "-d", "--disassemble=" + name, program], text=True) for name in names)
    for operand in (r"\([^\n]+\),%ymm", r"%ymm[0-9]+,\("):
        if not re.search(r"\bvmov\w+\s+" + operand, asm):
            raise ValueError(("review packed writer machine code", operand, names))
    print("256-bit reads and writes present in the strict match implementation", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path, help="selected zlib-rs 0.6.9 Bald reach or release probe")
    inflate_check.run(parser.parse_args().report.resolve(strict=True), source, cases, MUTATIONS, machine)
