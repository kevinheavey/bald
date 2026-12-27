"""Exercise short local moves and corrupt copies of both real reproducers.

Run python3 verification/test_replaced_link.py --linker target/debug/bald-elf.
"""
import argparse
from collections import Counter
from pathlib import Path
import signal
import tempfile
from unittest.mock import patch

from replaced_link import Program, Source, Wrong, check, need


def controls(program, padded):
    work = program.work
    old, warm, cold = ((work/side/"x").read_bytes() for side in ("before", "warm", "cold"))
    starts = {Path(w).name: Path(w).read_bytes() for w in program.command if w.endswith("crt1.o")}

    def objects(folder):
        return {**starts, **{file: (folder/file).read_bytes() for file in program.clean}}

    before, current = objects(work/"before"), objects(work)
    result = check(old, warm, before, current, cold, program.command)
    part, = [p for p in result.parts if p.file == "a.o" and p.name == ".text.zero_a"]
    code = bytes(part.o.bodies[part.i])
    need(0 < len(code) < 16 and part.place is not None, "expected a recovered short local")
    source, = [a for a, b, *_ in result.records(result.old)
               if b-a == len(code) and result.old.bytes(a, len(code)) == code]
    target = part.place
    need(target != source and result.new.bytes(target, len(code)) == code, "missing moved body")
    at = result.old.offset(source)
    need(warm[at:at+len(code)] == b"\xcc"*len(code), "missing trap fill")
    need(b"zero_a" not in result.old.at and b"zero_a" not in result.new.at, "local was not discarded")

    def reject(label, offset, replacement, inputs=current):
        bad = bytearray(warm)
        bad[offset:offset+len(replacement)] = replacement
        need(bad != warm or inputs != current, label, "did not change its input")
        try:
            check(old, bytes(bad), before, inputs, cold, program.command)
        except Wrong:
            return
        raise AssertionError(f"accepted {label}")

    def flip(label, offset):
        reject(label, offset, bytes([warm[offset] ^ 1]))

    flip("last byte of retired body", at+len(code)-1)
    if padded:
        end = max(b for a, b, *_ in result.records(result.old) if a < b <= source)
        need(len(code) == 5 and end < source and source % 32 == 0, "expected padding before five-byte local")
        reject("extra trap in adjacent padding", at-1, b"\xcc")
    else:
        flip("preceding instruction", at-1)
    flip("following instruction", at+len(code))
    flip("moved instruction", result.new.offset(target))
    # A plausible jump into live code cannot replace the expected trap fill.
    other = result.new.at[b"f1"][0].value
    reject("jump to another function", at, b"\xe9"+(other-source-5).to_bytes(4, "little", signed=True))
    record, = [r for a, b, r, *_ in result.records(result.new) if a == target and b > a]
    flip("wrong unwind target", result.new.offset(record+8))
    unrelated, = [p for p in result.parts if p.file == "b.o" and p.name == ".text.zero_b"]
    flip("other local", result.new.offset(unrelated.place))
    if unrelated.size == len(code):
        reject("ambiguous body", result.new.offset(unrelated.place), code)
    reject("different input local", 0, b"", {**current, "a.o": current["a.o"].replace(b"zero_a\0", b"zero_z\0")})
    print(f"{program.kind}: {source:#x} -> {target:#x}, {len(code)} bytes, rejected all corruptions")


def run(linker, seed, steps, padded=False):
    with tempfile.TemporaryDirectory(prefix="moved-local-") as folder:
        program = Program(seed, linker, Path(folder))
        counts = Counter()
        relaxed = program.run(steps, counts)
        need(counts["replace"] == 1, "did not exercise replacement for seed", seed)
        controls(program, padded)
        if seed == 38:
            need(relaxed and counts["relaxed replace"] == 1, "missing live replacement")
            need(relaxed.command == [w for w in program.command if w != "--no-relax"], "different replay flags")
            for file in program.clean:
                for generation in ("before", "."):
                    need((program.work/generation/file).read_bytes() == (relaxed.work/generation/file).read_bytes(),
                         "different replay input", generation, file)
            controls(relaxed, padded)
            runtime_controls(relaxed)


def runtime_controls(program):
    crash, ok = (-signal.SIGSEGV, b""), (0, b"1 42\n")
    nonzero, empty = (1, ok[1]), (0, b"")
    for pair in ((crash, crash), (nonzero, nonzero), (empty, empty), (crash, ok), (ok, (0, b"other"))):
        with patch.object(program, "output", side_effect=pair):
            try:
                program.runtime("replace")
            except Wrong:
                continue
            raise AssertionError(f"accepted runtime results {pair}")


def matched_crash(linker):
    """Even with a good initial run, two crashing replacements must fail."""
    output = Program.output

    def fault(self, side):
        if "--no-relax" not in self.command and (self.work/"before").exists():
            return -signal.SIGSEGV, b""
        return output(self, side)

    with tempfile.TemporaryDirectory(prefix="matched-crash-") as folder, patch.object(Program, "output", fault):
        program = Program(38, linker, Path(folder))
        try:
            program.run(1, Counter())
        except Wrong as error:
            need("no successful execution after relaxed replace" in str(error), "unexpected failure", error)
            print("rejected matched crashes in the relaxed replacement")
            return
        raise AssertionError("accepted two crashing relaxed replacements")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    linker = parser.parse_args().linker.resolve()
    run(linker, 31, 2)
    run(linker, 38, 1)
    matched_crash(linker)

    # Also exercise a body exactly as long as a near jump. Give it an
    # alignment gap, so accepting a single extra trap would fail the test.
    write = Source.write

    def padded_source(self, file):
        return write(self, file).replace("static int zero_a(int x) { return x+97; }", r"""
asm(".pushsection .text.zero_a,\"ax\",@progbits\n.balign 32\n.type zero_a,@function\n"
    "zero_a:\n.cfi_startproc\nlea 97(%rdi),%eax\nnop\nret\n.cfi_endproc\n"
    ".size zero_a,.-zero_a\n.popsection");
""")

    with patch.object(Source, "write", padded_source):
        run(linker, 31, 2, padded=True)
