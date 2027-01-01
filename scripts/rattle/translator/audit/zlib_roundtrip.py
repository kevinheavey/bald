"""Differential stable Deflate and incremental Inflate, including recovery and resets."""
import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import os
from pathlib import Path
from random import Random
import re
from struct import Struct
import subprocess
import tempfile
import zlib

import zlib_release
import zlib_stream
from verified import WORKSPACE

REQUEST = Struct("<8BII")
EVENT = Struct("<BBIIIQQI")
LENGTHS = Struct("<II")
NO_MESSAGE = (1 << 32) - 1
OK, BUF, END, NEED_DICT, STREAM_ERROR, DATA_ERROR = range(6)


@dataclass(frozen=True)
class Case:
    data: bytes
    wrap: int = 1
    bits: int = 15
    level: int = 1
    memory: int = 8
    strategy: int = 0
    flush: int = 0
    change: int = 0
    mode: int = 0
    dictionary: bytes = b""
    stored_error: bool = False

    def request(self):
        return REQUEST.pack(self.wrap, self.bits, self.level, self.memory, self.strategy, self.flush, self.change,
                            self.mode, len(self.data), len(self.dictionary)) + self.data + self.dictionary

    def key(self):
        return self.request()[:REQUEST.size].hex()


def cases():
    rng = Random(871)
    # Force long matches, including sliding the window and processing
    # incompressible data near the stored-block boundaries.
    seed = rng.randbytes(8191)
    repeated = seed * 34 + b"end"
    saved = seed[:32] * 2123 + bytes(10000) + b"tail"
    random = rng.randbytes(65537)
    for wrap in range(3):
        for level in range(10):
            for mode, data in enumerate((saved, random, repeated)):
                yield Case(data, wrap, level=level, flush=(0, 1, 2, 3, 5)[(level + mode) % 5], mode=mode)
        for strategy in range(5):
            for flush in (0, 1, 2, 3, 5):
                yield Case(saved, wrap, level=6, strategy=strategy, flush=flush, mode=4)
        for n in (0, 1, 15, 16, 17, 257, 258, 259, 32767, 32768, 32769):
            yield Case(random[:n], wrap, level=9, change=3, flush=2)
        for bits in range(9, 16):
            for memory in (1, 9):
                yield Case(repeated[:45077], wrap, bits, 5, memory, flush=5, mode=1)
        # Trees returns at a stored header. Re-entering it after a sync
        # or full flush in 0.6.9 can reject valid data. Check the specific
        # Rust diagnostic, cursors, and all output before the error.
        data = (Random(1).randbytes(65768 // 3 + 1) * 3)[:65768]
        for flush in (1, 2, 3, 5):
            yield Case(data, wrap, flush=flush, mode=3, stored_error=flush in (2, 3))
    for size in (1, 15, 32, 5552, 32767, 32768, 32769, 65537):
        dictionary = rng.randbytes(size)
        data = dictionary[-4096:] * 3 + saved[:1000]
        for mode in (0, 2, 4):
            yield Case(data, mode=mode, dictionary=dictionary, flush=2)
    for level in (0, 1, 6, 9):
        for flush in (0, 1, 2, 3, 5):
            yield Case(saved, level=level, flush=flush, change=6 if level < 6 else 1, mode=2)


def check_wire(case, wire, plain):
    """A complete single member, its wrapper and its independent dictionary."""
    kwargs = dict(zdict=case.dictionary) if case.dictionary else {}
    decoder = zlib.decompressobj((-15, 15, 31)[case.wrap], **kwargs)
    data = decoder.decompress(wire, len(plain) + 1)
    if (data != plain or decoder.unused_data or decoder.unconsumed_tail or not decoder.eof):
        raise ValueError(("invalid member", case.key()))
    if case.wrap == 1:
        if int.from_bytes(wire[-4:], "big") != zlib.adler32(plain):
            raise ValueError("invalid Adler trailer")
        if bool(wire[1] & 32) != bool(case.dictionary):
            raise ValueError("invalid FDICT")
        if case.dictionary and int.from_bytes(wire[2:6], "big") != zlib.adler32(case.dictionary):
            raise ValueError("invalid dictionary header")
    if case.wrap == 2:
        if int.from_bytes(wire[-8:-4], "little") != zlib.crc32(plain) or int.from_bytes(wire[-4:], "little") != len(plain):
            raise ValueError("invalid gzip trailer")


def record(data, pos):
    if len(data) - pos < EVENT.size:
        raise ValueError("short event")
    tag, code, arg, supplied, capacity, used, written, length = EVENT.unpack_from(data, pos)
    pos += EVENT.size
    message = None
    if length != NO_MESSAGE:
        if pos + length > len(data):
            raise ValueError("short diagnostic")
        message = data[pos:pos+length].decode()
        pos += length
    return pos, tag, code, arg, supplied, capacity, used, written, message


def member(case, data, start, plain, counts):
    pos = start
    last = [(0, 0), (0, 0)]
    dict_id = zlib.adler32(case.dictionary)
    levels, dicts, input_ends = [], [], []
    encoded = decoded = False
    while pos < len(data) and data[pos] != 255:
        pos, tag, code, arg, n, cap, used, written, message = record(data, pos)
        counts[(tag, code)] += 1
        if decoded or tag > 4 or encoded != (tag in (1, 4)):
            raise ValueError(("unexpected event order", tag, code))
        previous, output = last[int(encoded)]
        if tag >= 2:
            if cap or (used, written) != (previous, output):
                raise ValueError("configuration changed data cursors")
            if tag == 3:
                levels.append((arg, code))
            else:
                if n != len(case.dictionary) or not n or arg != (dict_id if code == OK else 0):
                    raise ValueError(("dictionary checksum or size", tag, code, n, arg, dict_id))
                dicts.append((tag, code))
            continue
        if not (previous <= used <= previous + n and output <= written <= output + cap):
            raise ValueError(("invalid cursor", tag, used, written, previous, n, output, cap))
        last[tag] = used, written
        if tag == 0:
            if (previous + n > len(plain) or code not in (OK, BUF, END) or arg not in (case.flush, 4)):
                raise ValueError(("encoding outcome", code, arg))
            if code == END:
                if used != len(plain) or arg != 4:
                    raise ValueError("premature end when compressing")
                encoded = True
        else:
            input_ends.append(previous + n)
            if code == NEED_DICT:
                if not case.dictionary or arg != dict_id:
                    raise ValueError("unexpected dictionary id")
                dicts.append((tag, code))
            elif code in (END, DATA_ERROR):
                decoded = True
                if case.stored_error:
                    if (code != DATA_ERROR or message != "invalid stored block lengths"
                            or written != (len(plain) + 1) // 2):
                        raise ValueError(("lost Trees diagnostic", code, message, written))
                elif code != END or message is not None:
                    raise ValueError(("unexpected final status", code, message))
            elif code not in (OK, BUF):
                raise ValueError(("bad decoder status", code, message))
    if not decoded or not encoded or pos + 1 + LENGTHS.size > len(data):
        raise ValueError("incomplete transcript")
    if dicts != ([(2, OK), (1, NEED_DICT), (4, DATA_ERROR), (4, OK)] if case.dictionary else []):
        raise ValueError(("wrong dictionary transitions", dicts))
    if case.change and plain:
        if len(levels) != 2 or levels[0] != (11, STREAM_ERROR) or levels[1] not in ((case.change, OK), (case.change, BUF)):
            raise ValueError(("level change", levels))
    elif levels:
        raise ValueError("unexpected level change")
    n, size = LENGTHS.unpack_from(data, pos + 1)
    pos += 1 + LENGTHS.size
    wire = data[pos:pos+n]
    output = data[pos+n:pos+n+size]
    if (last[0] != (len(plain), n) or last[1][1] != size or max(input_ends) > n + 8
            or len(output) != size or len(wire) != n or output != plain[:size]):
        raise ValueError("partial or incorrect output")
    if case.stored_error:
        if not 0 < last[1][0] < n:
            raise ValueError("invalid error position")
    elif last[1] != (n, len(plain)):
        raise ValueError("failed to stop at the first member")
    check_wire(case, wire, plain)
    return pos + n + size


def validate(samples, data):
    pos = 0
    counts = Counter()
    ends = []
    for i, case in enumerate(samples):
        for plain in (case.data, case.data[len(case.data)//3:]):
            try:
                pos = member(case, data, pos, plain, counts)
            except (ValueError, zlib.error) as e:
                raise ValueError(("case", i, case.key(), len(plain), e)) from e
        ends.append(pos)
    if pos != len(data):
        raise ValueError("trailing output")
    print("events", dict(counts), flush=True)
    return ends


def exercise(root, program, samples, source, reference=None, ends=None):
    for _ in range(2):
        with tempfile.TemporaryDirectory(dir=root) as stage:
            request = Path(stage, "requests.bin")
            request.write_bytes(source)
            run = subprocess.run([program], cwd=stage, capture_output=True, timeout=120)
            if run.returncode or run.stdout or run.stderr or request.read_bytes() != source:
                raise ValueError((program, run.returncode, run.stdout[:512], run.stderr[:1024]))
            out = Path(stage, "answers.bin").read_bytes()
        if reference is None:
            ends = validate(samples, out)
            reference = out
        if out != reference:
            pos = next((i for i, (a, b) in enumerate(zip(reference, out)) if a != b), min(len(reference), len(out)))
            index = min(sum(end <= pos for end in ends), len(samples) - 1)
            raise ValueError((program, index, samples[index].key(), pos,
                              reference[pos:pos+32].hex(), out[pos:pos+32].hex()))
    print(program.name, "twice", len(reference), sha256(reference).hexdigest(), flush=True)
    return reference, ends


def packed(program, name, operation):
    # Locate the instruction relative to its function to keep the GDB
    # check independent of ASLR and the order in which objects link.
    assembly = subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", "-j", ".rattle.text",
                                        "--disassemble=" + name, program], text=True)
    base = re.search(r"^([0-9a-f]+) <" + re.escape(name) + r">:", assembly, re.M)
    instruction = re.search(r"^\s*([0-9a-f]+):\s+" + operation + r"\s+.*%(xmm|ymm)", assembly, re.M)
    if not base or not instruction:
        raise ValueError(("missing packed instruction", name, operation))
    offset = int(instruction[1], 16) - int(base[1], 16)
    return f"*'{name}'+{offset}", operation + "/" + instruction[2]


def trace(gdb, root, cargo, guest, samples):
    cases = [s for s in samples if s.wrap == 2 and s.level in (1, 2, 4) and len(s.data) > 262144]
    if len(cases) != 3:
        raise ValueError("missing long gzip input")
    request = b"".join(s.request() for s in cases)
    prefix = "zlib_rs::deflate::"
    compare = prefix + "compare256::"
    slide = prefix + "slide_hash::"
    reference = None
    for program in (cargo, guest):
        targets = [(f"'{prefix}algorithm::fast::deflate_fast'", "fast")]
        if program == cargo:
            targets += [(f"'{compare}avx2::compare256'", "avx2-compare"),
                        (f"'{slide}avx2::slide_hash_chain'", "avx2-slide")]
        else:
            targets += [packed(program, compare + "compare256_slice", "vpcmpeqb"),
                        packed(program, compare + "compare256_slice", "vpmovmskb"),
                        packed(program, slide + "slide_hash_chain", "vpsubusw")]
            for op in ("fold", "finish"):
                targets.append((f"'zlib_rs::crc32::pclmulqdq::checksum_{op}::adapter'", "native-crc-" + op))
        commands = ["set breakpoint pending off"]
        for bp, label in targets:
            commands.extend(["tbreak " + bp, "commands", "silent", f'printf "HIT {label}\\n"', "continue", "end"])
        with tempfile.TemporaryDirectory(dir=root) as tmp:
            folder = Path(tmp)
            (folder / "requests.bin").write_bytes(request)
            (folder / "commands").write_text("\n".join(commands + ["run", ""]))
            result = subprocess.run([gdb, "-nx", "-q", "-batch", "-iex", "set auto-load off", "-ex",
                                     "set disable-randomization off", "-x", "commands", program],
                                    cwd=folder, capture_output=True, timeout=90, env=dict(os.environ, DEBUGINFOD_URLS=""))
            hits = Counter(line[4:] for line in result.stdout.decode().splitlines() if line.startswith("HIT "))
            if (result.returncode or b"exited normally" not in result.stdout or b"not defined" in result.stderr
                    or hits != Counter(label for _, label in targets) or (folder / "requests.bin").read_bytes() != request):
                raise ValueError(("wrong optimized path", hits, result.stdout[-500:], result.stderr[:500]))
            answer = (folder / "answers.bin").read_bytes()
            if reference is None:
                validate(cases, answer)
                reference = answer
            elif answer != reference:
                raise ValueError("different traces under gdb")
        print(program.name, "executed", sorted(hits), flush=True)


def run(path, gdb=None):
    label, control = zlib_release.inputs(path)
    client = Path(__file__).with_suffix(".rs")
    code = client.read_bytes()
    samples = list(cases())
    requests = b"".join(s.request() for s in samples)
    print(label, len(samples), "requests", sha256(requests).hexdigest(), flush=True)
    with (tempfile.TemporaryDirectory() as wd,
          tempfile.TemporaryDirectory(dir=WORKSPACE, prefix="round_") as build):
        work, root = Path(wd), Path(build)
        reference, ends = None, None
        for program in zlib_stream.programs(work, code, control):
            reference, ends = exercise(work, program, samples, requests, reference, ends)
        (root / "client.rs").write_bytes(code)
        target = zlib_release.runtime(root, "roundtrip", code, [label], [label])
        exercise(work, target, samples, requests, reference, ends)
        if gdb:
            trace(gdb, work, work / "cargo", target, samples)
    if (label, control) != zlib_release.inputs(path) or code != client.read_bytes():
        raise ValueError("roundtrip inputs changed")
    print("two generations compared, unproved release executable")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gdb", help="also trace optimized code on an AVX2 and PCLMULQDQ host")
    parser.add_argument("codec", type=Path)
    options = parser.parse_args()
    run(options.codec.resolve(strict=True), options.gdb)
