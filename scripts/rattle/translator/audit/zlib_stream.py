"""Release zlib-rs, all byte alignments, complete and interrupted members."""
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from pathlib import Path
import gzip
from random import Random
import re
from struct import pack, unpack_from
import subprocess
import sys
import tempfile
import zlib

from compression import DECODE
from deflate_cases import match_three
from native_release import compiler
from verified import WORKSPACE
import zlib_release as release


@dataclass(frozen=True)
class Sample:
    op: int
    data: bytes
    seed: int = 1
    split: int = 0
    cap: int = 0
    plain: bytes | None = None
    used: int | None = None
    dictionary: int | None = None
    align: int = 0

    def request(self):
        return pack("<BIIIII", self.op, self.align, self.seed, self.split,
                    self.cap, len(self.data)) + self.data


def source():
    code = DECODE.read_bytes()
    start = b"fn fast_zlib_member("
    if code.count(start) != 1:
        raise ValueError("review Bald's fast zlib path")
    function = code[code.index(start):]
    function = function[:function.index(b"\n}") + 2]
    if sha256(function).hexdigest() != "9104b627fe39ad35cb92c3eee3c2e1f1fa956240cec21482f0fe4f0a14f06528":
        raise ValueError("review fast decoder acceptance")
    return Path(__file__).with_suffix(".rs").read_bytes() + b"\n" + function + b"\n"


def checksums():
    rng = Random(99082)
    for n in (0, 1, 2, 7, 15, 16, 17, 31, 32, 33, 63, 64, 65, 255, 256, 257,
              5535, 5536, 5537, 5551, 5552, 5553, 11072, 11104, 32767, 32768, 32769):
        for i in range(32):
            data = [rng.randbytes(n), bytes(n), b"\xff" * n, (bytes(range(256)) * ((n + 255) // 256))[:n]][i % 4]
            seed = [1, 0, 0xfff0fff0, 0xffffffff, rng.getrandbits(32)][i % 5]
            yield Sample(0, data, seed, rng.randrange(n + 1), align=i)
    for n in (262143, 262144, 262145, 1048577):
        for split in (0, 1, 32, n // 2, n - 1, n):
            yield Sample(0, rng.randbytes(n), split=split, align=rng.randrange(32))


def streams():
    rng = Random(9183)
    for i, n in enumerate((0, 1, 2, 3, 15, 16, 31, 32, 63, 64, 65, 257, 258,
                           4095, 4096, 4097, 5552, 16385, 32767, 32768, 32769, 65537, 262144)):
        plain = (rng.randbytes(n) if i % 3 == 0 else
                 bytes(rng.randrange(32) for _ in range(n)) if i % 3 == 1 else
                 (b"abcde" * ((n + 4) // 5))[:n])
        enc = zlib.compress(plain, i % 10)
        for op, wire in ((1, enc), (2, enc[2:-4]), (3, gzip.compress(plain, mtime=0))):
            for suffix in (b"", b"trailing", wire):
                yield Sample(op, wire + suffix, cap=n + (7 if suffix else 0), plain=plain,
                             used=len(wire), align=rng.randrange(32))
            yield Sample(op, wire[:-1], cap=n + 3, align=i)
            if n:
                yield Sample(op, wire, cap=n - 1, align=31 - i)
            if op != 2:
                for j in (0, 1, len(wire) - 4, len(wire) - 1):
                    bad = wire[:j] + bytes([wire[j] ^ 1]) + wire[j + 1:]
                    yield Sample(op, bad, cap=n + 1, align=rng.randrange(32))
        for split, limit in [(1, 0), (len(enc) // 2, n // 3), (len(enc) - 1, n)]:
            yield Sample(4, enc, limit, split, n + 1, plain, len(enc), align=rng.randrange(32))
    for distance in range(1, 5):
        raw, plain = match_three(distance)
        yield Sample(2, raw, cap=len(plain), plain=plain, used=len(raw))
    # Truncate each byte of a fixed small stream and each trailer prefix.
    text = b"abc" * 501
    wire = zlib.compress(text)
    for n in range(len(wire)):
        yield Sample(1, wire[:n], cap=len(text), align=n % 32)
    dictionary = rng.randbytes(8192)
    c = zlib.compressobj(zdict=dictionary)
    encoded = c.compress(dictionary[3:]) + c.flush()
    yield Sample(1, encoded, cap=len(dictionary), dictionary=zlib.adler32(dictionary))
    for bad in (b"", b"\x01\x02", b"\xff" * 99, b"\x07", b"\x01\x04\x00\x03\x00ab"):
        for op in (1, 2, 3):
            yield Sample(op, bad, cap=128)
    for i in range(320):
        # Random malformed streams. They may accidentally be valid.
        bad = rng.randbytes(i + 1)
        try:
            zlib.decompress(bad, -15)
        except zlib.error:
            yield Sample(2, bad, cap=512, align=i % 32)


def validate(samples, result):
    end = 0
    counts = Counter()
    ends = []
    for i, s in enumerate(samples):
        if s.op == 0:
            item = unpack_from("<7I", result, end)
            end += 28
            a = zlib.adler32(s.data, s.seed)
            crc = zlib.crc32(s.data, s.seed)
            canonical = s.seed >> 16 < 65521 and (s.seed & 65535) < 65521
            if canonical and item[:5] != (a, zlib.adler32(s.data[:s.split], s.seed),
                                          zlib.adler32(s.data[s.split:]), a, a):
                raise ValueError(("Adler-32", i, s.seed, s.split, item, a))
            if item[5:] != (crc, crc):
                raise ValueError(("CRC-32", i, item, crc))
            counts["checksum"] += 1
        else:
            for step in range(2 if s.op == 4 else 1):
                code, dict_id, used, written, message = unpack_from("<BIQQB", result, end)
                end += 22
                if message:
                    size, = unpack_from("<I", result, end)
                    result[end + 4:end + 4 + size].decode()
                    end += 4 + size
                    counts["with message"] += 1
                if (code > 6 or message > 1 or used > len(s.data) or written > s.cap or end > len(result)
                        or (code != 3 and dict_id != 0)):
                    raise ValueError(("bad transcript", i, step, code, used, written, s.cap))
                if s.op == 4:
                    if step == 0:
                        if code not in (0, 1) or used > s.split or written > s.seed:
                            raise ValueError(("bad first step", i, code, used, written))
                        first = used, written
                    elif used < first[0] or written < first[1]:
                        raise ValueError(("decreasing stream counts", i))
                counts[["Ok", "BufError", "StreamEnd", "NeedDict", "StreamError", "DataError", "MemError"][code]] += 1
            output = result[end:end + s.cap]
            end += s.cap
            if s.dictionary is not None and (code, dict_id) != (3, s.dictionary):
                raise ValueError(("bad dictionary ID", i))
            if s.plain is None:
                if code == 2:
                    raise ValueError(("accepted bad stream", i, s.op, len(s.data), s.cap))
            elif (code, used, written, output[:written]) != (2, s.used, len(s.plain), s.plain):
                raise ValueError(("bad stream result", i, s.op, len(s.data), s.cap, code, used, written))
        ends.append(end)
    if end != len(result):
        raise ValueError("incomplete or trailing result")
    return counts, ends


def programs(tmp, code, control):
    args = compiler([release.REQUEST], ["zlib_rs"], expected=release.EXPECTED)
    for name, command in (("cargo", args),
                          ("control", args[:args.index("-L")] + release.control_args(args[0], control, tmp))):
        path = tmp / name
        subprocess.run([*command, "-", "-o", path], input=code, check=True)
        yield path


def machine(program):
    # Scope the check to Rattle's own text. The executable also contains
    # unrelated packed operations from the Rust runtime and the CRC leaf.
    names = ["zlib_rs::adler32::avx2::adler32_avx2", "zlib_rs::adler32::avx2::adler32_avx2_help"]
    assembly = "".join(subprocess.check_output(
        ["objdump", "-d", "-j", ".rattle.text", "--disassemble=" + n, program], text=True) for n in names)
    for op in (r"vmov\w+", r"vpaddd", r"vpmaddubsw", r"vpmaddwd"):
        if not re.search(r"\b(?:" + op + r")\s+[^\n]*%ymm", assembly):
            raise ValueError(("missing packed Adler instruction", op))
    print("packed Adler byte and halfword multiply-adds present", flush=True)


def execute(program, samples, root, reference=None, ends=None):
    requests = b"".join(s.request() for s in samples)
    for _ in range(2):
        with tempfile.TemporaryDirectory(dir=root) as stage:
            inputs = Path(stage, "requests.bin")
            inputs.write_bytes(requests)
            proc = subprocess.run([program], cwd=stage, capture_output=True, timeout=90)
            if proc.returncode or proc.stdout or proc.stderr or inputs.read_bytes() != requests:
                raise ValueError((program, proc.returncode, proc.stdout[:300], proc.stderr[:600]))
            outputs = Path(stage, "answers.bin").read_bytes()
            if reference is None:
                counts, ends = validate(samples, outputs)
                print(dict(counts), flush=True)
                reference = outputs
            if outputs != reference:
                pos = next((i for i, (a, b) in enumerate(zip(outputs, reference)) if a != b),
                           min(len(outputs), len(reference)))
                i = sum(p <= pos for p in ends)
                s = samples[min(i, len(samples) - 1)]
                raise ValueError((program, "case", i, s.op, len(s.data), s.align, s.cap, s.seed, s.split,
                                  "byte", pos - (ends[i - 1] if i else 0),
                                  outputs[pos:pos + 24].hex(), reference[pos:pos + 24].hex()))
    print(program.name, "twice", len(reference), sha256(reference).hexdigest(), flush=True)
    return reference, ends


def run(report):
    label, control = release.inputs(report)
    code = source()
    samples = [*checksums(), *streams()]
    print(label, "client", sha256(code).hexdigest(), "cases", len(samples),
          "input", sha256(b"".join(s.request() for s in samples)).hexdigest(), flush=True)
    with (tempfile.TemporaryDirectory() as work,
          tempfile.TemporaryDirectory(prefix="streams_", dir=WORKSPACE) as folder):
        tmp = Path(work)
        root = Path(folder)
        reference, ends = None, None
        for program in programs(tmp, code, control):
            reference, ends = execute(program, samples, tmp, reference, ends)
        (root / "source.rs").write_bytes(code)
        target = release.runtime(root, "streams", code, [label], [label])
        machine(target)
        execute(target, samples, tmp, reference, ends)
    if (label, control) != release.inputs(report) or code != source():
        raise ValueError("inputs changed during stream comparison")
    print("matched release checksums, counts, statuses, diagnostics and buffers, unproved executable")


if __name__ == "__main__":
    run(Path(sys.argv[1]))
