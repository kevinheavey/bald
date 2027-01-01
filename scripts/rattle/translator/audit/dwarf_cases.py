"""Wire cases for the independent ELF64 DWARF compression validator."""
from dataclasses import dataclass, replace
from random import Random
from struct import pack
import zlib

from ruzstd_cases import frame
from shard_cases import SHARD, flip, rle_frame

COMPRESSED = 0x800
INVALID = "invalid compression header or alignment"
BUDGET = "expanded DWARF exceeds input size"
BAD_DWARF = "invalid expanded DWARF section"
BAD_STREAM = {1: "invalid or incomplete zlib stream", 2: "invalid or incomplete zstd stream"}
INFO, LINE, STRINGS = b".debug_info", b".debug_line", b".debug_str"


def block(data):
    return pack("<I", len(data)) + data


def status(result, code=1):
    if isinstance(result, str):
        return bytes([code]) + block(result.encode())
    return pack("<BQ", 0, result)


@dataclass(frozen=True)
class Section:
    name: bytes
    data: bytes
    flags: int = 0
    align: int = 1
    stride: int = 0
    size: int | None = None
    kind: int = 1
    addr: int = 0
    link: int = 0
    info: int = 0

    def length(self):
        return self.size if self.size is not None else len(self.data)

    def request(self):
        return block(self.name) + block(self.data) + pack(
            "<I6QII", self.kind, self.flags, self.addr, 64, self.length(), self.align, self.stride, self.link, self.info)

    def after(self):
        return pack("<3Q", self.flags, self.length(), self.align) + block(self.data)


def sections(items):
    return pack("<I", len(items)) + b"".join(s.request() for s in items)


@dataclass(frozen=True)
class Object:
    sections: tuple[Section, ...] = ()
    symbols: tuple[tuple[bytes, int, int], ...] = ()
    relas: tuple[tuple[int, int, int, int, int], ...] = ()

    def request(self):
        return b"".join([
            sections(self.sections), pack("<I", len(self.symbols)),
            *(block(n) + pack("<IQ", s, v) for n, s, v in self.symbols),
            pack("<I", len(self.relas)), *(pack("<IQIIq", *r) for r in self.relas),
        ])


@dataclass(frozen=True)
class Case:
    name: str
    op: int
    codec: int
    args: bytes
    expected: bytes
    budget: int = 0
    alignment: int = 8
    stripped: bool = False
    # Only failed low-level decode requests leave arbitrary contents.
    # Check them against the original Rust implementation byte-for-byte.
    remainder: int = 0

    def request(self):
        return block(pack("<4BQ", self.op, self.codec, self.alignment, self.stripped, self.budget) + self.args)

    def validate(self, answer):
        if len(answer) != len(self.expected) + self.remainder or not answer.startswith(self.expected):
            at = next((i for i, (x, y) in enumerate(zip(answer, self.expected)) if x != y),
                      min(len(answer), len(self.expected)))
            raise ValueError((self.name, "wrong answer", at, answer[at:at+100], self.expected[at:at+100],
                              len(answer), len(self.expected) + self.remainder))


def wrap(section, codec, stream=None, align=8):
    if stream is None:
        stream = (zlib.compress if codec == 1 else frame)(section.data)
    data = pack("<QQQ", codec, section.length(), section.align) + stream
    return replace(section, data=data, flags=section.flags | COMPRESSED, align=align, size=None)


def expansion(name, codec, items, budget, result, after, stored, alignment=8):
    answer = (status(result) + b"".join(s.after() for s in after)
              + pack("<I", len(stored)) + b"".join(block(buf) for buf in stored))
    return Case(name, 0, codec, sections(items), answer, budget, alignment)


def decode(name, codec, wire, size, expected=None):
    answer = status(expected is not None) + pack("<I", size)
    if expected is not None and size != len(expected):
        raise ValueError(("incorrect plaintext length", name))
    return Case(name, 3, codec, block(wire), answer + (expected or b""), size,
                remainder=size if expected is None else 0)


def expand_cases():
    raw = Section(b".text", b"ordinary data", flags=6)
    plain = Section(INFO, b"abcde" * 1001, align=32)
    tail = Section(STRINGS, b"a\0bbb\0", flags=0x30, stride=1)
    budget = plain.length() + tail.length()
    for codec in (1, 2):
        for align in (1, 8):
            label = f"{codec}-{align}"
            first = wrap(plain, codec, align=align)
            last = wrap(tail, codec, align=align)
            parts = [first, raw, last]
            # An early error leaves preceding sizes and alignment updated
            # with flags and compressed slices intact. Phase two installs
            # the expanded bytes before checking is_debug.
            pending = replace(first, size=plain.length(), align=plain.align)
            yield expansion("no-" + label, codec, [raw], 0, 0, [raw], [], align)
            yield expansion("both-" + label, codec, parts, budget, 2, [plain, raw, tail], [plain.data, tail.data], align)
            yield expansion("limit-" + label, codec, parts, budget - 1, BUDGET,
                            [pending, raw, last], [plain.data], align)
            yield expansion("zero-limit-" + label, codec, parts, 0, BUDGET, parts, [], align)
            for tag, fault, reason in (
                ("bad-sum", replace(last, data=flip(last.data)), BAD_STREAM[codec]),
                ("truncated", replace(last, data=last.data[:-1]), BAD_STREAM[codec]),
                ("no-stream", replace(last, data=last.data[:24]), BAD_STREAM[codec]),
                ("old", replace(last, data=b"ZLIB"), "truncated compression header"),
                ("no-alignment", replace(last, align=0), INVALID),
                ("wrong-alignment", replace(last, align=9 - align), INVALID),
            ):
                yield expansion(f"{tag}-{label}", codec, [first, fault], budget, reason,
                                [pending, fault], [plain.data], align)
            for pos in range(24):
                s = replace(first, data=first.data[:pos])
                yield expansion(f"header-{label}-{pos}", codec, [s], budget, "truncated compression header", [s], [], align)
            for i, (mode, n, power, message) in enumerate([
                (codec + (1 << 32), 1, 4, INVALID), (3 - codec, 1, 4, INVALID),
                (codec, 0, 4, INVALID), (codec, 3, 0, INVALID), (codec, 1, 3, INVALID),
                (codec, (1 << 64) - 1, 8, BUDGET), (codec, 1 << 35, 8, BUDGET),
                (codec, plain.length() - 1, 8, BAD_STREAM[codec]),
                (codec, plain.length() + 1, 8, BAD_STREAM[codec]),
            ]):
                bad = replace(first, data=pack("<QQQ", mode, n, power) + first.data[24:])
                yield expansion(f"geometry-{label}-{i}", codec, [bad], budget, message, [bad], [], align)
            for i, changed in enumerate((
                dict(name=b".debug_bad"), dict(name=b".debug_\xff"), dict(kind=8), dict(addr=8), dict(info=1),
                dict(link=7), dict(stride=1), dict(flags=2), dict(flags=0x30, stride=1),
            )):
                invalid = replace(plain, **changed)
                bad = replace(first, name=invalid.name, flags=invalid.flags | COMPRESSED,
                              kind=invalid.kind, addr=invalid.addr, link=invalid.link, info=invalid.info,
                              stride=invalid.stride)
                pending_last = replace(last, size=len(tail.data), align=tail.align)
                yield expansion(f"metadata-{label}-{i}", codec, [bad, last], budget, BAD_DWARF,
                                [invalid, pending_last], [plain.data, tail.data], align)
            bad = replace(tail, data=b"not terminated")
            yield expansion("unterminated-" + label, codec, [wrap(bad, codec, align=align)], 200, BAD_DWARF,
                            [bad], [bad.data], align)


def prepare(name, output, objects, modes, *, result=0, alignment=8, stripped=False, inputs=None, unsupported=False):
    if inputs is None:
        # prepare() uses only the aggregate input file size as its budget.
        # Give each synthetic object real contribution bytes plus metadata.
        inputs = [bytes(128) + b"".join(s.data for s in obj.sections) for obj in objects]
    args = b"".join([
        block(bytes(modes)), Object(tuple(output)).request(),
        pack("<I", len(objects)), *(obj.request() for obj in objects), pack("<I", len(inputs)),
        *(block(data) for data in inputs),
    ])
    return Case(name, 2, next((c for c in reversed(modes) if c in (1, 2)), 1), args,
                status(result, 2 if unsupported else 1), alignment=alignment, stripped=stripped)


def prepare_cases():
    lhs = Section(INFO, b"alpha" * 99, align=4)
    rhs = Section(INFO, b"omega" * 187, align=8)
    a, b = Object((lhs,)), Object((rhs,))
    joined = replace(rhs, data=lhs.data + b"\0" + rhs.data)
    objects = [a, b]
    yield prepare("no-argument", [joined], objects, [], alignment=0)
    yield prepare("uncompressed", [joined], objects, [0])
    yield prepare("stripped", [], objects, [1], stripped=True)
    yield prepare("strip-debug", [], objects, [2, 3])
    yield prepare("retained", [joined], objects, [3], result="debug section retained after stripping")
    yield prepare("separate", [Section(b".gnu_debuglink", b"aux\0")], objects, [])
    yield prepare("last-option", [joined], objects, [1, 2, 4, 0])
    yield prepare("empty-output", [], objects, [0], result="missing DWARF section")
    yield prepare("empty-source", [Section(LINE, b"")], [Object((Section(LINE, b""),))], [2])
    yield prepare("empty-dropped", [], [Object((Section(LINE, b""),))], [1])
    yield prepare("unknown-dwarf", [Section(b".debug_nonexistent", b"7")], [], [1],
                  result='unexpected or duplicate DWARF section ".debug_nonexistent"')
    for codec in (1, 2):
        compressed = wrap(joined, codec)
        if compressed.length() >= joined.length():
            raise ValueError("fixture did not shrink")

        def check(label, result=0, output=None, sources=objects, modes=None, **options):
            return prepare(f"{label}-{codec}", [compressed] if output is None else output, sources,
                           [codec] if modes is None else modes, result=result, **options)

        yield check("combined")
        yield check("selected", modes=[3 - codec, codec, 4])
        yield check("other-driver", output=[wrap(joined, codec, align=1)], alignment=1)
        yield check("wrong-driver", INVALID, alignment=1)
        yield check("wrong-codec", INVALID, modes=[3 - codec])
        yield check("not-requested", "unexpected compressed DWARF", modes=[])
        yield check("requested-none", "unexpected compressed DWARF", modes=[codec, 0])
        yield check("missing", "missing requested DWARF compression", [joined])
        yield check("bad-checksum", BAD_STREAM[codec], [replace(compressed, data=flip(compressed.data))])
        yield check("wrong-geometry", "wrong DWARF section metadata", [wrap(replace(joined, align=16), codec)])
        yield check("wrong-aggregate", BUDGET, inputs=[bytes(len(lhs.data)), bytes(len(rhs.data))])
        yield check("exact-aggregate", inputs=[bytes(len(lhs.data) + 1), bytes(len(rhs.data))])
        yield check("duplicate", 'unexpected or duplicate DWARF section ".debug_info"', [compressed, compressed],
                    inputs=[bytes(joined.length() * 2)])
        for tag, data, reason in (
            ("gap", flip(joined.data, lhs.length()), "nonzero DWARF padding"),
            ("edit", flip(joined.data), "changed DWARF bytes"),
            ("trailing", joined.data + b"\0", "trailing DWARF bytes"),
            ("short", joined.data[:-1], "short DWARF contribution"),
            ("no-gap", lhs.data, "missing DWARF padding"),
        ):
            yield check(tag, reason, [wrap(replace(joined, data=data), codec)])
        tiny = Section(INFO, b"tiny")
        yield check("larger", "compressed DWARF did not shrink", [wrap(tiny, codec)], [Object((tiny,))])
        yield check("left", output=[tiny], sources=[Object((tiny,))])
        strings = Section(STRINGS, b"file/path.cc\0path.cc\0" * 99, flags=0x30, stride=1)
        merged = replace(strings, data=b"file/path.cc\0" * 42)
        yield check("suffix", 0, [wrap(merged, codec)], [Object((strings,))])
        wrong = wrap(replace(merged, data=b"path.cc\0" * 42), codec)
        yield check("lost-string", "wrong merged DWARF strings", [wrong], [Object((strings,))])
        yield check("relocated-strings", "relocated mergeable DWARF strings", [wrap(merged, codec)],
                    [Object((strings,), relas=((0, 0, 10, 0, 0),))], unsupported=True)

        # Check a relocated field in a compressed output against a symbol
        # in a different uncompressed contribution, with a signed addend.
        source = Section(LINE, b"index" + bytes(511), align=1)
        sym = ((b"label", 0, 14),)

        def pointed(target=lhs, kind=10, offset=5, index=0, addend=-3):
            return Object((target, source), sym, ((1, offset, kind, index, addend),))

        def pair(value, target=lhs, prefix=b"index"):
            payload = prefix + pack("<I", value) + source.data[9:]
            return [wrap(target, codec), wrap(replace(source, data=payload), codec)]

        yield check("field", 0, pair(11), [pointed()])
        yield check("wrong-offset", "wrong DWARF contribution offset", pair(10), [pointed()])
        yield check("field-prefix", "changed DWARF bytes before relocation", pair(11, prefix=b"Index"), [pointed()])
        yield check("bad-symbol", "invalid DWARF symbol", pair(11), [pointed(index=2)])
        yield check("bad-position", "invalid DWARF field", pair(0), [pointed(offset=len(source.data) - 2)])
        yield check("bad-addend", "DWARF target outside contribution", pair(11), [pointed(addend=-19)],
                    unsupported=True)
        yield check("bad-reloc", "DWARF relocation kind", pair(11), [pointed(kind=42)], unsupported=True)
        yield check("mapped-string", 0, pair(5, merged), [pointed(strings, addend=-1)])
        yield check("wrong-string", "DWARF relocation selects a different string", pair(0, merged),
                    [pointed(strings, addend=-1)])


def streams(frames):
    rng = Random(99179)
    for n in (1, 2, 31, 255, 256, 257, 4095, 4096, 65535, 65536, 131072, SHARD - 1, SHARD, SHARD + 22):
        plain = rng.randbytes(n)
        for codec, wire in ((1, zlib.compress(plain)), (2, frame(plain))):
            label = f"{codec}-{n}"
            if codec == 2 and (not frames.matches(wire, plain) or frames.matches(flip(wire), plain)):
                raise ValueError("incorrect checked Zstd input")
            yield decode("whole-" + label, codec, wire, n, plain)
            yield decode("short-" + label, codec, wire, n - 1)
            yield decode("oversize-" + label, codec, wire, n + 1)
            yield decode("joined-" + label, codec, wire + wire, n * 2, plain * 2 if codec == 2 else None)
            yield decode("second-bad-" + label, codec, wire + flip(wire), n * 2)
            yield decode("first-bad-" + label, codec, flip(wire) + wire, n * 2)
            yield decode("trailing-" + label, codec, wire + b"?", n)
            yield decode("bad-magic-" + label, codec, flip(wire, 0), n)
            for i in range(4):
                yield decode(f"corrupt-{label}-{i}", codec, flip(wire, -1 - i), n)
            for i in sorted({0, 1, 2, 4, 5, 6, len(wire) // 2, len(wire) - 4, len(wire) - 1}):
                yield decode(f"truncated-{label}-{i}", codec, wire[:i], n)
        single = frames.encode(plain)
        yield decode(f"single-{n}", 2, single, n, plain)
        yield decode(f"single-short-{n}", 2, single, n - 1)
    yield decode("empty-zlib", 1, zlib.compress(b""), 0, b"")
    yield decode("empty-zstd", 2, b"", 0, b"")
    yield decode("empty-frame", 2, frame(b""), 0)
    yield decode("zero-in-stream", 2, frame(b"ok") + frame(b"") + frame(b"more"), 6)
    yield decode("skippable", 2, pack("<II", 0x184d2a50, 0) + frame(b"a"), 1)
    yield decode("dictionary", 1, b"\x78\xbb\x00\x00\x00\x01" + zlib.compress(b"x")[2:], 1)
    for window in (0, 56, 103, 104, 105, 112, 255):
        plain = b"A" * 1023
        wire = rle_frame(len(plain), window)
        if window < 112 and not frames.matches(wire, plain):
            raise ValueError("invalid RLE control")
        yield decode(f"window-{window}", 2, wire, len(plain), plain if window <= 104 else None)
    for width in (0, 1, 2, 3):
        for index, dictionary in enumerate((0, 1, 2, 4)):
            # Single-segment content length follows the optional dictionary.
            # The 16-bit form has an implicit +256. Values are compared with
            # the remaining output capacity before the decoder is constructed.
            descriptor = (width << 6) | 0x20 | index
            head = bytes.fromhex("28b52ffd") + bytes([descriptor]) + bytes(dictionary)
            for n in range(1 << width):
                yield decode(f"descriptor-{width}-{index}-{n}", 2, head + bytes(n), 32)
            yield decode(f"claim-{width}-{index}", 2, head + b"\xff" * (1 << width), 32)


def shrink_cases():
    random = Random(3001)
    for codec in (1, 2):
        for n in (0, 1, 23, 24, 25, 29, 30, 31, 32, 128, 4096, SHARD - 1, SHARD, SHARD + 1, 2 * SHARD + 4373):
            for label, data, expected in (("entropy", random.randbytes(n), False), ("repeated", bytes(n), n >= 128)):
                yield Case(f"{label}-{codec}-{n}", 1, codec, block(data), status(expected))
        first = random.randbytes(SHARD)
        second = b"\xde\xad\xbe\xef" * (SHARD // 4)
        for index, data in enumerate((first + second, second + first, first * 2, first + second[:1])):
            yield Case(f"independent-{codec}-{index}", 1, codec, block(data), status(index < 2))


def upstream_cases(frames):
    """Exercise the validator's stream policy on actual checksummed corpus frames."""
    import ruzstd_inputs
    files = sorted((ruzstd_inputs.checked() / "decodecorpus_files").glob("*.zst"))
    if len(files) != 101:
        raise ValueError("unexpected corpus")
    for path in files:
        block = path.read_bytes()
        data = path.with_suffix("").read_bytes()
        if (not block[4] & 4 or not frames.matches(block, data) or frames.matches(flip(block), data)
                or not block[4] & 32 and block[5] > 104):
            raise ValueError(("unexpected independent frame", path.name))
        # Three upstream frames decode to zero bytes. The streaming
        # validator requires each member to make positive progress.
        label = path.stem
        yield decode(f"corpus-{label}", 2, block, len(data), data or None)
        yield decode(f"sum-{label}", 2, flip(block), len(data))
        yield decode(f"cut-{label}", 2, block[:-1], len(data))
        yield decode(f"twice-{label}", 2, block + block, 2 * len(data), 2 * data or None)
        yield decode(f"joined-{label}", 2, block + flip(block), 2 * len(data))


def paired(encoder, work, frames):
    """One physical ELF64 payload per pair, with each consumer's own policy."""
    import shard_cases as sc
    n = sc.MINIMUM + 9389
    raw = sc.sample(n)
    section = Section(INFO, raw, align=8)
    inputs = [Object((section,))]
    member, stored, pieces = sc.encoded(encoder, work, raw, frames)
    zstd = b"".join(pieces)
    split = n // 2
    pair = zlib.compress(raw[:split]) + zlib.compress(raw[split:])
    if frames.matches(flip(zstd), raw):
        raise ValueError("invalid Zstd trailer accepted by oracle")
    for name, codec, wire, decision, lld, jobs in (
        ("member", 1, member, 0, True, "complete"),
        ("stored", 1, stored, "compressed DWARF did not shrink", True, "complete"),
        ("trailer", 1, flip(member), BAD_STREAM[1], True, "complete"),
        ("concatenated", 1, pair, BAD_STREAM[1], False, "none"),
        ("one-excess-byte", 1, zlib.compress(raw) + b"!", BAD_STREAM[1], True, "none"),
        ("frames", 2, zstd, 0, True, "complete"),
        ("last-checksum", 2, flip(zstd), BAD_STREAM[2], True, "complete"),
        ("first-checksum", 2, flip(pieces[0]) + b"".join(pieces[1:]), BAD_STREAM[2], True, "complete"),
    ):
        payload = wrap(section, codec, wire)
        failed = name == "trailer"
        linker = sc.Case("input-" + name, 13, codec, n, payload.data, b"" if failed else raw,
                         code=sc.OWNED if failed else 0, message="zlib: Adler32 checksum mismatch" if failed else "",
                         first=0 if failed else section.align, flags=sc.MODERN | int(lld), jobs=jobs)
        validator = prepare("validate-" + name, [payload], inputs, [codec], result=decision)
        if linker.wire != payload.data or payload.data not in validator.args:
            raise ValueError("mismatched compressed target")
        yield linker, validator
