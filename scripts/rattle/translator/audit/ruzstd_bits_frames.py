"""Trace real forward and reverse bit reads in FSE tables and Zstd sequence fields."""
from collections import Counter
import random
import re
import subprocess

from codec_verdict import compare
from miniz_trace import observe
from ruzstd_cases import SHARD, frame, requests, validate
from ruzstd_steps import Oracle

FORWARD = "ruzstd::bit_io::bit_reader::impl-BitReader-s::get_bits"
REFILL = "ruzstd::bit_io::bit_reader_reverse::impl-BitReaderReversed-s::refill"
SEQUENCES = "ruzstd::decoding::sequence_section_decoder::decode_sequences"
RUNS = SEQUENCES + "_with_rle"
TARGETS = {
    "fse": "ruzstd::fse::fse_decoder::impl-FSETable::build_decoder",
    "weights": "ruzstd::huff0::huff0_decoder::impl-HuffmanTable::build_decoder",
    "literal": "ruzstd::decoding::literals_section_decoder::decode_literals",
    "sequence": SEQUENCES,
    "execute": "ruzstd::decoding::sequence_execution::execute_sequences",
}


def block(header):
    return header.to_bytes(3, "little")


def finish(prefix, payload, plain):
    oracle = Oracle()
    wire = prefix + block(len(payload) << 3 | 5) + payload + oracle.checksum(plain, len(plain)).to_bytes(4, "little")
    if not oracle.matches(wire, plain):
        raise ValueError("libzstd rejected the reference stream")
    return 0, len(plain), wire, 1, plain


def long_match(width):
    """A 26-bit offset plus a 16-bit match length and 14/15-bit literal length.

    The long reference lands inside a raw block with nonconstant bytes.
    RLE blocks supply the rest of the history. Both final sequences fit in
    128 KiB and use the same offset and match length.
    """
    if width not in (56, 57):
        raise ValueError(width)
    size, window = 1 << 17, 1 << 26
    first = random.Random(126).randbytes(size)
    runs = window // size - 1
    head = SHARD[:-1] + b"\x80" + block(size << 3) + first + (block(size << 3 | 2) + b"\xa7") * runs
    bits = width - 26 - 16
    literals = (1 << bits) + 123
    length = 65539 + 567
    offset = window + 6980 - 3
    start = window + literals - offset
    if not (0 < start < start + length < size and literals + length <= size):
        raise ValueError("sequence outside its history")
    plain = first + b"\xa7" * (size * runs) + b"\xd7" * literals + first[start:start + length]
    # One terminal marker and the three additional fields, high bits first.
    fields = (((1 << 26 | 6980) << 16 | 567) << bits) | 123
    codes = bytes((1, 0x54, 19 + bits, 26, 52))
    payload = block(literals << 4 | 13) + b"\xd7" + codes + fields.to_bytes(8, "little")
    return finish(head, payload, plain)


def short():
    # One raw byte followed by a length-three repeat at distance one.
    return finish(SHARD, b"\x08A\1\x54\x01\0\0\1", b"AAAA")


def compact():
    rng = random.Random(91)
    for alphabet, size in ((32, 1064), (8, 4096)):
        data = bytes(rng.randrange(alphabet) for _ in range(size))
        yield 0, size, frame(data), 1, data
    yield short()
    op, n, wire, _, plain = short()
    yield op, n, wire[:-1] + bytes([wire[-1] ^ 1]), 2, plain
    for change in (0, 2, 128):
        yield op, n, wire[:-5] + bytes([change]) + wire[-4:], 3, b""
    for nbytes in (4, 5, 8):
        yield op, n, wire[:-nbytes], 3, b""


def listing(app, symbol):
    return subprocess.check_output(["objdump", "-d", "--no-show-raw-insn", "--disassemble=" + symbol,
                                    app], text=True)


def split(app):
    """Find the unsigned comparison and both successors of the inlined get_bits_triple."""
    body = listing(app, RUNS)
    base, = re.findall(r"^([0-9a-f]+) <" + re.escape(RUNS) + r">:", body, re.M)
    (probe, width, packed, fallback), = re.findall(
        r"^\s*([a-f0-9]+):\s+cmp\s+\$0x38,%(\w+)\s*\n\s*[a-f0-9]+:\s+jbe\s+([a-f0-9]+) [^\n]*\n"
        r"\s*([a-f0-9]+):", body, re.M)
    offsets = dict(zip(("width", "packed", "split"),
                       (int(x, 16) - int(base, 16) for x in (probe, packed, fallback)), strict=True))
    if len(set(offsets.values())) != 3 or min(offsets.values()) <= 0:
        raise ValueError("review three-field dispatch")
    return width, offsets


def dispatch(work, app, gdb, item, width):
    reg, offsets = split(app)
    points = {key: (RUNS, ["(unsigned char)$" + reg] if key == "width" else []) for key in offsets}
    hits, response = observe(work, app, gdb, requests([item]), points, offsets=offsets)
    validate([item], response)
    if hits != [f"width {width}", "packed" if width <= 56 else "split"]:
        raise ValueError(("different three-field path", width, hits))
    print("observed sequence", hits, flush=True)


def forward_counts(hits, sites):
    """Classify direct reads, including repeated bits after a one-bit return.

    Short constant reads can inline. Count only rewinds between adjacent
    observed calls in a table. A gap may include a zero-probability run.
    """
    if len(sites) != 2:
        raise ValueError(("review FSE bit calls", sites))
    count = Counter()
    end = None
    for hit in hits:
        if not hit.startswith("forward "):
            continue
        width, pos, caller = map(int, hit.split()[1:])
        if caller not in sites:
            count["other"] += 1
            continue
        if not pos:
            if width != 4:
                raise ValueError(("wrong accuracy log width", hit))
            count["tables"] += 1
        elif end is None or not 2 <= width <= 10 or pos < end - 1:
            raise ValueError(("invalid FSE field", end, hit))
        elif pos == end - 1:
            count["rewinds"] += 1
        count["fields"] += 1
        end = pos + width
    if not count["rewinds"]:
        raise ValueError(("missing one-bit return", count))
    return count


def trace(work, app, gdb, items):
    # Match real return addresses to instructions immediately after
    # direct call sites. Subtract the same symbol to allow PIE relocation.
    anchor = TARGETS["execute"]
    dump = listing(app, anchor)
    base, = re.findall(r"^([0-9a-f]+) <" + re.escape(anchor) + r">:", dump, re.M)

    def offsets(symbol, target):
        sites = re.findall(r"\bcall\s+[0-9a-f]+ <" + re.escape(target) + r">\n\s*([a-f0-9]+):", listing(app, symbol))
        return {(int(site, 16) - int(base, 16)) % (1 << 64) for site in sites}

    callers = {site: name for name, symbol in TARGETS.items() for site in offsets(symbol, REFILL)}
    reader = offsets(TARGETS["fse"], FORWARD)
    relative = f"*(unsigned long*)$rsp - (unsigned long)'{anchor}'"
    points = {name: (symbol, []) for name, symbol in TARGETS.items()}
    points["refill"] = (REFILL, [relative])
    points["forward"] = (FORWARD, ["$rsi", "*(unsigned long*)$rdi", relative])
    hits, response = observe(work, app, gdb, requests(items), points)
    validate(items, response)
    count = Counter(h.split()[0] for h in hits)
    refills = Counter(callers[int(h.split()[1])] for h in hits if h.startswith("refill "))
    if not set(TARGETS) <= count.keys() or set(refills) != {"literal", "weights", "sequence"}:
        raise ValueError(("missing live Zstd path", count, refills))
    reads = forward_counts(hits, reader)
    if reads["tables"] != count["fse"]:
        raise ValueError(("missing table header", reads, count))
    print("observed forward calls", dict(reads), flush=True)
    print("observed decoder calls", dict(count), "refill callers", dict(refills), flush=True)


def exercise(work, programs, gdb):
    items = list(compact())
    compare(programs, "entropy", requests(items), lambda out: validate(items, out), len(items))
    if gdb:
        trace(work, programs["strict"], gdb, items[:2])
        dispatch(work, programs["strict"], gdb, items[2], 0)
    for width in (56, 57):
        item = long_match(width)
        compare(programs, "sequence_" + str(width), requests([item]), lambda out: validate([item], out), 1)
        if gdb:
            dispatch(work, programs["strict"], gdb, item, width)
        del item
