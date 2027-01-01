"""Arithmetic behind four real users of the disjoint-write interface.

Run via write_invariants.py. These obligations concern successful inputs
and the stated 64-bit target. They model neither Rust memory nor the
parallel scheduler. Each caller still needs to supply valid disjoint
sources, and keep the buffers alive through the join.
"""
from hashlib import sha256
from pathlib import Path

from z3 import And, BitVec, If, Ints, LShR, Not, Or, ULT, URem

ROOT = Path(__file__).resolve().parents[4] / "crates"
SOURCES = {
    "bald-pdb-index/src/index.rs": "596baf812c868d8cf807f8900610303cc1510044c3ae40d547339da50d8c106d",
    "bald-hash-slots/src/bytes.rs": "9fb7935a28c30f11e7e84a73fabd16a3caeaab55375b1276e073b52ed0938f5c",
    "bald-output-digest/src/lib.rs": "2a7e0e4ffaab18359e35a92a4d4f1771d6bc8196fb7a78aa2c8d69d84b227af2",
    "bald-veneer-bins/src/lib.rs": "454fe8333b1131d7018520338a3393f7876aa3a8d51d9b5c7d5fc8cf013f573c",
    "bald-pdb-msf-write/src/write.rs": "69a0062a8c1027d15084d35cb0bbaea959911d071101c5ca43259285c1253c78",
    "bald-output-strtab/src/lib.rs": "88b99ba8aa2ae77d35ddb011d50fe60408e4f9a9ee5b06e64b9ef2bd63ba6ff4",
}


def smaller(a, b):
    return If(a < b, a, b)


def larger(a, b):
    return If(a > b, a, b)


def histogram(check, maximum):
    # Bins::new first prefixes bins and then chunks inside each bin.
    # Within each chunk, matching calls advance that chunk's cursor once.
    base, before, count, after, end, kept, i, j = Ints("base before count after end kept i j")
    domain = [0 <= base, 0 <= before, 0 <= count, 0 <= after, end <= kept, kept <= maximum,
              end == base + before + count + after]
    first = base + before
    top = first + count
    check("bin cursor in its initialized prefix", [*domain, 0 <= i, i < count],
          And(base <= first + i, first + i < end, first + i < kept))
    check("adjacent histograms disjoint and stable",
          [*domain, 0 <= i, i < count, 0 <= j, j < after], first + i < top + j)
    # Inductive union with the immediately preceding prefix, including
    # empty chunks. On completion append the next chunk at top.
    check("histogram coverage", domain, Or(And(base <= i, i < first), And(first <= i, i < top),
          And(top <= i, i < end)) == And(base <= i, i < end))
    check("restarting a cursor at its bin base", [*domain, 0 <= i, i < before, 0 <= j, j < count],
          base + i < base + j, counterexample=True)


def msf(check, maximum):
    # The small allocator advances one page. The bulk allocator emits
    # whole runs ending at or before the next FPM pair. Both start at 4
    # and pass their updated cursor on to the next stream or directory.
    cursor, left, index, total, available_bytes = Ints("cursor left index total available_bytes")
    first, limit, destination = Ints("first limit destination")
    page = BitVec("page", 32)
    max_page = (1 << 32) - 1
    widths = [512 << k for k in range(7)]
    check("MSF small allocator residue", [], And(*[URem(page, w) == page & (w - 1) for w in widths]))
    for width in widths:
        residue = cursor % width
        skip = If(Or(residue == 1, residue == 2), 3 - residue, 0)
        start = cursor + skip
        available = If(residue == 0, 1, width - (residue + skip) + 1)
        run = smaller(smaller(left, available), max_page - start)
        end = start + run
        domain = [4 <= cursor, cursor <= max_page, left > 0, left <= max_page, start <= max_page, run > 0]
        check(f"MSF {width} page run advances without reserved pages",
              [*domain, start <= index, index < end],
              And(cursor <= start, start < end, end <= max_page, 0 <= left - run, left - run < left,
                  index % width != 1, index % width != 2))
        # A job has at most 128 pages. A coalesced run has consecutive
        # physical pages. Its copy can finish partway through the last.
        bound = (available_bytes + width - 1) / width
        length = smaller(limit * width, available_bytes) - first * width
        check(f"MSF {width} coalesced range",
              [0 < available_bytes, available_bytes <= width * 128, 0 <= first, first < limit,
               limit <= bound, 4 <= destination, destination + limit - first <= total, total <= max_page],
              And(0 < length, length <= (limit - first) * width,
                  destination * width + length <= total * width, total * width <= maximum))
    check("MSF crossing a reserved gap", [4 <= cursor, cursor % 512 == 0, cursor + 2 < max_page],
          (cursor + 1) % 512 != 1, counterexample=True)


def strings(check, maximum):
    # The table is described by contiguous, ordered name units. Each
    # entry includes its own terminator, plus one initial zero at offset
    # zero. All interval endpoints are exclusive.
    chunk = 1 << 20
    offset, length, i = Ints("offset length i")
    end = offset + length
    first = (offset + chunk - 1) / chunk
    last = end / chunk
    head = smaller(first * chunk, end) - offset
    tail = larger(last * chunk, offset + head) - offset
    domain = [0 <= offset, 0 <= length, end <= maximum - chunk]
    check("strtab partition into head, whole chunks and tail", domain,
          And(0 <= head, head <= tail, tail <= length, tail - head == larger(0, last - first) * chunk))
    check("strtab staging alignment in file coordinates", [*domain, first <= i, i < last],
          And(offset + head + (i - first) * chunk == i * chunk, (i + 1) * chunk <= offset + tail))
    lo, cursor, hi, position, n, byte = Ints("lo cursor hi position n byte")
    next_pos = position + n + 1
    assumptions = [0 <= lo, lo <= cursor, cursor < hi, 0 <= position, n >= 0,
                   position <= cursor, cursor < next_pos, hi <= maximum, next_pos <= maximum]
    to = smaller(next_pos, hi)
    stop = smaller(to, position + n)
    copied = And(cursor <= byte, byte < stop)
    zero = And(to == next_pos, byte == next_pos - 1)
    check("strtab clipped name plus terminator", assumptions,
          And(cursor < to, to <= hi, Or(copied, zero) == And(cursor <= byte, byte < to), Not(And(copied, zero))))
    check("strtab copy reads the corresponding source range", [*assumptions, copied],
          And(0 <= byte - position, byte - position < n, 0 <= byte - lo, byte - lo < hi - lo))
    check("missing terminator", assumptions, copied == And(cursor <= byte, byte < to), counterexample=True)


def pdb(check, maximum):
    # The original function requires a bound that its API does not check.
    # The native batch and the separate check-count patch enforce it.
    # Assume Rayon enumerates disjoint chunks in order, each collected once.
    boundary = Path(__file__).with_name("prefetch") / "pdb.rs.in"
    if sha256(boundary.read_bytes()).hexdigest() != "82f30be09d3cabb67e4b37c4f2e873212bb15618ad770f6a32492b29283ed690":
        raise ValueError("review PDB candidate bound and slot width")
    empty = (1 << 32) - 1
    total, base, length, i, j, later = Ints("total base length i j later")
    chunk = [0 <= base, 0 <= i, i < length, base + length <= total]
    domain = [*chunk, total <= empty]
    pos = base + i
    check("PDB position fits u32 and excludes EMPTY", domain,
          And(pos < empty, pos % (1 << 32) == pos, pos < total))
    check("PDB oversized batch can reach EMPTY", [*chunk, total == empty + 1],
          pos != empty, counterexample=True)
    distinct = [*chunk, pos < later, later < total]
    separate_writes = pos % (1 << 32) != later % (1 << 32)
    check("PDB narrowing preserves disjoint output positions", [*distinct, total <= empty], separate_writes)
    check("PDB index wrap can alias different positions", [*distinct, total == empty + 2],
          separate_writes, counterexample=True)
    # Appending to a shard bucket preserves order within each chunk.
    # shard_order concatenates the buckets in increasing chunk order.
    check("PDB same chunk keeps order", [*domain, i < j, j < length], pos < base + j)
    check("PDB following chunk keeps order", [*domain, base + length <= later, 0 <= j, later + j < total],
          pos < later + j)
    h = BitVec("hash", 64)
    shard = URem(LShR(h, 40), 64)
    check("PDB one bucket per candidate", [], And(ULT(shard, 64), shard == (LShR(h, 40) & 63)))

    # For a nonempty shard, the rounded table size is at least the
    # requested size and at least 16. An empty slot survives every insert.
    count, placed, k = Ints("count placed k")
    request = count + count / 2
    sizes = [1 << power for power in range(4, 34)]
    table = sizes[-1]
    for size in reversed(sizes[:-1]):
        table = If(request <= size, size, table)
    walk = [0 <= placed, placed < count, count <= total, total <= empty, 0 <= k, k < count]
    check("PDB slot headroom and lookahead arithmetic", walk,
          And(request <= table, placed + 1 < table, table * 32 <= maximum // 2, k + 16 <= maximum))
    # For every admitted table width, the high bits select a valid home.
    product = BitVec("product", 64)
    check("PDB home and wrapping probe stay in the table", [], And(*[
        And(ULT(LShR(product, 64 - power), 1 << power),
            ((product + 1) & ((1 << power) - 1)) == URem(product + 1, 1 << power))
        for power in range(4, 34)
    ]))
    # For a power of two the mask implements the modulo above. A linear
    # probe visits every slot before repeating, even when it wraps.
    home, size, a, b = Ints("home size a b")
    steps = [16 <= size, size <= sizes[-1], 0 <= home, home < size, 0 <= a, a < b, b < size]

    def wrap(index):
        return If(index < size, index, index - size)

    check("PDB distinct probes before wraparound", steps, wrap(home + a) != wrap(home + b))
    check("PDB skipping a slot can miss an empty owner", [*steps, size == 16, home == 0],
          wrap(home + 2 * a) != wrap(home + 2 * b), counterexample=True)


def verify(check, maximum):
    for file, digest in SOURCES.items():
        if sha256((ROOT / file).read_bytes()).hexdigest() != digest:
            raise ValueError(f"review the interval proof against {file}")
    histogram(check, maximum)
    msf(check, maximum)
    strings(check, maximum)
    pdb(check, maximum)
