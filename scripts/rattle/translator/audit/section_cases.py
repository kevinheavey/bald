"""Object-level policies, lazy reads, context chains and nested parallelism."""
from dataclasses import dataclass, replace
from struct import Struct, pack
import zlib

from shard_cases import Case, SHARD, MINIMUM, encoded, flip, sample

HEADER = Struct("<IIQQQQIIQQ")
ALLOC, COMPRESSED = 2, 0x800
DEFER, OVERLAP, REWRITE, EXPAND = 4, 8, 16, 32
LIMIT = 128 << 20
BAD = "invalid or truncated zlib stream"


@dataclass(frozen=True)
class Section:
    name: bytes
    data: bytes = b""
    kind: int = 1
    flags: int = 0
    align: int = 1
    name_offset: int | None = None
    data_offset: int | None = None
    span: int | None = None
    # Explicit expected outcome for this index, independent of the parser.
    expect: bytes | str | None = None
    logical: int = 0
    alignment: int = 1
    pending: bool = False


@dataclass(frozen=True)
class Object(Case):
    groups: tuple[tuple[int, int], ...] = ()
    initialized: int = 0
    visits: int = 0
    kept: int = 0
    pieces: int = 0
    total: int = 0

    def trace(self, record):
        *lines, outer, nested = record.splitlines()
        bounds = tuple(tuple(map(int, line.split())) for line in lines)
        if bounds != self.groups:
            raise ValueError((self.name, "section boundaries", bounds, self.groups))
        mask, peak, visits, index_sum, kept, initial = map(int, outer.split())
        inner, active, pieces, total, done = map(int, nested.split())
        if (visits, index_sum, kept, initial, pieces, total, done) != (
                self.visits, self.visits * (self.visits - 1) // 2, self.kept, self.initialized,
                self.pieces, self.total, self.pieces):
            raise ValueError((self.name, "section and shard counts", record, self.visits, self.kept, self.initialized))
        for workers, depth, calls in ((mask, peak, visits), (inner, active, pieces)):
            if (workers < 0 or workers >> self.threads or workers.bit_count() > calls
                    or (not calls and depth) or (calls and not 0 < depth <= calls)
                    or bool(calls) != bool(workers)):
                raise ValueError((self.name, "section workers", record))
        # A nested job can run another job on the same worker during a
        # join. Count only distinct workers when reporting concurrency.
        return min(peak, mask.bit_count())


def modern(name, plain, *, wire=None, codec=1, align=8, elf32=False, pending=False):
    wire = zlib.compress(plain) if wire is None else wire
    header = pack("<III" if elf32 else "<QQQ", codec, len(plain), align)
    return Section(name, header + wire, flags=COMPRESSED, expect=plain, logical=len(plain),
                   alignment=max(1, align), pending=pending)


def legacy(name, data, *, align=16, pending=False):
    raw = b"ZLIB" + len(data).to_bytes(8, "big") + zlib.compress(data)
    return Section(name, raw, align=align, expect=data, logical=len(data), alignment=max(1, align), pending=pending)


def entries(sections):
    results = bytearray()
    deferred, failed = [], []
    for i, s in enumerate(sections):
        if s.expect is None:
            results.append(0)
            continue
        if s.pending:
            deferred.append(i)
        if isinstance(s.expect, str):
            if not s.pending:
                raise ValueError("only a deferred read can be an error in a returned map")
            failed.append(i)
            message = s.expect.encode()
            results.extend(pack("<BQQQ", 3, s.logical, s.alignment, len(message)) + message)
        else:
            if len(s.expect) != s.logical:
                raise ValueError("wrong expected section length")
            results.extend(pack("<BQQ", 2 if s.pending else 1, s.logical, s.alignment) + s.expect)
    for values in (deferred, failed):
        results.extend(pack("<I", len(values)))
        for i in values:
            results.extend(pack("<I", i))
    return bytes(results)


def object_case(label, sections, *, flags=REWRITE, length=0, threads=4, error="", initialized=None, inner=()):
    table, names, payload = bytearray(), bytearray(), bytearray()
    large = []
    results = 0
    for index, section in enumerate(sections):
        name = len(names) if section.name_offset is None else section.name_offset
        start = len(payload) if section.data_offset is None else section.data_offset
        size = len(section.data) if section.span is None else section.span
        table.extend(HEADER.pack(name, section.kind, section.flags, 0, start, size, 0, 0, section.align, 0))
        if section.flags & COMPRESSED and size >= SHARD:
            large.append(index)
        names.extend(section.name + b"\0")
        payload.extend(section.data)
        results += section.expect is not None
    length = max(length, len(payload))
    enabled = bool(flags & REWRITE)
    grouped = enabled and length >= 2 << 20 and threads > 1 and len(large) >= 2
    boundaries = [0, *large[1:], len(sections)]
    groups = tuple(zip(boundaries, boundaries[1:])) if grouped else ()
    returned = enabled and results and not error
    if initialized is None:
        initialized = sum(s.pending for s in sections) if returned else 0
    # Count entries with immediate errors as selected, even on failure.
    return Object(label, 17, 0, length, bytes(table + names + payload), entries(sections) if returned else b"",
                  6 if error else 0, error,
                  error.count("\n") + 1 if error else len(sections) if returned else 0, results if returned else 0,
                  flags=flags, offset=len(names), span=len(sections), threads=threads,
                  jobs="groups" if grouped else "none", groups=groups, initialized=initialized,
                  visits=len(sections) if grouped else 0, kept=results if grouped else 0,
                  pieces=sum((n + SHARD - 1) // SHARD for n in inner), total=sum(inner))


def context(name, cause):
    return f"member.o: cannot decompress section {name}\n{cause}"


def policies(frames):
    data = sample(5553)
    plain = Section(b".text", data)
    info = modern(b".debug_info", data, align=0)
    tail = legacy(b".zdebug_line", b"legacy", align=32)
    ignored = [plain, Section(b".zdebug_raw", b"LIB?!"), Section(b".zdebug_empty")]
    yield object_case("no-sections", [])
    yield object_case("no-rewrites", [info, tail, *ignored], flags=DEFER)
    yield object_case("nothing-to-change", ignored)
    stabs = [Section(b".stab", b"1234", align=128, expect=b"1234", logical=4, alignment=4),
             Section(b".stabstr", b"n\0", align=128, expect=b"n\0", logical=2),
             Section(b".stabxxx", b"1234"), Section(b".stabstr2", b"tag")]
    yield object_case("raw-stabs", stabs)
    yield object_case("wrapped-stabs", [replace(info, name=b".stab"), replace(info, name=b".stabstr")])
    for e32 in (False, True):
        for defer in (False, True):
            for lld in (False, True):
                eager = modern(b".debug_info", data, elf32=e32)
                lazy = replace(eager, pending=defer)
                other = modern(b".debug_str", data[::-1], codec=2, wire=frames.encode(data[::-1]),
                               elf32=e32, pending=defer)
                sections = [
                    *ignored, lazy, *stabs, replace(tail, pending=defer), other,
                    replace(eager, name=b".debug", pending=defer),
                    replace(eager, name=b".debugger", pending=defer),
                    replace(eager, name=b".zdebug_", pending=defer),
                    replace(eager, flags=ALLOC | COMPRESSED), replace(eager, kind=7),
                    replace(eager, name=b".line"), replace(eager, name_offset=0xffff_ffff),
                    modern(b".debug_empty", b"", elf32=e32, pending=defer),
                ]
                flags = REWRITE | int(lld) | (int(e32) << 1) | (DEFER if defer else 0)
                yield object_case(f"views-{flags}", sections, flags=flags)
    for n in (1, 4):
        fault = replace(info, data=flip(info.data), expect=BAD, pending=True)
        zstd = replace(modern(b".debug_str", data, wire=b"", codec=2), expect="missing zstd frame", pending=True)
        # Many keys force rehashing. At first read each bad entry becomes
        # a cached error and stays on the sorted deferred list.
        sections = [replace(info, pending=True), fault, plain, zstd] * 11
        yield object_case(f"shared-errors-{n}", sections, flags=REWRITE | DEFER, threads=n)
        yield object_case(f"eager-errors-{n}", sections, error=context(".debug_info", BAD), threads=n)
    pair = zlib.compress(data) + zlib.compress(data)
    doubled = modern(b".debug_info", data * 2, wire=pair, pending=True)
    yield object_case("delayed-members-bfd", [doubled], flags=REWRITE | DEFER)
    mismatch = f"decompressed size {len(data)} does not match header's {2 * len(data)}"
    yield object_case("delayed-members-lld", [replace(doubled, expect=mismatch)], flags=REWRITE | DEFER | 1)
    yield object_case("delayed-legacy-raw", [replace(tail, name=b".debug_line", expect=None), Section(b".zdebug_no", b"ZLI")])


def errors():
    plain = sample(512)
    section = modern(b".debug_info", plain)
    for policy in (0, DEFER):
        for tag, bad, message in (
            ("header", replace(section, data=section.data[:23]), "truncated compression header"),
            ("type", modern(section.name, plain, codec=77), "unknown compression type 77"),
            ("align", modern(section.name, plain, align=3), "invalid decompressed section alignment 3"),
            ("align-wide", modern(section.name, plain, align=1 << 32), "invalid decompressed section alignment 4294967296"),
            ("nobits", replace(section, kind=8), "NOBITS sections cannot be compressed"),
            ("legacy", Section(b".zdebug_old", b"ZLIB"), "legacy .zdebug section without ZLIB header"),
            ("huge", replace(section, data=pack("<QQQ", 1, 1 << 31, 1)), "implausible decompressed size"),
            ("zstd-huge", replace(section, data=pack("<QQQ", 2, (1 << 32) + 1, 1)), "implausible decompressed size 4294967297"),
        ):
            yield object_case(f"{tag}-{policy}", [bad], flags=REWRITE | policy,
                              error=context(bad.name.decode(), message))
        for i, name in enumerate((b".zdebug_", b".stab", b".debug_str")):
            bad = Section(name, data_offset=(1 << 64) - 1, span=22, flags=COMPRESSED if i == 2 else 0)
            yield object_case(f"outside-{policy}-{i}", [section, bad], flags=REWRITE | policy,
                              error="member.o: section 1 data out of bounds")
        bad = replace(section, name=b".debug_\xff\xf1", data=b"")
        yield object_case(f"utf8-{policy}", [bad], flags=REWRITE | policy,
                          error=context(".debug_\ufffd\ufffd", "truncated compression header"))
        yield object_case(f"no-name-{policy}", [replace(bad, name_offset=0xffff_ffff)], flags=REWRITE | policy,
                          error=context("", "truncated compression header"))
    empty = replace(section, data=pack("<QQQ", 1, (1 << 32) + 1, 1))
    yield object_case("lld-huge-header", [empty], flags=REWRITE | DEFER | 1,
                      error=context(".debug_info", "implausible decompressed size 4294967297"))
    for label, bad in (("alloc", replace(section, flags=COMPRESSED | ALLOC)),
                       ("other-type", replace(section, kind=7)),
                       ("not-debug", replace(section, name=b".line"))):
        yield object_case(label, [replace(bad, data=flip(bad.data))], flags=REWRITE | DEFER,
                          error=context(bad.name.decode(), BAD))


def grouped(encoder, work, frames):
    raw = sample(401237)
    info = modern(b".debug_info", raw, align=16)
    line = modern(b".debug_line", raw[::-1], wire=frames.encode(raw[::-1]), codec=2)
    if min(len(info.data), len(line.data)) < SHARD:
        raise ValueError("expected two large inputs")
    plain = Section(b".text")
    small = modern(b".debug_small", raw[:120])
    first = replace(info, data=flip(info.data))
    second = replace(line, data=pack("<QQQ", 22, len(raw), 8) + line.data[24:])
    for threads in (1, 2, 4):
        for delta in (-1, 0, 1):
            mix = [plain, info, plain, small, line, info, plain]
            extent = (2 << 20) + delta
            if sum(len(s.data) for s in mix) > extent:
                raise ValueError("expected padded object")
            yield object_case(f"groups-{threads}-{delta}", mix, threads=threads, length=extent)
        for i, items in enumerate(([first, second], [second, first])):
            problem = context(".debug_info", BAD) if i == 0 else context(".debug_line", "unknown compression type 22")
            yield object_case(f"error-order-{threads}-{i}", [plain, *items, small, plain], threads=threads,
                              length=2 << 20, error=problem)
    for change in (-1, 0, 1):
        # Padding *inside* the compressed section is accepted by the
        # single-member reader. Select at the exact on-disk threshold.
        mid = replace(small, data=small.data.ljust(SHARD + change, b"x"))
        yield object_case(f"large-threshold-{change}", [plain, info, mid, plain], length=2 << 20)
    yield object_case("only-one-group", [plain, info, small], length=2 << 20)
    yield object_case("many-groups", [plain, small, info, line] * 6, threads=4)
    yield object_case("deferred-groups", [replace(s, pending=True) for s in [small, info, line] * 4],
                      flags=REWRITE | DEFER)
    data = sample(MINIMUM + 9389)
    z, _, parts = encoded(encoder, work, data, frames)
    left = modern(b".debug_main", data, wire=z)
    right = modern(b".debug_extra", data, wire=b"".join(parts), codec=2)
    for n in (1, 2, 4):
        inner = (len(data),) * ((n >= 2) + (n >= 4))
        yield object_case(f"nested-{n}", [plain, left, small, right], threads=n, inner=inner)
    yield object_case("inner-checksum", [replace(left, data=flip(left.data)), right],
                      error=context(".debug_main", BAD), inner=(len(data), len(data)))
    yield object_case("nested-delayed", [replace(s, pending=True) for s in (left, right)], flags=REWRITE | DEFER)


def overlap(frames):
    """Exercise the real expansion, pool, object, section and stream gates."""
    enabled = REWRITE | EXPAND | OVERLAP
    size = 8 << 20
    data = sample(size)
    info = modern(b".debug_info", data, pending=True)
    if info.data[24:26] == b"\x78\x01" or len(info.data) - 24 < size // 8:
        raise ValueError("unsuitable zlib overlap fixture")
    zstd = modern(b".debug_str", data, codec=2, wire=frames.encode(data), pending=True)
    if zstd.data[24:30] == bytes.fromhex("28 b5 2f fd 04 38") or len(zstd.data) - 24 < size // 16:
        raise ValueError("unsuitable Zstd overlap fixture")
    for label, section, policy, workers, length, delayed in (
        ("boundary", info, enabled, 4, LIMIT, True),
        ("zstd", zstd, enabled, 4, LIMIT, True),
        ("small-object", info, enabled, 4, LIMIT - 1, False),
        ("after-expansion", info, REWRITE | OVERLAP, 4, LIMIT, False),
        ("no-permission", info, REWRITE | EXPAND, 4, LIMIT, False),
        ("small-pool", info, enabled, 3, LIMIT, False),
        ("other-name", replace(info, name=b".debug"), enabled, 4, LIMIT, False),
        ("small-stream", modern(info.name, data[:-1]), enabled, 4, LIMIT, False),
        ("legacy", legacy(b".zdebug_info", data), enabled, 4, LIMIT, False),
        ("ratio", modern(info.name, bytes(size)), enabled, 4, LIMIT, False),
        ("header", modern(info.name, data, wire=zlib.compress(data, 1)), enabled, 4, LIMIT, False),
    ):
        yield object_case("overlap-" + label, [replace(section, pending=delayed)],
                          flags=policy, threads=workers, length=length)
    first = replace(info, data=flip(info.data), expect=BAD)
    other = replace(first, name=b".debug_line")
    late = modern(b".bad", b"x", codec=71)
    earlier_error = context(".debug_info", BAD)
    later_error = context(".bad", "unknown compression type 71")
    # With overlap enabled the parser must validate earlier deferred
    # streams *before* propagating a later eager error.
    for label, items, policy, initial, error in (
        ("first", [first, late], enabled, 1, earlier_error),
        ("multiple", [first, other, late], enabled, 1, earlier_error),
        ("valid-first", [zstd, first, late], enabled, 2, earlier_error),
        ("valid", [info, late], enabled, 1, later_error),
        ("eager", [late, first], enabled, 0, later_error),
        ("stripped", [first, late], REWRITE | DEFER, 0, later_error),
        ("both", [first, late], enabled | DEFER, 1, earlier_error),
    ):
        yield object_case("validation-" + label, items, flags=policy, length=LIMIT, initialized=initial, error=error)
