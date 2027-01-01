"""Big-endian compressed and legacy debug inputs for the copied BE64 planner."""
from dataclasses import replace
from struct import pack
import zlib

from be64_files import File, Header, PROFILE, PROPERTY, RELRO, VERSYM, compiled, full, make, partial
from deflate_cases import exact
from section_cases import BAD, COMPRESSED, DEFER, REWRITE, Section, context, legacy, object_case
import shard_activity
from shard_cases import Case, Frames, MINIMUM, SHARD, encoded, flip, sample
import shard_trace
import shards

DEBUG = b".debug_info"
# A valid program header makes the input ineligible for storage splicing.
LOAD = (1, 4, 0, 0x12340000, 0x12340000, 0, 0, 8)


def image(name, file, *, result=None, summary=False, threads=4):
    return Case(name, 23 if summary else 21, 0, len(file.data), file.data, full(file) if result is None else result,
                flags=0, threads=threads)


def view(name, file, values, *, flags=REWRITE, error="", threads=4):
    expected = []
    for i, h in enumerate(file.headers):
        value = values.get(i)
        if value is None:
            expected.append(Section(h.name, kind=h.kind, span=h.size, flags=h.flags))
            continue
        if isinstance(value, str) and not flags & DEFER:
            # An eager error rejects the whole map. Its header may be truncated.
            if not error:
                raise ValueError("expected an eager diagnostic")
            size, align = 0, 1
        else:
            _, size, align, _ = file.payload(h)
        expected.append(Section(h.name, kind=h.kind, flags=h.flags, span=h.size, logical=size, alignment=align,
                                expect=value, pending=bool(flags & DEFER)))
    result = object_case(name, expected, length=len(file.data), flags=flags, error=error, threads=threads)
    return replace(result, op=22, wire=file.data, size=len(file.data))


def objects(work, frames):
    for arch, fmt, original, file in compiled(work):
        label = f"{arch}-{fmt}"
        yield image(label, file)
        # The fixtures have a single symbol table, with its linked strings.
        sym, = [i for i, h in enumerate(file.headers) if h.kind == 2]
        kept = {sym, file.headers[sym].link}
        yield image(label + "-summary", file, summary=True, result=partial(file, kept))
        values = {}
        for index, h in enumerate(file.headers):
            info = file.payload(h)
            if info is None:
                continue
            codec, size, _, wire = info
            target, = [s for s in original.headers if s.name == h.name]
            if (codec != (1 if fmt == "zlib" else 2) or size != len(target.data)
                    or (exact(wire, 15) != target.data if codec == 1 else not frames.matches(wire, target.data))):
                raise ValueError(("invalid compiler debug record", label, h.name))
            values[index] = target.data
        yield view(label + "-eager", file, values)
        yield view(label + "-defer", file, values, flags=REWRITE | DEFER | 1)


def modern(data, *, name=DEBUG, codec=1, raw=None, size=None, align=8, kind=1, reserved=0):
    record = pack(">IIQQ", codec, reserved, len(data) if size is None else size, align)
    return Header(name, kind, COMPRESSED, record + (zlib.compress(data) if raw is None else raw), 8)


def records(frames):
    for i, n in enumerate([0, 1, 31, 32, 5552, 65535, 131072, SHARD - 1, SHARD, SHARD + 1]):
        plain = sample(n)
        a = modern(plain)
        b = modern(plain, name=b".debug_str", codec=2, raw=frames.encode(plain))
        old = legacy(b".zdebug_line", plain)
        items = [a, b, Header(old.name, 1, 0, old.data, old.align),
                 Header(b".text", 1, 6, bytes(range(64))), Header(b".bss", 8, 3, b"", size=1024)]
        file = File(make(items, machine=(22, 43, 183, 243, 0)[i % 5], extended=bool(i % 2), phdrs=(LOAD,)))
        yield image(f"whole-{n}", file)
        for lazy in (False, True):
            yield view(f"view-{n}-{lazy}", file, {1: plain, 2: plain, 3: plain},
                       flags=REWRITE | ((DEFER | 1) if lazy else 0))
    # Equal ranges have only one conversion even though the names and
    # the other flags differ. Preserve the 32-bit reserved word as well.
    data = sample(8139)
    header = modern(data, reserved=0x12345678)
    other = replace(header, name=b".debug_abbrev", flags=COMPRESSED | 0x10000000)
    file = File(make([header, other, header], alias={2, 3}))
    yield image("aliased", file)
    yield view("aliased-decode", file, {1: data, 2: data, 3: data})
    # Table kinds take priority over SHF_COMPRESSED.
    kinds = [2, 4, 5, 6, 9, 11, 17, 18, 19, VERSYM, PROFILE]
    rows = [Header(b"table", k, COMPRESSED, bytes(range(61)), stride=8) for k in kinds]
    rows.extend([
        Header(b".hash", 5, COMPRESSED, bytes(range(61)), stride=4),
        Header(b".gnu.hash", 0x6ffffff6, COMPRESSED, pack(">4IQ3I", 1, 2, 1, 5, 0x1234567890, 3, 0x100, 0x203)),
        Header(b".gnu.version_d", 0x6ffffffd, COMPRESSED, pack(">4H5I", 1, 1, 2, 1, 99, 20, 0, 8, 0)),
        Header(b".gnu.version_r", 0x6ffffffe, COMPRESSED, pack(">2H4I2H2I", 1, 1, 4, 16, 0, 99, 0, 2, 6, 0)),
    ])
    yield image("precedence", File(make(rows)))


def selected(frames):
    # Library and archive policies keep different subsets of compressed
    # data. A property segment is copied separately with alignment.
    plain = sample(331)
    entries = [
        Header(b".note.gnu.property", 7, 0, bytes(range(24)), align=8),
        modern(plain, name=b".gnu.warning.read"),
        modern(plain, name=b".gnu.lto_member", codec=2, raw=frames.encode(plain)),
        modern(plain),
        Header(b".symtab", 2, 0, bytes(24) + bytes(range(24)), align=8, link=6, stride=24),
        Header(b".strtab", 3, 0, b"\0left\0right\0"),
    ]
    phdrs = [LOAD, (RELRO, 4, 64, 0x1000, 0, 64, 64, 1),
             (PROPERTY, 4, 64 + 3 * 56, 0, 0, 24, 24, 8)]
    for extended in (False, True):
        for kind in [1, 3]:
            raw = File(make(entries, phdrs=phdrs, kind=kind, extended=extended))
            for summary in (False, True):
                kept = {1, 2} if kind == 3 else {3, 5, 6}
                expected = partial(raw, kept) if kind == 3 or summary else full(raw)
                yield image(f"selected-{extended}-{kind}-{summary}", raw, result=expected, summary=summary)
    # Deduplicating retry only on excess amplification, including an
    # irreducible case where distinct entry strides cannot share bytes.
    big = modern(sample(131072), name=b".gnu.lto_x")
    if len(big.data) < 2048:
        raise ValueError("insufficient layout pressure")
    for kind in [1, 3]:
        h = replace(big, name=b".gnu.warning.x") if kind == 3 else big
        for count in [2, 8]:
            indices = set(range(1, count + 1))
            f = File(make([h] * count, kind=kind, alias=indices - {1}))
            alias = {k: 1 for k in indices - {1}} if count == 8 else {}
            yield image(f"alias-{kind}-{count}", f, summary=kind == 1, result=partial(f, indices, alias))
        many = make([replace(h, stride=k) for k in range(8)], kind=kind, alias=range(2, 9))
        yield Case(f"amplify-{kind}", 23 if kind == 1 else 21, 0, len(many), many, code=7,
                   message="overlapping sections amplify the big-endian image")
    for off, size, message in [(1 << 63, 17, "GNU property segment outside DSO"),
                               ((1 << 64) - 1, 2, "GNU property range overflows")]:
        raw = make(entries, kind=3, phdrs=[(PROPERTY, 4, off, 0, 0, size, size, 8)])
        yield Case(f"property-{size}", 21, 0, len(raw), raw, code=7, message=message)


def invalid():
    base = sample(1024)
    section = modern(base)
    good = make([section])
    table = int.from_bytes(good[40:48], "big")
    for tag, at, change, why in [
            ("magic", 0, b"Z", "expected a big-endian ELF64 file"),
            ("data", 5, b"\1", "expected a big-endian ELF64 file"),
            ("version", 6, b"\2", "invalid ELF version"),
            ("version-word", 23, b"\0", "invalid ELF version"),
            ("size", 52, b"\0?", "unexpected ELF64 header size"),
            ("machine", 18, b"\0>", "unsupported big-endian machine 62 (only s390x, sparc64, ppc64, aarch64_be and riscv64 big-endian)"),
            ("missing", 40, bytes(8), "section header table is missing or overlaps the ELF header"),
            ("shsize", 58, b"\0C", "unexpected section header size 67"),
            ("count", 60, b"\xff\xff", "section header table is outside the file"),
            ("table", 40, b"\xff" * 8, "section header table is outside the file"),
            ("extent", table + 64 + 24, b"\xff" * 8, "section 1 content is outside the file"),
            ("length", table + 64 + 32, b"\xff" * 8, "section 1 content is outside the file")]:
        raw = good[:at] + change + good[at + len(change):]
        yield Case(tag, 21, 0, len(raw), raw, code=8 if tag == "machine" else 7, message="member.o: " + why)
    for n in (0, 1, 15, 16, 63, 64, table + 63, len(good) - 1):
        why = "file too small to be a 64-bit ELF file" if n < 64 else "section header table is outside the file"
        yield Case(f"cut-elf-{n}", 21, 0, n, good[:n], code=7, message="member.o: " + why)
    for n in range(24):
        bad = File(make([replace(section, data=section.data[:n])]))
        yield image(f"short-header-{n}", bad)
        yield view(f"truncated-{n}", bad, {1: "missing"}, error=context(".debug_info", "truncated compression header"))
    for tag, h, why in [
            ("type", modern(base, codec=77), "unknown compression type 77"),
            ("align", modern(base, align=3), "invalid decompressed section alignment 3"),
            ("wide", modern(base, align=1 << 32), "invalid decompressed section alignment 4294967296"),
            ("nobits", replace(section, kind=8), "NOBITS sections cannot be compressed"),
            ("legacy", Header(b".zdebug_old", 1, 0, b"ZLIB"), "legacy .zdebug section without ZLIB header"),
            ("huge", modern(base, size=(1 << 32) + 1, codec=2), "implausible decompressed size 4294967297")]:
        f = File(make([h]))
        yield view(tag + "-header", f, {1: "missing"}, error=context(h.name.decode(), why))
    for tag, data, why in [("trailer", flip(section.data), BAD), ("cut", section.data[:-1], BAD),
                           ("empty-zstd", modern(base, codec=2, raw=b"").data, "missing zstd frame")]:
        f = File(make([replace(section, data=data)]))
        yield view(tag + "-eager", f, {1: why}, error=context(".debug_info", why))
        yield view(tag + "-defer", f, {1: why}, flags=REWRITE | DEFER)


def table(n):
    # There is only one conversion of the aliased bytes, even with enough
    # 64-byte section records to force the byte-order worker path.
    h = modern(sample(131))
    sections = [h] * (n - 2)
    file = File(make(sections, extended=True, phdrs=(LOAD,), alias=range(2, n - 1)))
    if len(file.table) != n * 64:
        raise ValueError("wrong section table size")
    return image(f"table-{n}", file)


def parallel(encoder, work, frames):
    for n in [16383, 16384, 16385]:
        yield table(n)
    plain = sample(MINIMUM + 9389)
    member, stored, parts = encoded(encoder, work, plain, frames)
    zstd = b"".join(parts)
    if len(parts) != 17 or frames.matches(flip(zstd), plain):
        raise ValueError("changed independent shard baseline")
    for name, kind, wire in [("zlib", 1, member), ("stored", 1, stored), ("adler", 1, flip(member)),
                             ("zstd", 2, zstd), ("zstd-checksum", 2, flip(zstd))]:
        file = File(make([modern(plain, raw=wire, codec=kind)], phdrs=(LOAD,)))
        yield image(name + "-full", file)
        for workers in (1, 4):
            error = context(".debug_info", BAD) if name == "adler" else ""
            yield view(f"{name}-read-{workers}", file, {1: plain}, error=error, threads=workers)
    for order in (0, 1):
        items = [modern(plain, raw=member), modern(plain, name=b".debug_line", raw=zstd, codec=2)]
        if order:
            items.reverse()
        for threads in (1, 2, 4):
            pair = File(make(items, phdrs=(LOAD,), extended=True))
            yield view(f"pair-{order}-{threads}", pair, {1: plain, 2: plain}, threads=threads)
            damaged = [replace(h, data=flip(h.data)) if h.name == DEBUG else h for h in items]
            file = File(make(damaged, phdrs=(LOAD,)))
            yield view(f"error-{order}-{threads}", file, {1: plain, 2: plain},
                       error=context(".debug_info", BAD), threads=threads)


def with_in_place(cases):
    for case in cases:
        yield case
        if case.op == 21:
            # Only a valid relocatable object can be converted in place.
            # All rejections keep the complete original image.
            accepted = case.code == 0 and case.wire[16:18] == b"\0\1"
            yield Case(case.name + "-in-place", 24, 0, case.size, case.wire, case.plain if accepted else case.wire,
                       first=len(case.wire) if accepted else 0, threads=case.threads)


def observed(work, gdb, guest, cases):
    record = "bald_elf_byteorder::swap_records::closure-2::Fn::call"
    # One file header, one program header, one compressed header, and
    # seventeen 64 KiB chunks in the aliased section table.
    check = {
        "table-16385": (record, 20),
        "zlib-read-1": ("parcodec::deflate_piece", 0),
        "zlib-read-4": ("parcodec::deflate_piece", 17),
        "zstd-read-1": ("parcodec::sharded_zstd::closure-1::Fn::call", 0),
        "zstd-read-4": ("parcodec::sharded_zstd::closure-1::Fn::call", 17),
    }
    hits = {
        "table-16385": {"parcodec::be64::plan": 1, "parcodec::be64::swap_section": 1, record: 20},
        "table-16385-in-place": {"parcodec::be64::plan": 1, "parcodec::be64::swap_section": 1,
                                 "parcodec::be64::swap_image": 1, "parcodec::be64::transcode": 0, record: 20},
        "zstd-checksum-read-4": {
            "zstd_sys::ZSTD_decompress::adapter": 17,
            "ruzstd::decoding::frame_decoder::impl-FrameDecoder::decode_all": 1,
        },
    }
    for case in cases:
        if case.name in check:
            shard_activity.observe(work, gdb, guest, case, *check.pop(case.name))
        if case.name in hits:
            shard_trace.observe(work, gdb, "rattle_unproved", guest, case, hits.pop(case.name))
        yield case
    if check or hits:
        raise ValueError(("missing BE64 traces", check, hits))


def exercise(work, programs, encoder, gdb):
    frames = Frames()
    for group, cases in [("compiler", objects(work, frames)), ("records", records(frames)),
                         ("partial", selected(frames)), ("invalid", invalid()),
                         ("parallel", parallel(encoder, work, frames))]:
        tests = with_in_place(cases)
        if gdb and group == "parallel":
            tests = observed(work, gdb, programs["rattle_unproved"], tests)
        shards.compare(work, programs, tests, "be64-" + group, callbacks=False)
