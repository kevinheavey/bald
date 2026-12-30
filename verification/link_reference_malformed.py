"""Damage objects one field at a time. Whatever Bald's parser refuses has to be listed, in GNU mode and in LLD mode."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import struct
import subprocess
import tempfile
import zlib

from link_reference_crel import CREL, compact, convert
from link_reference_tools import require

BASE = """
    .global _start
    .section .text._start,"ax",@progbits
    _start: call f
        lea msg(%rip),%rdi
    .section .rodata.str1.1,"aMS",@progbits,1
    msg: .asciz "hi"
    .section .text.f,"axG",@progbits,f,comdat
    .weak f
    f: ret
    .data
    local: .quad local
    .bss
    .skip 8
    .comm shared,8,8
    .section .note.GNU-stack,"",@progbits
"""
PLAIN = """
    .section .debug_info,"",@progbits
    .fill 200,1,65
    .section .zdebug_x,"",@progbits
    .fill 64,1,66
    .global _start
    .text
    _start: ret
"""
ENTRY = ".global _start\n.text\n_start: ret\n"
# The offset and form of each field of a section header.
FIELDS = {"name": (0, "<I"), "type": (4, "<I"), "flags": (8, "<Q"), "offset": (24, "<Q"), "size": (32, "<Q"),
          "link": (40, "<I"), "info": (44, "<I"), "align": (48, "<Q"), "entsize": (56, "<Q")}
VALUES = [0, 1, 2, 3, 4, 8, 17, 23, 25, 0x800, 0xffffffff, 1 << 32, 1 << 63, (1 << 64)-1]
# A Bald without the `lto` feature refuses slim LTO objects with the last message.
PARSER = "failed to parse", "cannot decompress", "built without LTO support"


def build(name, source):
    path = Path(f"{name}.o")
    subprocess.run(["as", "--64", "-o", path], input=source, text=True, check=True)
    return bytearray(path.read_bytes())


def sections(data):
    """The offset of the headers, and the number and header of each section by name."""
    start, = struct.unpack_from("<Q", data, 40)
    count, names = struct.unpack_from("<HH", data, 60)
    rows = [struct.unpack_from("<IIQQQQIIQQ", data, start+64*i) for i in range(count)]
    return start, {bytes(data[rows[names][4]+r[0]:]).split(b"\0")[0].decode(): (i, r) for i, r in enumerate(rows)}


def store(data, name, body, flags=0):
    """Give a section new contents at the end of the file."""
    data = bytearray(data)
    start, rows = sections(data)
    index, row = rows[name]
    struct.pack_into("<Q", data, start+64*index+8, row[2] | flags)
    struct.pack_into("<QQ", data, start+64*index+24, len(data), len(body))
    return data+body


def incomplete(plain):
    """A DEFLATE block whose literal code leaves half of its bit patterns unused."""
    bits = []

    def put(value, n):
        bits.extend(value >> i & 1 for i in range(n))

    def code(text):
        bits.extend(map(int, text))

    def zeros(n):
        while n >= 11:
            code("0")
            put(min(n, 138)-11, 7)
            n -= min(n, 138)
        for _ in range(n):
            code("10")

    # Lengths 18, 0 and 2 have codes. Then "A" and the end have two bits each, and no distance has a code.
    for value, n in [(1, 1), (2, 2), (0, 5), (0, 5), (15, 4)]:
        put(value, n)
    for symbol in [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]:
        put({18: 1, 0: 2, 2: 2}.get(symbol, 0), 3)
    zeros(65)
    code("11")
    zeros(190)
    code("11")
    code("10")
    require(set(plain) == {65}, plain)
    code("00"*len(plain) + "01")
    bits.extend([0]*(-len(bits) % 8))
    data = bytes(sum(b << i for i, b in enumerate(bits[at:at+8])) for at in range(0, len(bits), 8))
    return b"\x78\x01"+data+struct.pack(">I", zlib.adler32(plain))


def window(plain):
    """A zlib header with a window of 64 KiB."""
    return b"\x88\x1c"+zlib.compress(plain)[2:]


def packed():
    """Compressed sections, by the flag and by the old name."""
    plain = build("plain", PLAIN)
    long, short = b"A"*200, b"B"*64
    good = store(plain, ".debug_info", struct.pack("<IIQQ", 1, 0, 200, 1)+zlib.compress(long), 0x800)
    # Bald reads the shorter header of ELF32.
    good[15] = 1
    yield "zip/marked", good
    streams = {"good": zlib.compress(long), "trailing": zlib.compress(long)+b"xyz", "cut": zlib.compress(long)[:-3],
               "sum": zlib.compress(long)[:-1]+b"\0", "empty": b"", "incomplete": incomplete(long), "window": window(long)}
    for name, stream in streams.items():
        yield f"zip/{name}", store(plain, ".debug_info", struct.pack("<IIQQ", 1, 0, 200, 1)+stream, 0x800)
    for name, kind, size, align in [("size", 1, 199, 1), ("align", 1, 200, 3), ("wide", 1, 200, 1 << 32), ("kind", 3, 200, 1)]:
        yield f"zip/{name}", store(plain, ".debug_info", struct.pack("<IIQQ", kind, 0, size, align)+streams["good"], 0x800)
    for name, stream in [("good", zlib.compress(short)), ("cut", zlib.compress(short)[:-3])]:
        yield f"legacy/{name}", store(plain, ".zdebug_x", b"ZLIB"+struct.pack(">Q", 64)+stream)
        # The program sees the bytes of a loaded section, so they are not compressed.
        yield f"loaded/{name}", store(plain, ".zdebug_x", b"ZLIB"+struct.pack(">Q", 64)+stream, 2)
    # An implicit addend in a compressed section, inside of its expanded contents and behind them.
    source = ENTRY+'.section .debug_x,"",@progbits\n.fill 32,1,0\n.reloc .debug_x, R_X86_64_64, _start\n'
    for size, at in [(64, 8), (64, 60), (1, 8)]:
        data = build("implicit", source)
        start, rows = sections(data)
        index, row = rows[".rela.debug_x"]
        _, _, symbol, _ = struct.unpack_from("<QIIq", data, row[4])
        body = struct.pack("<IIQQ", 1, 0, size, 1)+zlib.compress(bytes(size))
        data = store(data, ".debug_x", body.ljust(80, b"\0"), 0x800)
        data = store(data, ".rela.debug_x", compact([(at, 1, symbol, 0)], 0, False))
        struct.pack_into("<I", data, start+64*index+4, CREL)
        struct.pack_into("<QQ", data, start+64*index+48, 1, 1)
        yield f"implicit/{size}-{at}", data


def damaged(name, data):
    """The file, and copies with one damaged field."""
    yield name, data
    for at in range(4, 64):
        for value in {0, 1, 2, 255}-{data[at]}:
            copy = bytearray(data)
            copy[at] = value
            yield f"{name}/header+{at}={value}", copy
    start, rows = sections(data)
    for section, (index, row) in rows.items():
        for field, (offset, form) in FIELDS.items():
            at = start+64*index+offset
            old, = struct.unpack_from(form, data, at)
            values = {*VALUES, old+1, max(old-1, 0)} | (set(range(len(rows)+1)) if field in ("link", "info") else set())
            for value in values-{old}:
                if value < 1 << 8*struct.calcsize(form):
                    copy = bytearray(data)
                    struct.pack_into(form, copy, at, value)
                    yield f"{name}/{section}.{field}={value:#x}", copy
        # Tables that the parser reads.
        if row[1] in (2, 3, 4, 17, CREL):
            for at in range(row[4], min(row[4]+row[5], row[4]+120)):
                for value in {0, 0xff, data[at] ^ 1}-{data[at]}:
                    copy = bytearray(data)
                    copy[at] = value
                    yield f"{name}/{section}+{at-row[4]}={value:#x}", copy


def cases():
    base = build("base", BASE)
    yield from damaged("base", base)
    for name, explicit in [("explicit", True), ("compact", False)]:
        yield from damaged(name, convert("base.o", ".text._start", explicit=explicit))
    yield "rel", convert("base.o", ".text._start", explicit=False, rel=True)
    build("bare", '.section .foo,"a",@progbits\n.long 1\n')
    subprocess.run(["objcopy", "--strip-all", "bare.o", "stripped.o"], check=True)
    yield from damaged("stripped", bytearray(Path("stripped.o").read_bytes()))
    yield from packed()
    ordered = build("ordered", ENTRY+'.section .foo,"ao",@progbits,.text\n.quad 1\n')
    start, rows = sections(ordered)
    for link in range(len(rows)+2):
        struct.pack_into("<I", ordered, start+64*rows[".foo"][0]+40, link)
        yield f"ordered/{link}", bytearray(ordered)
    lto = '.section .gnu.lto_x,"e",@progbits\n.long 1\n'
    yield "fat", build("fat", ENTRY+lto)
    yield "slim", build("slim", ENTRY+".comm __gnu_lto_slim,1,1\n"+lto)
    yield "proxy", build("proxy", ENTRY+".comm __gnu_lto_slim,1,1\n")
    common = build("common", ENTRY+".data\nlocal: .quad local\n")
    _, rows = sections(common)
    for index in (0xfff2, 0xff02):
        struct.pack_into("<H", common, rows[".symtab"][1][4]+24+6, index)
        yield f"common/{index:#x}", bytearray(common)
    # What only LLD refuses: bindings and alignments of tentative definitions, and versions without symbols.
    base = build("base", BASE)
    _, rows = sections(base)
    table = rows[".symtab"][1]
    for at in range(table[4], table[4]+table[5], 24):
        _, info, _, index, value, _ = struct.unpack_from("<IBBHQQ", base, at)
        if info >> 4 == 1:
            for binding in range(2, 16):
                copy = bytearray(base)
                copy[at+4] = binding << 4 | info & 15
                yield f"binding/{at}={binding}", copy
        if index == 0xfff2:
            for align in (0, 1, 3, 12, 1 << 31, 1 << 32, 1 << 40):
                copy = bytearray(base)
                struct.pack_into("<Q", copy, at+8, align)
                yield f"tentative/{align:#x}", copy
    for kind in (0x6ffffffe, 0x6fffffff):
        copy = bytearray(Path("stripped.o").read_bytes())
        start, rows = sections(copy)
        struct.pack_into("<I", copy, start+64*rows[".foo"][0]+4, kind)
        yield f"versions/{kind:#x}", copy


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="LinkReferenceMalformedMain")
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--lld", type=Path, required=True)
    args = parser.parse_args()
    # Bald tells its mode from this option, and LLD from its own name.
    checker, bald, lld = args.checker.resolve(), args.bald.resolve(), args.lld.absolute()
    with tempfile.TemporaryDirectory() as directory:
        os.chdir(directory)
        names = []
        for name, data in cases():
            Path(f"{len(names)}.case").write_bytes(data)
            names.append(name)
        listed = subprocess.run([checker], input="".join(f"{i}.case\n" for i in range(len(names))),
                                text=True, capture_output=True, check=True).stdout.splitlines()

        def run(i, *command):
            p = subprocess.run([*command, "-e", "0", "-o", f"{i}.out", f"{i}.case"], text=True, capture_output=True, errors="replace", timeout=60)
            Path(f"{i}.out").unlink(missing_ok=True)
            return p

        def refused(flavor, i):
            p = run(i, bald, "--flavor", flavor)
            require(p.returncode in (0, 1), (names[i], flavor, p.returncode, p.stderr))
            return p.returncode == 1 and any(text in p.stderr for text in PARSER) and p.stderr

        read = [i for i, line in enumerate(listed) if line.split()[0] == "read"]
        require(len(listed) == len(names) and len(read) > len(names)//2, (len(names), len(read)))
        # A test that refuses nothing would show nothing. Only `huge` needs a file of 4 GiB.
        malformed = {"marked", "sectionNames", "nameless", "unnamed", "alignment", "symbolNames", "mixed", "localCommon", "slim", "order",
                     "target", "shared", "unlinked", "implicit", "stride", "compact", "outside", "signature", "member", "contents"}
        stricter = {"lld:alignment", "lld:binding", "lld:common", "lld:versions", "lld:group"}
        # LLD mode reads REL tables, and RELA tables that link to other symbols. An alignment from 4 GiB on has two reasons there.
        expected = {"ld.bfd": malformed, "ld.lld": (malformed | stricter)-{"alignment", "implicit", "unlinked"}}
        totals = []
        with ThreadPoolExecutor(min(os.cpu_count() or 4, 4)) as pool:
            for flavor in expected:
                found = Counter()
                alone = []
                for i, error in zip(read, pool.map(lambda i: refused(flavor, i), read)):
                    reasons = [r for r in listed[i].split()[1:] if flavor == "ld.lld" or not r.startswith("lld:")]
                    require(reasons or not error, (names[i], flavor, error))
                    if error and len(reasons) == 1:
                        found[reasons[0]] += 1
                        if reasons[0] in stricter:
                            alone.append(i)
                require(set(found) == expected[flavor], (flavor, sorted(expected[flavor] ^ set(found))))
                totals.append(f"{found.total()} refused by {flavor}'s rules for one listed reason")
            # LLD refuses these as well, except for two kinds that no compiler writes: an odd alignment of a section without a place
            # in the output, and versions without symbols.
            unplaced = "", ".group", ".note.GNU-stack", ".rela.data", ".rela.text._start", ".shstrtab", ".strtab", ".symtab"
            for i, p in zip(alone, pool.map(lambda i: run(i, lld), alone)):
                strict = listed[i].split()[1] == "lld:versions" or names[i].split("=")[0].partition("/")[2] in [f"{s}.align" for s in unplaced]
                require(p.returncode == (0 if strict else 1), (names[i], listed[i], p.returncode))
        os.chdir("/")
    print(f"Malformed objects: {len(read)} files, {', '.join(totals)}")


if __name__ == "__main__":
    main()
