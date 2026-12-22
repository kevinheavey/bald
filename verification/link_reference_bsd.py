"""Short and inline BSD archive names, ranlib offsets and physical member selection."""

from pathlib import Path
import shutil

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, require, run, symbols


def member(name, data):
    label = name.encode()
    label += bytes(-(60 + len(label)) % 8)
    size = len(label) + len(data)
    fields = f'{"#1/"+str(len(label)):<16}{0:<12}{0:<6}{0:<6}{"644":<8}{size:<10}'
    return fields.encode() + b"`\n" + label + data + b"\n"*(size % 2)


def short(name, data):
    require(0 < len(name.encode()) <= 16, name)
    fields = f'{name:<16}{0:<12}{0:<6}{0:<6}{"644":<8}{len(data):<10}'
    return fields.encode() + b"`\n" + data + b"\n"*(len(data) % 2)


def library(objects, width):
    return encode(objects, width, member, member, "physical")


def encode(objects, width, table_member, object_member, order):
    magic = b"!<arch>\n"
    files = [object_member(filename, Path(filename).read_bytes()) for filename, _ in objects]
    if not width:
        return magic + b"".join(files)
    label = "__.SYMDEF_64" if width == 8 else "__.SYMDEF"
    if order == "sorted":
        label += " SORTED"
    names = b"".join(symbol.encode()+b"\0" for _, symbol in objects)

    def word(n):
        return n.to_bytes(width, "little")

    def index(start):
        cursor = 0
        rows = []
        for data, (_, symbol) in zip(files, objects):
            rows.append((symbol, word(cursor) + word(start)))
            cursor += len(symbol.encode()) + 1
            start += len(data)
        if order == "sorted":
            rows.sort(key=lambda row: row[0])
        pairs = b"".join(pair for _, pair in rows)
        raw = word(len(pairs)) + pairs + word(len(names)) + names
        return table_member(label, raw + bytes(-len(raw) % 8))

    table = index(len(magic) + len(index(0)))
    return magic + table + b"".join(files)


def negative(ref, entry, archive, width):
    start = 68 + int(archive[11:24])
    first = int.from_bytes(archive[start+2*width:start+3*width], "little")
    strings = start + 8*width
    for pos, error in [
        (start, "ranlib size"),
        (start+width, "ranlib name offset"),
        (start+2*width, "archive index mismatch"),
        (strings, "archive index mismatch"),
        (first+58, "BSD archive header"),
        (first+60+len("bsd-dormant.o")+1, "BSD archive name"),
    ]:
        data = bytearray(archive)
        data[pos] ^= 1
        Path("bad-bsd.a").write_bytes(data)
        run(ref, "-o", "bad-bsd", entry, "bad-bsd.a", failure=error)
        require(not Path("bad-bsd").exists(), (pos, "damaged ranlib index"))
    for short in [archive[:-1], archive[:first+61]]:
        Path("truncated-bsd.a").write_bytes(short)
        run(ref, "-o", "bad-bsd", entry, "truncated-bsd.a", failure="BSD archive extent")


def short_names(ref, producers, start, objects):
    # Exactly 16 bytes leaves no room for either a slash or padding.
    Path("fourteen-chars.o").write_bytes(Path(objects[1][0]).read_bytes())
    rows = [objects[0], ("fourteen-chars.o", "helper"), objects[2]]
    archive = Path("short.a")
    for label, index, body in [("both", short, short), ("index", short, member),
                               ("body", member, short)]:
        for width in [4, 8]:
            archive.write_bytes(encode(rows, width, index, body, "physical"))
            linkers = producers if index == short and width == 4 else producers[1:]
            inputs = [start, archive]
            for _, path in images(ref, linkers, f"bsd-short-{label}-{width}", inputs, 42):
                require("unused" not in symbols(path), "selected a dormant short member")
    raw = encode(rows, 0, short, short, "physical")
    archive.write_bytes(raw)
    images(ref, producers, "bsd-short-whole", [start, "--whole-archive", archive], 42)
    run(ref, "-o", "bad-short", start, archive, failure="expected BSD archive index")
    for name in (b" "*16, b"bad\0suffix", b"bad\nname", b"bad/name"):
        bad = bytearray(encode(rows, 4, short, short, "physical"))
        first = int.from_bytes(bad[76:80], "little")
        bad[first:first+16] = name.ljust(16)
        archive.write_bytes(bad)
        run(ref, "-o", "bad-short", start, archive, failure="bad BSD archive name")
        require(not Path("bad-short").exists(), name)


def sorted_maps(ref, linkers, start, objects):
    # The map follows bytewise name order. Strings remain in physical
    # order, so the first pair points beyond the first two strings.
    path = Path("sorted.a")
    for width, header in [(4, short), (8, member)]:
        path.write_bytes(encode(objects, width, header, member, "sorted"))
        inputs = [start, path]
        for _, out in images(ref, linkers, f"bsd-sorted-{width}", inputs, 42):
            require("unused" not in symbols(out), "sorted map selected a dormant provider")
            stripped(ref, out, inputs)

    # The first of two providers still wins. A swapped pair with the same
    # spelling would keep the index sorted but change that decision.
    providers = [(assemble(f"choice-{i}", f".weak answer; answer: mov ${v},%eax; ret"), "answer")
                 for i, v in enumerate([42, 9])]
    raw = encode([objects[0], *providers], 4, short, member, "sorted")
    path.write_bytes(raw)
    images(ref, linkers, "bsd-sorted-weak", [start, path], 42)
    first = 8 + 60 + 4
    for field, other, width, message in [
        (0, 16, 8, "unsorted BSD archive index"),
        (4, 12, 4, "BSD archive index mismatch"),
    ]:
        bad = bytearray(raw)
        a, b = first+field, first+other
        bad[a:a+width], bad[b:b+width] = bad[b:b+width], bad[a:a+width]
        path.write_bytes(bad)
        run(ref, "-o", "bad-sorted", start, path, failure=message)
    for offset, reason in [(0, "string offsets"), (4, "archive index mismatch")]:
        bad = bytearray(raw)
        i = first+offset
        bad[i:i+4] = bad[i+8:i+12]
        path.write_bytes(bad)
        run(ref, "-o", "bad-sorted", start, path, failure=reason)
    require(not Path("bad-sorted").exists(), "published a damaged sorted archive")


def check_bsd(ref, producers):
    start = assemble("bsd-start", """
        .global _start
        _start: call answer; mov %eax,%edi; mov $60,%eax; syscall
    """)
    tail = assemble("bsd-tail", ".global tail; tail: ret")
    objects = [
        (assemble("bsd-dormant", ".global unused; unused: ud2"), "unused"),
        (assemble("with spaces and a long name", ".global helper; helper: mov $42,%eax; ret"), "helper"),
        (assemble("bsd-answer", ".global answer; answer: call helper; ret"), "answer"),
    ]
    short_names(ref, producers, start, objects)
    # Compare the inline index variants with Bald in LLD mode.
    linkers = [tool for tool in producers if tool != "ld.bfd"]
    sorted_maps(ref, linkers, start, objects)
    for width in [4, 8]:
        archive = library(objects, width)
        path = Path(f"bsd-{width}.a")
        path.write_bytes(archive)
        negative(ref, start, archive, width)
        for label, inputs in [
            ("lazy", [start, path]),
            ("gc", ["--gc-sections", start, path]),
            ("group", [start, "--start-group", path, "--end-group", tail]),
            ("whole", [start, "--whole-archive", path, "--no-whole-archive"]),
        ]:
            for _, out in images(ref, linkers, f"bsd-{width}-{label}", inputs, 42):
                table = symbols(out)
                require("answer" in table and "helper" in table, out)
                require(("unused" in table) == (label == "whole"), out)
                if label in ("lazy", "gc"):
                    stripped(ref, out, inputs)
    plain = Path("bsd-unindexed.a")
    plain.write_bytes(library(objects, 0))
    run(ref, "-o", "missing-map", start, plain, failure="expected BSD archive index")
    images(ref, linkers, "bsd-no-map", [start, "--whole-archive", plain, "--no-whole-archive"], 42)
    if shutil.which("llvm-ar"):
        for fmt in ["bsd", "darwin"]:
            archive = f"llvm-{fmt}.a"
            run("llvm-ar", "--format="+fmt, "rcs", archive, *(name for name, _ in objects))
            images(ref, linkers, "llvm-"+fmt, [start, archive], 42)
    print("BSD physical and sorted ranlib maps, short and inline names and extraction checks passed")
