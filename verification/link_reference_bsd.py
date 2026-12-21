"""Inline BSD archive names, ranlib offsets and physical member selection."""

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


def library(objects, width):
    magic = b"!<arch>\n"
    files = [member(filename, Path(filename).read_bytes()) for filename, _ in objects]
    if not width:
        return magic + b"".join(files)
    label = "__.SYMDEF_64" if width == 8 else "__.SYMDEF"
    names = b"".join(symbol.encode()+b"\0" for _, symbol in objects)

    def word(n):
        return n.to_bytes(width, "little")

    def index(start):
        cursor = 0
        pairs = b""
        for data, (_, symbol) in zip(files, objects):
            pairs += word(cursor) + word(start)
            cursor += len(symbol.encode()) + 1
            start += len(data)
        raw = word(len(pairs)) + pairs + word(len(names)) + names
        return member(label, raw + bytes(-len(raw) % 8))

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
    # GNU ld expects a GNU archive map for ELF inputs. Compare with Bald
    # in its LLD personality for the BSD and Darwin variants.
    linkers = [tool for tool in producers if tool != "ld.bfd"]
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
    print("BSD ranlib indices, inline names, whole archives and extraction checks passed")
