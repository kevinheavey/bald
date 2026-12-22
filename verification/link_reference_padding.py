"""Archive symbol maps padded by GNU ar, LLVM and rustc.

LLVM and rustc round a map up to eight bytes. An rlib without exported
symbols has a map of eight zero bytes: a count of zero and four of padding.
"""

from pathlib import Path

from link_reference_static import images
from link_reference_tools import assemble, run


def member(name, data):
    fields = f'{name:<16}{0:<12}{0:<6}{0:<6}{"644":<8}{len(data):<10}'
    return fields.encode() + b"`\n" + data + b"\n"*(len(data) % 2)


def archive(objects, tail):
    """Each object is a file and the name it defines, or None for an empty map."""
    names = b"".join(symbol.encode() + b"\0" for _, symbol in objects if symbol)
    count = sum(symbol is not None for _, symbol in objects)

    def index(offsets):
        return member("/", b"".join(n.to_bytes(4, "big") for n in [count, *offsets]) + names + tail)

    cursor = 8 + len(index([0]*count))
    offsets = []
    body = b""
    for path, symbol in objects:
        if symbol:
            offsets.append(cursor + len(body))
        body += member(Path(path).name + "/", Path(path).read_bytes())
    return b"!<arch>\n" + index(offsets) + body


def check_padding(ref, producers):
    start = assemble("pad-start", """
        .global _start
        _start: call answer; mov %eax,%edi; mov $60,%eax; syscall
    """)
    answer = assemble("pad-answer", ".global answer\nanswer: mov $42,%eax; ret")
    silent = assemble("pad-silent", ".text\nnop")
    for size in range(8):
        path = Path(f"padding-{size}.a")
        path.write_bytes(archive([(answer, "answer")], bytes(size)))
        images(ref, producers, f"padding-{size}", [start, path], 42)
    empty = Path("padding-empty.a")
    empty.write_bytes(archive([(silent, None)], bytes(4)))
    images(ref, producers, "padding-empty", [start, empty, "padding-0.a"], 42)
    for name, tail in {"long": bytes(8), "dirty": b"\0\1"}.items():
        path = Path(f"padding-{name}.a")
        path.write_bytes(archive([(answer, "answer")], tail))
        run(ref, "-o", f"padding-{name}", start, path, failure="extra archive index data")
    print("Archive map padding of 0 to 7 bytes and an empty rlib map passed")
