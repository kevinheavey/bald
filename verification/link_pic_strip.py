"""Check static PIE section links before and after removing static symbols."""

from pathlib import Path
import shutil
import struct

from link_reference_tools import at, execute, named_sections, require, run


def tables(data):
    shoff, = struct.unpack_from("<Q", data, 40)

    def row(name):
        [header] = named_sections(data, name)
        return header

    def index(name):
        return (row(name) - shoff) // 64

    def linked(name, target):
        link, = struct.unpack_from("<I", data, row(name) + 40)
        require(link == index(target), (name, "must link to", target))

    linked(".dynamic", ".dynstr")
    linked(".dynsym", ".dynstr")
    linked(".hash", ".dynsym")
    if list(named_sections(data, ".rela.dyn")):
        linked(".rela.dyn", ".dynsym")
    off, size = struct.unpack_from("<QQ", data, row(".dynamic") + 24)
    tags = dict(struct.iter_unpack("<QQ", data[off:off+size]))
    require(tags[10] == 1 and tags[11] == 24 and 1 not in tags, "unexpected dynamic symbols")
    for name, kind, tag, info, stride, expected in [
            (".dynstr", 3, 5, 0, 0, bytes(1)),
            (".dynsym", 11, 6, 1, 24, bytes(24)),
            (".hash", 5, 4, 0, 4, struct.pack("<4I", 1, 1, 0, 0))]:
        t, flags, addr, pos, n, _, first, _, width = struct.unpack_from("<I4Q2I2Q", data, row(name) + 4)
        require((t, flags, first, width) == (kind, 2, info, stride), (name, "bad header"))
        require(tags[tag] == addr and at(data, addr) == pos, (name, "bad dynamic address"))
        require(data[pos:pos+n] == expected, (name, "bad null table"))


def check_stripping(name):
    tables(Path(name).read_bytes())
    out = Path("stripped-pie")
    for tool in ["strip", "llvm-strip"]:
        if shutil.which(tool):
            run(tool, "--strip-all", "-o", out, name)
            data = out.read_bytes()
            require(not list(named_sections(data, ".symtab")), "static symbols survived strip")
            tables(data)
            execute(out, 42)
    if shutil.which("llvm-objcopy"):
        run("llvm-objcopy", "--strip-sections", name, out)
        require(struct.unpack_from("<Q", out.read_bytes(), 40)[0] == 0, "section table survived")
        execute(out, 42)
