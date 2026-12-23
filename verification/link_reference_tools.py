"""Shared ELF64 fixture and inspection helpers for reference linker tests."""

from pathlib import Path
import struct
import subprocess


def require(ok, reason):
    if not ok:
        raise AssertionError(reason)


def run(*args, source=None, failure=None, timeout=60):
    # Keep shared fixtures reproducible across distribution GCC defaults,
    # including the expected program header counts. Property tests pass
    # explicit protection flags, which take precedence over these defaults.
    if source is not None and args[0] in ("gcc", "g++") and ("-c" in args or "-S" in args):
        args = (args[0], "-fcf-protection=none", "-fno-stack-protector", "-U_FORTIFY_SOURCE", *args[1:])
    p = subprocess.run(args, input=source, text=True, capture_output=True, timeout=timeout)
    if failure is not None:
        require(p.returncode > 0 and failure in p.stderr, (args, p.returncode, p.stdout, p.stderr))
    else:
        require(p.returncode == 0, (args, p.returncode, p.stdout, p.stderr))
    return p.stdout


def compare_file(reference, path, *args, failure=None):
    """Compare a file with the plan of the linker command for the same arguments.

    The old dynamic command, which other tests in these scripts still use,
    takes a few options that no linker has. They do not affect the comparison.
    """
    return run(Path(reference).with_name("LinkReferenceCompare"), path, *args, failure=failure)


def assemble(name, source):
    path = name + ".o"
    run("as", "--64", "-o", path, source=source + '\n.section .note.GNU-stack,"",@progbits\n')
    return path


def symbols(path):
    result = {}
    for row in run("nm", "-n", path).splitlines():
        columns = row.split()
        if len(columns) == 2 and columns[0] in {"U", "v", "w"}:
            continue
        value, kind, name = columns
        result[name] = (int(value, 16), kind)
    return result


def execute(path, expected):
    p = subprocess.run([path.absolute()], capture_output=True, timeout=5)
    require((p.returncode, p.stdout, p.stderr) == (expected, b"", b""), (path, p))


def at(data, addr):
    def unpack(p):
        return struct.unpack_from("<Q", data, p)[0]

    for i in range(struct.unpack_from("<H", data, 56)[0]):
        p = unpack(32) + 56*i
        base = unpack(p+16)
        if struct.unpack_from("<I", data, p)[0] == 1 and base <= addr < base + unpack(p+32):
            return unpack(p+8) + addr - base
    raise AssertionError(f"address {addr:#x} has no load")


def named_sections(data, name):
    shoff = struct.unpack_from("<Q", data, 40)[0]
    count, strings = struct.unpack_from("<HH", data, 60)
    names = struct.unpack_from("<Q", data, shoff+64*strings+24)[0]
    for i in range(count):
        header = shoff + 64*i
        start = names + struct.unpack_from("<I", data, header)[0]
        if data[start:data.index(0, start)] == name.encode():
            yield header


def rela_entries(image, sec, name):
    off, size = sec[name]
    require(size % 24 == 0, "bad relocation extent")
    for p in range(off, off+size, 24):
        site, kind, idx, addend = struct.unpack_from("<QIIq", image, p)
        yield p, site, kind, idx, addend


def symbol_name(image, sec, idx, dynamic):
    syms, names = (".dynsym", ".dynstr") if dynamic else (".symtab", ".strtab")
    off, = struct.unpack_from("<I", image, sec[syms][0]+24*idx)
    return image[sec[names][0]+off:].split(b"\0", 1)[0]


def symbol_table_header(data):
    table = struct.unpack_from("<Q", data, 40)[0]
    count = struct.unpack_from("<H", data, 60)[0]
    rows = [table+64*i for i in range(count)]
    [symtab] = [r for r in rows if struct.unpack_from("<I", data, r+4)[0] == 2]
    return symtab, rows


def symbol_table(data):
    symtab, rows = symbol_table_header(data)
    offset, length, link = struct.unpack_from("<QQI", data, symtab+24)
    names = struct.unpack_from("<Q", data, rows[link]+24)[0]
    return offset, length, names


def check_failure(data, pos):
    """What `--check` says about a changed byte. The output stage compares the
    symbol table if it wrote one, and the layout check does so otherwise."""
    offset, length, _ = symbol_table(data)
    return "the reference " if offset <= pos < offset+length else "does not satisfy"


def sym64(path):
    """Widen a real GNU archive index and shift each member header by the growth."""
    src = Path(path).read_bytes()
    require(src[8:24] == b"/".ljust(16), "expected a 32-bit GNU archive map")
    size = int(src[56:66])
    count, = struct.unpack_from(">I", src, 68)
    delta = 4*(count+1)
    out = bytearray(src[:68])
    out[8:24] = b"/SYM64/".ljust(16)
    out[56:66] = str(size+delta).encode().ljust(10)
    out.extend(struct.pack(">Q", count))
    for offset, in struct.iter_unpack(">I", src[72:68+delta]):
        out.extend(struct.pack(">Q", offset+delta))
    out.extend(src[68+delta:])
    return out


def static_producers(bald):
    """Compare both native policies and worker counts to GNU ld."""
    producers = {"gnu": ["ld.bfd"]}
    if bald:
        for flavor in ("ld.lld", "ld.bfd"):
            for workers in (1, 4):
                producers[f"{flavor}-{workers}"] = [
                    bald, "--flavor", flavor, "--no-incremental", "--no-fork", f"--threads={workers}",
                ]
    return producers
