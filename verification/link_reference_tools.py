"""Shared ELF64 fixture and inspection helpers for reference linker tests."""

import struct
import subprocess


def require(ok, reason):
    if not ok:
        raise AssertionError(reason)


def run(*args, source=None, failure=None):
    p = subprocess.run(args, input=source, text=True, capture_output=True, timeout=60)
    if failure is not None:
        require(p.returncode > 0 and failure in p.stderr, (args, p.returncode, p.stdout, p.stderr))
    else:
        require(p.returncode == 0, (args, p.returncode, p.stdout, p.stderr))
    return p.stdout


def assemble(name, source):
    path = name + ".o"
    run("as", "--64", "-o", path, source=source + '\n.section .note.GNU-stack,"",@progbits\n')
    return path


def symbols(path):
    result = {}
    for row in run("nm", "-n", path).splitlines():
        columns = row.split()
        if len(columns) == 2 and columns[0] in {"v", "w"}:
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
