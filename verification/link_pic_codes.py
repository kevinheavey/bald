"""Check every x86-64 relocation code Bald accepts in a static link.

Each field is compared with a value computed from the symbol table and from
the table base recorded by a separate GOTPC64 field in the same image."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_pic import damage, section
from link_reference_tools import (assemble, at, execute, named_sections, require, run,
                                  static_producers, symbols)
from link_reference_tls import tls_header

# Code: name, field width, target, and the value as a function of the
# symbol S, addend A, field address P, table base B and TLS block start T.
# TP is the thread pointer. PC8 and PC16 name the field itself. A slot reader gives the address of its slot.
CODES = {
    1: ("64", 8, "data", lambda v: v.S + v.A),
    2: ("PC32", 4, "data", lambda v: v.S + v.A - v.P),
    4: ("PLT32", 4, "function", lambda v: v.S + v.A - v.P),
    10: ("32", 4, "constant", lambda v: v.S + v.A),
    11: ("32S", 4, "constant", lambda v: v.S + v.A),
    12: ("16", 2, "constant", lambda v: v.S + v.A),
    13: ("PC16", 2, None, lambda v: v.S + v.A - v.P),
    14: ("8", 1, "constant", lambda v: v.S + v.A),
    15: ("PC8", 1, None, lambda v: v.S + v.A - v.P),
    17: ("DTPOFF64", 8, "thread", lambda v: v.S + v.A),
    18: ("TPOFF64", 8, "thread", lambda v: v.T + v.S + v.A - v.TP),
    21: ("DTPOFF32", 4, "thread", lambda v: v.S + v.A),
    23: ("TPOFF32", 4, "thread", lambda v: v.T + v.S + v.A - v.TP),
    24: ("PC64", 8, "data", lambda v: v.S + v.A - v.P),
    25: ("GOTOFF64", 8, "data", lambda v: v.S + v.A - v.B),
    26: ("GOTPC32", 4, "_GLOBAL_OFFSET_TABLE_", lambda v: v.B + v.A - v.P),
    29: ("GOTPC64", 8, "_GLOBAL_OFFSET_TABLE_", lambda v: v.B + v.A - v.P),
    31: ("PLTOFF64", 8, "function", lambda v: v.S + v.A - v.B),
    32: ("SIZE32", 4, "data", lambda v: 24 + v.A),
    33: ("SIZE64", 8, "data", lambda v: 24 + v.A),
}
SLOTS = {
    3: ("GOT32", 4, lambda v, x: v.B + x - v.A),
    27: ("GOT64", 8, lambda v, x: v.B + x - v.A),
    30: ("GOTPLT64", 8, lambda v, x: v.B + x - v.A),
    9: ("GOTPCREL", 4, lambda v, x: v.P + x - v.A),
    28: ("GOTPCREL64", 8, lambda v, x: v.P + x - v.A),
    41: ("GOTPCRELX", 4, lambda v, x: v.P + x - v.A),
    42: ("REX_GOTPCRELX", 4, lambda v, x: v.P + x - v.A),
    43: ("CODE_4_GOTPCRELX", 4, lambda v, x: v.P + x - v.A),
    46: ("CODE_5_GOTPCRELX", 4, lambda v, x: v.P + x - v.A),
    49: ("CODE_6_GOTPCRELX", 4, lambda v, x: v.P + x - v.A),
}
# Older GNU ld releases do not know the codes for APX instructions.
APX = (43, 46, 49)
NARROW = (10, 11, 12, 14)
ADDENDS = (0, 8, -8)
FORMATS = {1: "<b", 2: "<h", 4: "<i", 8: "<q"}

# Dynamic codes, retired codes and unassigned numbers. The descriptors in
# EVEX instructions (48 and 51) have no local-exec form.
REJECTED = (5, 6, 7, 8, 16, 36, 37, 38, 39, 40, 48, 51, 52, 200)


class Values:
    def __init__(self, **values):
        self.__dict__.update(values)


def patch(path, codes, table):
    """Replace the codes of one table's rows, in order, so that the test
    does not depend on the names an assembler version knows."""
    data = bytearray(Path(path).read_bytes())
    [header] = named_sections(data, table)
    offset, size = struct.unpack_from("<QQ", data, header+24)
    require(size == 24*len(codes), (table, "relocation count"))
    for i, code in enumerate(codes):
        struct.pack_into("<I", data, offset + 24*i + 8, code)
    Path(path).write_bytes(data)
    return path


def fields():
    for code, (name, width, target, value) in CODES.items():
        for addend in ADDENDS:
            yield code, name, width, target, addend, value, None
    for code, (name, width, slot) in SLOTS.items():
        yield code, name, width, "data", 0, None, slot


def table_object(name, skip=()):
    rows = [row for row in fields() if row[0] not in skip]
    body = "\n".join(f"f{i}: .reloc ., R_X86_64_NONE, {target or f'f{i}'}{addend:+d}\n .zero 8"
                     for i, (_, _, _, target, addend, _, _) in enumerate(rows))
    path = assemble(name, f"""
        .globl _start,data,function,thread
        _start: mov $42,%edi; mov $60,%eax; syscall
        .type function,@function
        function: ret
        .globl constant
        .set constant,40
        .section .codes,"aw"
        .balign 8
        {body}
        .data
        .balign 16
        .type data,@object
        data: .quad 1,2,3
        .size data,24
        .section .tdata,"awT",@progbits
        .balign 32
        .zero 16
        .type thread,@tls_object
        thread: .quad 7
        .size thread,8
    """)
    return patch(path, [code for code, *_ in rows], ".rela.codes"), rows


def inspect(path, rows, skip=()):
    data = Path(path).read_bytes()
    syms = symbols(path)
    _, _, _, total, align = tls_header(data)
    [index] = [i for i, row in enumerate(rows) if row[0] == 29 and row[4] == 0]
    address = syms[f"f{index}"][0]
    base = address + struct.unpack_from("<q", data, at(data, address))[0]
    for i, (code, name, width, target, addend, value, slot) in enumerate(rows):
        place = syms[f"f{i}"][0]
        if code in skip:
            continue
        symbol = place if target is None else base if target.startswith("_") else syms[target][0]
        v = Values(S=symbol, A=addend, P=place, B=base, T=0, TP=(total + align-1) // align * align)
        pos = at(data, place)
        found, = struct.unpack_from(FORMATS[width], data, pos)
        if value:
            require(found == value(v), (path, name, addend, found, value(v)))
        else:
            word = struct.unpack_from("<Q", data, at(data, slot(v, found)))[0]
            require(word == symbol, (path, name, "slot", hex(word)))
        require(not any(data[pos+width:pos+8]), (path, name, "wrote past the field"))
    return data


def accepted(ref, producers):
    full = table_object("codes")
    # The other linkers reject these in a PIE even for a constant.
    portable = table_object("portable", NARROW)
    for mode in ([], ["-static-pie"]):
        for relax in ("--relax", "--no-relax"):
            obj, rows = full
            args = [*mode, relax, obj]
            out = Path("reference" + "".join(mode) + relax)
            run(ref, "-o", out, *args)
            run(ref, "--check", out, *args)
            execute(out, 42)
            data = inspect(out, rows)
            _, start, size = section(data, ".codes")
            damage(ref, args, data, start, start+size-9)
            obj, rows = portable if mode else full
            for label, linker in producers.items():
                other = Path(label + "".join(mode) + relax)
                pie = ["-pie", "--no-dynamic-linker"] if mode else []
                run(*linker, "-static", *pie, relax, "-o", other, obj)
                execute(other, 42)
                inspect(other, rows, APX if label == "gnu" else ())


def rejected(ref, linkers):
    for code in REJECTED:
        path = assemble("bad", """
            .globl _start,target
            _start: ret
            .section .codes,"aw"
            .reloc ., R_X86_64_NONE, target
            .zero 8
            .section .tdata,"awT",@progbits
            .type target,@tls_object
            target: .quad 0
        """ if code in (16, 36, 48, 51) else """
            .globl _start,target
            _start: ret
            .section .codes,"aw"
            .reloc ., R_X86_64_NONE, target
            .zero 8
            target: .quad 0
        """)
        patch(path, [code], ".rela.codes")
        run(ref, "-o", "none", path, failure="uncaught exception")
        for linker in linkers:
            run(*linker, "-static", "-o", "none", path, failure="")
        require(not Path("none").exists(), ("accepted relocation", code))


def optional_calls(ref, producers):
    """A guarded call to an absent function in a PIE keeps address zero."""
    obj = assemble("optional", """
        .globl _start
        .weak hook
        _start:
            mov hook@GOTPCREL(%rip),%rax
            test %rax,%rax
            je skip
        site: call hook@PLT
        skip:
            mov $42,%edi
            mov $60,%eax
            syscall
        .data
        offset: .reloc ., R_X86_64_NONE, hook
        .quad 0
        base: .reloc ., R_X86_64_NONE, _GLOBAL_OFFSET_TABLE_
        .quad 0
    """)
    patch(obj, [31, 29], ".rela.data")
    args = ["-static-pie", obj]
    run(ref, "-o", "optional", *args)
    run(ref, "--check", "optional", *args)
    images = {"reference": Path("optional")}
    for label, linker in producers.items():
        if label != "gnu":  # GNU ld names its PLT header instead of zero.
            images[label] = Path("optional-" + label)
            run(*linker, "-static", "-pie", "--no-dynamic-linker", "-o", images[label], obj)
    for path in images.values():
        execute(path, 42)
        data = path.read_bytes()
        syms = symbols(path)
        site, offset, base = (syms[n][0] for n in ("site", "offset", "base"))
        call, = struct.unpack_from("<i", data, at(data, site)+1)
        require(site + 5 + call == 0, (path, "call target"))
        x, y = struct.unpack_from("<qq", data, at(data, offset))
        require(x + base + y == 0, (path, "offset from the table"))
    for row, reason in ((2, "PC-relative use of a fixed address"),
                        (25, "fixed address relative to GOT")):
        obj = assemble("data-use", """
            .globl _start
            .weak hook
            _start: ret
            .data
            .reloc ., R_X86_64_NONE, hook
            .quad 0
        """)
        patch(obj, [row], ".rela.data")
        run(ref, "-o", "none", "-static-pie", obj, failure=reason)
    # Nothing can unprotect the page before a static PIE relocates itself.
    obj = assemble("read-only", '.globl _start; _start: ret; .section .fixed,"a"; .quad _start')
    run(ref, "-o", "none", "-static-pie", obj, failure="needs a writable pointer")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference")
    parser.add_argument("--bald")
    args = parser.parse_args()
    ref = Path(args.reference).absolute()
    producers = static_producers(args.bald and Path(args.bald).absolute())
    with tempfile.TemporaryDirectory() as directory, chdir(directory):
        accepted(ref, producers)
        rejected(ref, [linker for label, linker in producers.items() if label != "gnu"])
        optional_calls(ref, producers)
    print("PASS: x86-64 relocation codes")


if __name__ == "__main__":
    main()
