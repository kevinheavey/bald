"""Inspect static x86-64 IFUNC calls. Run with the path to a built bald binary."""

from contextlib import chdir
from pathlib import Path
import struct
import sys
import tempfile

from link_reference_tools import assemble, at, require, run, symbol_table_header, symbols


NAMES = ("base", "native", "priv", "first", "second")


def inputs(order, direct, extra):
    calls = "\n".join(f"call {name}" for name in order)
    address = "lea base(%rip), %rax" if direct else ""
    # Keep the resolver away from the start of its section. The two
    # controls use that same input offset in a different section or file.
    source = f"""
        .globl _start, base, native
        .text
        _start:
        {calls}
        {address}
        ret
        .section .text.pick,"ax"
        nop
        pick:
        lea impl(%rip), %rax
        ret
        impl: ret
        .type base,@gnu_indirect_function
        .set base,pick
        .type native,@gnu_indirect_function
        .set native,pick
        .type priv,@gnu_indirect_function
        .set priv,pick
    """
    objects = []
    if extra:
        source += resolver("other", "section")
        objects.append(assemble("remote", resolver("pick", "file")))
    objects.insert(0, assemble("calls", source))
    return [*objects, "--defsym=first=base", "--defsym=second=first"]


def resolver(section, name):
    return f"""
        .section .text.{section},"ax"
        nop
        pick_{name}:
        lea impl_{name}(%rip), %rax
        ret
        impl_{name}: ret
        .globl {name}
        .type {name},@gnu_indirect_function
        .set {name},pick_{name}
    """


def branch(image, pc, opcode):
    off = at(image, pc)
    require(image.startswith(opcode, off), (hex(pc), image[off:off+6]))
    delta, = struct.unpack_from("<i", image, off + len(opcode))
    return pc + len(opcode) + 4 + delta


def inspect(path, order, direct, groups, reference):
    image = path.read_bytes()
    names = symbols(path)
    rows = {}
    _, headers = symbol_table_header(image)
    for header in headers:
        kind, = struct.unpack_from("<I", image, header+4)
        if kind == 4:  # SHT_RELA
            offset, size = struct.unpack_from("<QQ", image, header+24)
            for slot, info, addend in struct.iter_unpack("<QQq", image[offset:offset+size]):
                require(info == 37 and slot not in rows, (path, slot, info))
                rows[slot] = addend

    # Decode each E8 call and the FF 25 indirect jump at its destination.
    # Match the word to an IRELATIVE by address, independently of row order.
    start = names["_start"][0]
    stubs = {k: branch(image, start+5*i, b"\xe8") for i, k in enumerate(order)}
    slots = {k: branch(image, stub, b"\xff\x25") for k, stub in stubs.items()}
    require(set(slots.values()) == rows.keys(), (path, slots, rows))
    for view in (stubs, slots):
        actual = {frozenset(k for k in order if view[k] == v) for v in view.values()}
        require(actual == set(map(frozenset, groups)), (path, view, groups))
    if direct:
        addr = branch(image, start+5*len(order), b"\x48\x8d\x05")
        require(addr == stubs["base"], (path, addr, stubs))

    for key, slot in slots.items():
        pick = "pick" if key in NAMES else f"pick_{key}"
        expected = names[pick][0]
        if reference == "ld.lld" and key in ("first", "second"):
            # LLD 22 can use the section base for a --defsym IRELATIVE.
            # Report that observation separately from the slot count.
            require(rows[slot] in (expected, expected-1), (path, key, rows[slot], expected))
            print(path, key, "resolver delta", rows[slot] - expected)
        else:
            require(rows[slot] == expected, (path, key, rows[slot], expected))
    print(path, len(rows), "slots for", *order, "with address" if direct else "calls only")


def check(bald):
    for direct, extra in [(False, False), (False, True), (True, True)]:
        controls = ("section", "file") if extra else ()
        keys = NAMES + controls
        for order in [keys, keys[::-1]]:
            args = inputs(order, direct, extra)
            for flavor in ("ld.bfd", "ld.lld"):
                if not extra:
                    path = Path(flavor + ".elf")
                    run(flavor, "-static", "-o", path, *args)
                    inspect(path, order, direct, [(k,) for k in keys], flavor)
                path = Path("bald-" + flavor + ".elf")
                run(bald, "--flavor", flavor, "-static", "-o", path, *args)
                groups = [NAMES]
                if flavor == "ld.lld" and not direct:
                    groups = [("base", "first", "second"), ("native",), ("priv",)]
                inspect(path, order, direct, groups + [(k,) for k in controls], None)


if __name__ == "__main__":
    linker = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as folder, chdir(folder):
        check(linker)
