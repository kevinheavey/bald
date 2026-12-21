"""GC ties ordinary ELF section groups together without suppressing namesakes."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, at, named_sections, require, run, symbol_table, symbols


def group(name, comdat=False):
    tag = "shared_signature" + (",comdat" if comdat else "")
    return assemble("group-" + name, f"""
        .section .rodata.{name},"aG",@progbits,{tag}
        .global value_{name}
        value_{name}: .long 21
        .section .data.{name},"awG",@progbits,{tag}
        .global ptr_{name}
        ptr_{name}: .quad outside_{name}
        .section .data.more_{name},"aw",@progbits
        .global outside_{name}
        outside_{name}: .long 21
    """)


def check_members(path, live, dead):
    names = symbols(path)
    data = path.read_bytes()
    for name in live:
        require("value_" + name in names, (path, name))
        ptr = at(data, names["ptr_" + name][0])
        target, = struct.unpack_from("<Q", data, ptr)
        require(target == names["outside_" + name][0], (path, name, target))
        require(struct.unpack_from("<I", data, at(data, target))[0] == 21, (path, name))
    for name in dead:
        for prefix in ("value_", "ptr_", "outside_"):
            require(prefix + name not in names, (path, name, prefix))


def malformed(ref, start, obj):
    data = bytearray(Path(obj).read_bytes())
    sh, = named_sections(data, ".group")
    off, = struct.unpack_from("<Q", data, sh+24)
    bad = Path("invalid-group.o")
    for pos, value, message in [
        (off, 2, "invalid ELF section group"),
        (off, 3, "invalid ELF section group"),
        (sh+44, 0xffffffff, "bad group signature"),
        (off+4, 0xffffffff, "bad member"),
        (off+4, struct.unpack_from("<I", data, off+8)[0], "invalid group membership"),
    ]:
        change = data.copy()
        struct.pack_into("<I", change, pos, value)
        bad.write_bytes(change)
        run(ref, "-o", "bad-group", start, bad, failure=message)
    require(not Path("bad-group").exists(), "invalid group left an executable")


def section_signatures(ref, producers):
    # GAS represents a section serving as its own signature by an
    # STT_SECTION with st_name == 0. Different such rows still have names.
    def record(label, section, symbol, value):
        return assemble(label, f"""
            .section {section},"aG",@progbits,{section},comdat
            .global {symbol}
            .type {symbol},@object
            {symbol}: .long {value}
        """)

    first = record("base-a", ".stapsdt.base", "choice", 40)
    other = record("base-b", ".stapsdt.base", "choice", 11)
    extra = record("base-c", ".rodata.more", "more", 2)
    start = assemble("select-base", """
        .global _start
        _start: mov choice(%rip),%edi; add more(%rip),%edi; mov $60,%eax; syscall
    """)
    run("ar", "rcs", "section-keys.a", first, other, extra)
    for label, inputs, code in [
        ("first", [start, first, other, extra], 42),
        ("second", ["--gc-sections", start, other, extra, first], 13),
        ("lazy", [start, "section-keys.a"], 42),
        ("whole", [start, "--whole-archive", "section-keys.a", "--no-whole-archive"], 42),
    ]:
        for _, out in images(ref, producers, "signature-"+label, inputs, code):
            stripped(ref, out, inputs)

    data = bytearray(Path(first).read_bytes())
    group_header, = named_sections(data, ".group")
    ordinal, = struct.unpack_from("<I", data, group_header+44)
    sym = symbol_table(data)[0] + ordinal*24
    require(struct.unpack_from("<IB", data, sym) == (0, 3), "missing section signature")
    for field, value in [(sym+4, 0), (sym+6, 0), (sym+8, 1), (sym+16, 1)]:
        broken = data.copy()
        broken[field] = value
        Path("bad-key.o").write_bytes(broken)
        run(ref, "-o", "bad-group", start, "bad-key.o", extra, failure="signature")


def check_groups(ref, producers):
    a, b, dead = (group(name) for name in ("a", "b", "dead"))
    c = group("c", comdat=True)
    pair = assemble("group-pair", """
        .global _start
        _start: mov value_a(%rip),%edi; add value_b(%rip),%edi; mov $60,%eax; syscall
    """)
    mixed = assemble("group-mixed", """
        .global _start
        _start: mov value_a(%rip),%edi; add value_c(%rip),%edi; mov $60,%eax; syscall
    """)
    single = assemble("group-single", """
        .global _start
        _start: mov ptr_a(%rip),%rax; mov (%rax),%edi; add value_a(%rip),%edi
                mov $60,%eax; syscall
    """)
    run("ar", "rcs", "groups.a", dead, a, b)
    run("ar", "rcsT", "groups-thin.a", a, dead, b)
    for case, inputs, live in [
        ("all", [pair, a, b, dead], ["a", "b", "dead"]),
        ("gc", ["--gc-sections", pair, a, dead, b], ["a", "b"]),
        ("archive", [pair, "groups.a"], ["a", "b"]),
        ("thin", ["--gc-sections", pair, "groups-thin.a"], ["a", "b"]),
        ("first", ["--gc-sections", mixed, a, c], ["a", "c"]),
        ("last", ["--gc-sections", mixed, c, a], ["a", "c"]),
        ("one", ["--gc-sections", single, "groups-thin.a"], ["a"]),
    ]:
        for tool, path in images(ref, producers, "group-" + case, inputs, 42):
            check_members(path, live, {"a", "b", "c", "dead"}.difference(live))
            if case == "one":
                stripped(ref, path, inputs)
            if case == "gc" and tool == ref:
                # Only the sibling's relocation reaches the outside word.
                data = bytearray(path.read_bytes())
                data[at(data, symbols(path)["outside_a"][0])] ^= 1
                bad = Path("corrupt-group")
                bad.write_bytes(data)
                run(ref, "--audit", bad, *inputs, failure="observed bytes")
    malformed(ref, single, a)
    section_signatures(ref, producers)
    print("Ordinary section group selection, GC and COMDAT isolation passed")
