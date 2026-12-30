"""Link real x86-64 objects from scratch and check alternate ELF layouts and damage."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import struct
import subprocess
import tempfile

from link_reference_selection import (
    archive_symbols, check_common_members, check_grouped_member, check_interleaved,
    common_members, grouped_member, interleaved_symbols,
)
from link_reference_slots import (
    check_eager_symbols, check_packed_symbols, check_single_globals, check_zero_slots,
    eager_symbols, packed_symbols, single_globals, zero_slots,
)
from link_reference_spared import check_spared
from link_reference_static import check_static
from link_reference_extended import check_extended
from link_reference_bss_load import check_bss_load
from link_reference_notes import check_notes
from link_reference_catalogue import check_catalogue
from link_reference_bsd import check_bsd
from link_reference_padding import check_padding
from link_reference_link_order import check_link_order
from link_reference_live import check_live
from link_reference_rust_archive import check_rust_archive
from link_reference_lazy import check_lazy
from link_reference_versions import check_versions
from link_reference_crel import check_crel
from link_reference_excluded import check_excluded
from link_reference_groups import check_groups
from link_reference_linkonce import check_linkonce
from link_reference_mixed import check_mixed
from link_reference_properties import check_properties
from link_reference_empty_symbols import check_empty_symbols
from link_reference_common_types import check_common_types
from link_reference_large_common import check_large_common
from link_reference_bindings import check_bindings
from link_reference_localized import check_localized
from link_reference_local_rows import check_local_rows
from link_reference_empty_local import check_empty_local
from link_reference_anonymous import check_anonymous, check_section_anchors
from link_reference_boundaries import check_boundaries
from link_reference_frame_end import check_frame_end
from link_reference_got_arrays import check_got_arrays
from link_reference_got_bounds import check_got_bounds
from link_reference_got_merge import check_got_merge
from link_reference_init_anchor import check_init_anchor
from link_reference_iplt import check_iplt
from link_reference_handle import check_handle
from link_reference_modes import check_modes
from link_reference_shared_code import check_shared_code
from link_reference_sharing import check_sharing
from link_reference_string_units import check_string_units
from link_reference_pooling import check_pooling
from link_reference_dense import check_dense
from link_reference_relocated_constants import check_relocated_constants
from link_reference_subranges import check_subranges
from link_reference_sections import check_sections
from link_reference_absent import check_absent
from link_reference_weak_dynamic import check_weak_dynamic
from link_reference_weak_load import check_weak_load
from link_reference_direct_load import check_direct_load
from link_reference_entities import check_entities
from link_reference_arrays import check_arrays
from link_reference_startup import check_startup
from link_reference_ordinary import check_ordinary
from link_reference_narrow import check_narrow
from link_reference_readonly_zero import check_readonly_zero
from link_reference_defining import check_defining
from link_reference_indexed_slots import check_indexed_slots
from link_reference_partition import check_partition
from link_reference_tools import (
    assemble, at, execute, named_sections, require, run, symbol_table, symbol_table_header, symbols, sym64,
)


def redirect_symbol(data, name, address):
    """Change only one symbol-table value in an ELF64 file."""
    offset, length, names = symbol_table(data)
    for pos in range(offset, offset+length, 24):
        start = names + struct.unpack_from("<I", data, pos)[0]
        if data[start:data.index(0, start)] == name.encode():
            struct.pack_into("<Q", data, pos+8, address)
            return
    raise AssertionError(f"missing {name}")


def archive_policies(ref, producers, start, initialized, weak_data, larger):
    """Use the same objects and change only the policy for tentative names."""
    regular = assemble("common-use", """
        .comm total,4,4
        .global _start
        _start: movzbl total(%rip),%edi; mov $60,%eax; syscall
    """)
    routine = assemble("common-function", """
        .global total
        .type total,@function
        total: ret
        .size total,.-total
    """)
    member = assemble("member-common", """
        .comm total,4,4
        .global choose
        choose: movzbl total(%rip),%eax; ret
    """)
    bfd = [["ld.bfd"]]
    lld = []
    if len(producers) > 1:
        [_, bald] = producers
        gnu = Path("ld.bfd").absolute()
        gnu.symlink_to(bald.resolve())
        bfd.append([gnu, "--no-incremental"])
        lld.append([bald, "--no-incremental"])
    policies = [
        (["--fortran-common", "--no-fortran-common"], lld),
        (["--no-fortran-common", "--fortran-common"], [cmd+["--fortran-common"] for cmd in lld]),
        (["--archive-mode=gnu"], bfd),
    ]
    built = external = rejected = 0
    for label, caller, members, statuses in [
        ("upgrade", regular, [initialized], [0, 15, 15]),
        ("weaker", regular, [weak_data], [0, 0, 0]),
        ("function", regular, [routine], [0, 195, 0]),
        ("skip-function", regular, [routine, initialized], [0, 195, 15]),
        ("skip-weak", regular, [weak_data, larger, initialized], [0, 15, 15]),
        ("backward", start, [initialized, member], [0, 0, 15]),
        ("forward", start, [member, initialized], [0, 15, 15]),
    ]:
        archive = "policy-"+label+".a"
        run("ar", "rcs", archive, *members)
        for index, ((options, linkers), code) in enumerate(zip(policies, statuses, strict=True)):
            image = Path(f"policy-{label}-{index}")
            inputs = [*options, caller, archive]
            run(ref, "-o", image, *inputs)
            run(ref, "--check", image, *inputs)
            run(ref, "--audit", image, *inputs)
            execute(image, code)
            repeat = image.with_suffix(".repeat")
            run(ref, "-o", repeat, *inputs)
            require(repeat.read_bytes() == image.read_bytes(), (image, "unstable extraction"))
            built += 1
            for n, linker in enumerate(linkers):
                alternate = image.with_suffix(f".alt{n}")
                run(*linker, "-static", "--build-id=none", "-o", alternate, caller, archive)
                execute(alternate, code)
                run(ref, "--audit", alternate, *inputs)
                external += 1
            if code:
                run(ref, "--check", image, "--no-fortran-common", caller, archive,
                    failure="image does not satisfy")
                rejected += 1
    # In map order, the first definition upgrades COMMON before a
    # later member must be pulled for a different undefined name.
    other = assemble("other-use", ".data\n.global different\ndifferent: .quad other")
    second = assemble("second-data", """
        .data
        .global other,total
        total: .long 8
        other: .long 11
    """)
    run("ar", "rcs", "conflict.a", initialized, second)
    for options, _ in policies[1:]:
        run(ref, "-o", "rejected", *options, regular, other, "conflict.a", failure="duplicate definition")
        require(not Path("rejected").exists(), "an archive collision left an image")
        rejected += 1
    # Unbracketed archives in GNU mode need a second appearance of
    # left.a. A group can find leaf without repeating the archive.
    for label, args, code in [
        ("repeat", [start, "left.a", "right.a", "left.a"], 29),
        ("group", [start, "--start-group", "left.a", "right.a", "--end-group"], 29),
        ("later", ["single.a", start, "lib.a"], 42),
    ]:
        image = Path("gnu-"+label)
        inputs = ["--archive-mode=gnu", *args]
        run(ref, "-o", image, *inputs)
        run(ref, "--check", image, *inputs)
        run(ref, "--audit", image, *inputs)
        execute(image, code)
        repeat = image.with_suffix(".repeat")
        run(ref, "-o", repeat, *inputs)
        require(repeat.read_bytes() == image.read_bytes(), (image, "unstable extraction"))
        built += 1
        for n, linker in enumerate(bfd):
            alternate = image.with_suffix(f".alt{n}")
            run(*linker, "-static", "--build-id=none", "-o", alternate, *args)
            execute(alternate, code)
            run(ref, "--audit", alternate, *inputs)
            external += 1
    return built, external, rejected


def check_gaps(data, case):
    """Locate bytes between tables and contributions using only ELF offsets."""
    phoff, shoff = struct.unpack_from("<QQ", data, 32)
    phentsize, phnum, shentsize, shnum = struct.unpack_from("<HHHH", data, 54)
    occupied = [(0, 64), (phoff, phoff+phentsize*phnum), (shoff, shoff+shentsize*shnum)]
    for row in range(1, shnum):
        header = shoff + shentsize*row
        kind, = struct.unpack_from("<I", data, header+4)
        start, length = struct.unpack_from("<QQ", data, header+24)
        if kind != 8 and length:
            occupied.append((start, start+length))
    cursor = 0
    gaps = []
    for start, end in sorted(occupied):
        require(cursor <= start <= end <= len(data), (case, "overlapping file regions"))
        if start > cursor:
            require(not any(data[cursor:start]), (case, "nonzero padding", cursor, start))
            gaps.append((cursor, start))
        cursor = end
    require(cursor == len(data), (case, "unexpected trailer"))
    return gaps


def frame_object(path, opt, source):
    run("gcc", opt, "-c", "-fasynchronous-unwind-tables", "-fcf-protection=none",
        "-fno-stack-protector", "-x", "c", "-", "-o", path, source=source)


def cfi_cases():
    two = assemble("two", """
        .section .text.caller,"ax",@progbits
        .global choose
        choose:
          .cfi_startproc
          jmp cfi_leaf
          .cfi_endproc
        .section .text.leaf,"ax",@progbits
        .global cfi_leaf
        cfi_leaf:
          .cfi_startproc
          mov $41,%eax
          ret
          .cfi_endproc
    """)
    discarded = assemble("discarded-frame", """
        .global unused
        unused:
          .cfi_startproc
          ret
          .cfi_endproc
    """)
    run("ar", "rcs", "unwind.a", two)
    frame_object("frames.o", "-O2", "int cfi_other(void){return 11;} int choose(void){return 33;}")
    return two, discarded


def frame_programs(ref, start):
    """Exercise longer CFA programs in separate sections in both file orders."""
    frame_object("caller-cfi.o", "-O0", """
        extern int cfi_helper(int);
        int choose(void) {
            volatile int n = 5;
            return cfi_helper(n) + 3;
        }
    """)
    frame_object("callee-cfi.o", "-O0", "int cfi_helper(int n) { return 2*n; }")
    pair = [("caller-cfi.o", "choose"), ("callee-cfi.o", "cfi_helper")]
    for index, objects in enumerate([pair, pair[::-1]]):
        inputs = ["--gc-sections", start, *(path for path, _ in objects)]
        path = Path(f"unwind-{index}")
        run(ref, "-o", path, *inputs)
        run(ref, "--check", path, *inputs)
        run(ref, "--audit", path, *inputs)
        execute(path, 13)
        repeat = path.with_suffix(".repeat")
        run(ref, "-o", repeat, *inputs)
        data = path.read_bytes()
        require(data == repeat.read_bytes(), "unstable frame layout")
        names = symbols(path)
        for (obj, name), h in zip(objects, named_sections(data, ".eh_frame"), strict=True):
            raw = Path(obj).read_bytes()
            [section] = named_sections(raw, ".eh_frame")
            src, count = struct.unpack_from("<QQ", raw, section+24)
            base, off, size = struct.unpack_from("<QQQ", data, h+16)
            require(size == count and at(data, base) == off, "wrong unwind mapping")
            field = off+32
            pc = base+32 + struct.unpack_from("<i", data, field)[0]
            require(pc == names[name][0], (name, "wrong frame start"))
            require(data[off:field] == raw[src:src+32] and
                    data[field+4:off+size] == raw[src+36:src+size], "CFI program changed")
    return 2


def frame_checks(ref, start, two, inputs):
    # Vary both the record format and the correspondence to relocation rows.
    original = Path(two).read_bytes()
    [frame] = named_sections(original, ".eh_frame")
    [rela] = named_sections(original, ".rela.eh_frame")
    f = struct.unpack_from("<Q", original, frame+24)[0]
    r = struct.unpack_from("<Q", original, rela+24)[0]
    rejected = 0
    for pos, fmt, val in [
        (f+16, "B", 0x13), (f+24, "I", 12), (f+24, "I", 0xffffffff),
        (f+28, "I", 32), (f+36, "I", 0x7fffffff), (f+40, "B", 0x7f), (f+48, "I", 28),
        (r, "Q", 31), (r+8, "I", 4), (r+12, "I", 0),
        (r+16, "Q", 1), (r+16, "Q", (1 << 64)-1), (r+24, "Q", 32),
    ]:
        bad = bytearray(original)
        struct.pack_into("<"+fmt, bad, pos, val)
        require(bad != original, "unchanged unwind control")
        Path("broken.o").write_bytes(bad)
        run(ref, "-o", "rejected", start, "broken.o", failure="unwind record")
        require(not Path("rejected").exists(), "bad frame left an image")
        rejected += 1

    # RELA ignores the old contents of its field. An empty range and
    # augmentation data without a described pointer are also valid.
    for i, (pos, fmt, val) in enumerate([(f+32, "I", 1), (f+36, "I", 0), (f+40, "B", 1)]):
        unusual = bytearray(original)
        struct.pack_into("<"+fmt, unusual, pos, val)
        name = f"unusual-frame-{i}"
        Path(name+".o").write_bytes(unusual)
        run(ref, "-o", name, *(name+".o" if str(x) == str(two) else x for x in inputs))
        execute(Path(name), 41)

    data = Path("frames").read_bytes()
    [section] = named_sections(data, ".eh_frame")
    base, off, size = struct.unpack_from("<QQQ", data, section+16)
    require(at(data, base) == off and size == 64, "wrong frame extent")
    names = symbols("frames")
    for addr, name in [(32, "choose"), (52, "cfi_leaf")]:
        pc = base + addr + struct.unpack_from("<i", data, off+addr)[0]
        require(pc == names[name][0], "wrong FDE initial PC")
    for i in [0, 16, 24, 28, 32, 36, 40, 48, 52, 56, 63]:
        damaged = bytearray(data)
        damaged[off+i] ^= 1
        Path("broken").write_bytes(damaged)
        run(ref, "--check", "broken", *inputs, failure="image does not satisfy")
        run(ref, "--audit", "broken", *inputs, failure="observed bytes")
        rejected += 1

    # Only the record for the surviving code should remain.
    mixed = assemble("mixed-frame", """
        .section .text.choose,"ax",@progbits
        .global choose
        choose:
          .cfi_startproc
          ret
          .cfi_endproc
        .section .text.dropped,"ax",@progbits
        .global dropped
        dropped:
          .cfi_startproc
          ret
          .cfi_endproc
    """)
    run(ref, "-o", "mixed-live", "--gc-sections", start, mixed)
    run(ref, "--check", "mixed-live", "--gc-sections", start, mixed)
    require("dropped" not in symbols("mixed-live"), "frame kept discarded code")
    return rejected


def stripped_checks(ref, case, path, inputs, expected):
    # The chain traverses PC32, absolute, signed, PC64 and PLT32 fields
    # before reaching BSS. The COMMON case also checks both SIZE widths.
    if case not in {"chain", "zero-fill", "common-aligned", "unaligned", "eager-symbols",
                    "zero-slots-dropped", "zero-slots-kept",
                    "packed-symbols", "single-globals", "archive-symbols", "merged-archive", "interleaved",
                    "group-member", "state", "collect", "rescan", "boot-archive"}:
        return 0
    out = Path("stripped")
    run("strip", "--strip-all", "-o", out, path)
    execute(out, expected)
    run(ref, "--audit-stripped", out, *inputs)
    run(ref, "--audit", out, *inputs, failure="expected one symbol table")

    # Remove even the section directory and names. Leave only the ELF
    # header, program headers and the file extents of the load segments.
    data = bytearray(out.read_bytes())
    entry, phoff = struct.unpack_from("<QQ", data, 24)
    count = struct.unpack_from("<H", data, 56)[0]
    end = phoff + count*56
    entry_flags = None
    for p in range(phoff, end, 56):
        kind, _, off, addr, _, size = struct.unpack_from("<IIQQQQ", data, p)
        if kind == 1:
            end = max(end, off + size)
            if addr <= entry < addr + size:
                entry_flags = p+4
    require(entry_flags is not None, "entry outside file-backed loads")
    struct.pack_into("<Q", data, 40, 0)
    struct.pack_into("<HHH", data, 58, 0, 0, 0)
    del data[end:]
    out.write_bytes(data)
    execute(out, expected)
    run(ref, "--audit-stripped", out, *inputs)
    for i in [at(data, entry), entry_flags]:
        damaged = data.copy()
        damaged[i] ^= 1
        out.write_bytes(damaged)
        run(ref, "--audit-stripped", out, *inputs, failure="observed bytes")
    rejected = 3
    if case == "chain":
        # The seed must subtract the nonzero input symbol offset. Without
        # the entry point no label or section name is available to help.
        require(data[at(data, entry-1)] == 0x90, "missing pre-entry code")
        for offset, fmt, value in [(24, "Q", 0), (32, "Q", len(data)), (56, "H", 65535)]:
            damaged = data.copy()
            struct.pack_into("<" + fmt, damaged, offset, value)
            out.write_bytes(damaged)
            run(ref, "--audit-stripped", out, *inputs, failure="cannot locate")
            rejected += 1
    return rejected


def check(ref, producers):
    start = assemble("start", """
        .global _start
        _start: call choose
          mov %eax,%edi
          mov $60,%eax
          syscall
    """)

    def provider(name, n, binding=".global", sect=".text"):
        return assemble(name, f"""
            {sect}
            {binding} choose
            .local provider_{name}
            provider_{name}:
            .type choose,@function
            choose: mov ${n},%eax
                    ret
            .size choose,.-choose
        """)

    weak = provider("weak", 11, ".weak")
    other = provider("other", 13, ".weak")
    strong = provider("strong", 17)
    group = '.section .text.choose,"axG",@progbits,choose,comdat'
    first = provider("first", 19, sect=group)
    second = provider("second", 23, sect=group)
    fields = assemble("fields", """
        .section .text.pick,"ax",@progbits
        .global choose
        choose: mov $answer,%rdx
          mov answer(%rip),%eax
          ret
        .section .rodata.ans,"a",@progbits
        .balign 64
        .global answer
        answer: .long 42
        .data
        .global saved
        saved: .quad choose
          .quad answer - .
          .long choose
    """)
    # Include duplicate zero-width rows at the end of the section, a
    # marker over a live field, and a data section with no actual fixup.
    marked_code = """
        .global choose
        .type choose,@function
        choose:
        .reloc ., R_X86_64_NONE
          mov answer(%rip),%eax
        .reloc choose+2, R_X86_64_NONE, 23
          ret
        .reloc ., R_X86_64_NONE
        .reloc ., R_X86_64_NONE
        .size choose,.-choose
        .section .rodata.none,"a",@progbits
        .global answer
        answer:
        .reloc ., R_X86_64_NONE
          .long 73
    """
    marked = assemble("marked", marked_code)
    unmarked = assemble("unmarked", "\n".join(
        line for line in marked_code.splitlines() if ".reloc" not in line))
    run("ar", "rcs", "marked.a", marked)
    # A NONE has no field, but its symbol still contributes to extraction
    # and the GC graph. Exercise signed addends, repeats, section symbols
    # and a missing weak target.
    marker_code = """
        .globl choose
        .type choose,@function
        choose: mov $73,%eax
          ret
        .size choose,.-choose
        .reloc choose, R_X86_64_NONE, marker_target+23
        .reloc ., R_X86_64_NONE, marker_target
        .weak optional_marker
        .reloc choose, R_X86_64_NONE, optional_marker
    """
    marker_data = """
        .section .rodata.marked,"a",@progbits
        .globl marker_target
        .type marker_target,@object
        .Lsection_target:
        marker_target: .long 12345
        .size marker_target,.-marker_target
        .section .rodata.orphan,"a",@progbits
        .globl marker_orphan
        marker_orphan: .long 42
    """
    named = assemble("named", marker_code)
    marker_def = assemble("marker-def", marker_data)
    run("ar", "rcs", "marked-data.a", marker_def)
    marker_local = assemble("marker-local",
                            marker_code.replace("marker_target+23", ".Lsection_target-5")
                            .replace(", marker_target\n", ", .Lsection_target\n") + marker_data)
    # A marker with no reachable source never roots its target.
    unused_marker = assemble("unused-marker", """
        .section .text.unused,"ax",@progbits
        .globl unused_marker
        unused_marker: ret
        .reloc ., R_X86_64_NONE, marker_target
    """ + marker_data)
    dead = assemble("dead", ".global unused\nunused: ud2")
    run("ar", "rcs", "lib.a", dead, fields)
    caller = assemble("caller", ".global choose\nchoose: jmp leaf")
    leaf = assemble("leaf", ".global leaf\nleaf: mov $29,%eax; ret")
    run("ar", "rcs", "nested.a", leaf, caller, dead)
    assign = assemble("assign", ".global choose\nchoose: mov $setting,%eax; ret")
    # Some GCC builds add an allocated GNU property note by default.
    # Both C inputs must use only ordinary code, data and BSS.
    run("gcc", "-c", "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pie",
        "-fcf-protection=none",
        "-fno-asynchronous-unwind-tables", "-x", "c", "-", "-o", "unit.o",
        source="int choose(void) {return 31;}\n")
    zero = assemble("zero", """
        .section .bss.cache,"aw",@nobits
        .balign 64
        .global storage
        .type storage,@object
        storage: .zero 2097152
        .size storage,.-storage
        .section .text.read,"ax",@progbits
        .global choose
        choose:
          mov storage(%rip),%eax
          add storage+2097148(%rip),%eax
          movl $43,storage+2097148(%rip)
          add storage+2097148(%rip),%eax
          ret
    """)
    auxiliary = assemble("aux", """
        .bss
        .global auxiliary
        auxiliary: .zero 4
    """)
    local = assemble("local", """
        .global choose
        choose:
          call next
          add same(%rip),%eax
          ret
        .data
        .local same, left_value
        left_value:
        same: .long 14
    """)
    sibling = assemble("sibling", """
        .global next
        next: mov same(%rip),%eax
              ret
        .data
        .local same, right_value
        right_value: .long 123
        same: .long 33
    """)
    run("ar", "rcs", "locals.a", sibling, local)
    run("gcc", "-c", "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pie",
        "-fcf-protection=none",
        "-ffunction-sections", "-fdata-sections", "-fno-asynchronous-unwind-tables",
        "-x", "c", "-", "-o", "state.o",
        source="static volatile int x=53, y; int choose(void) { y += x; return y; }")
    packet = assemble("packet", """
        .globl choose, packet
        choose: movzbl packet+9(%rip),%eax
                ret
        .section .rodata.packet,"a",@progbits
        packet:
          .byte 0x81
          .quad choose+5
          .byte 67
          .long choose-.
          .byte 0xfe
    """)

    def grouped(name, value):
        return assemble(name, f"""
            .section .text.choose,"axG",@progbits,choose,comdat
            .global choose
            choose: mov ${value},%eax
                    ret
            .section .rodata.peer,"aG",@progbits,choose,comdat
            .global peer
            peer: .quad outside_{name}
            .section .data.tail,"awG",@progbits,choose,comdat
            .global tail
            tail: .long {value}
            .section .bss.scratch,"awG",@nobits,choose,comdat
            .global scratch
            scratch: .zero 8
            .section .data.outside,"aw",@progbits
            .global outside_{name}
            outside_{name}: .long 990
            .section .text.unused,"axG",@progbits,unused,comdat
            .global unused
            unused: ud2
            .section .data.other,"awG",@progbits,unused,comdat
            .global other
            other: .quad 123
        """)

    blue = grouped("blue", 57)
    red = grouped("red", 61)
    lengths = assemble("lengths", """
        .global choose, widths
        choose: mov $payload@SIZE+1,%eax
                add widths+8(%rip),%eax
                ret
        .section .rodata.widths,"a",@progbits
        widths: .quad payload@SIZE-81
                .long payload@SIZE-2
                .reloc .,R_X86_64_SIZE64,local_size+7
                .quad 0
        .data
        .local local_size
        .type local_size,@object
        local_size: .zero 17
        .size local_size,.-local_size
    """)

    def sized(name, binding, length):
        return assemble(name, f"""
            .data
            {binding} payload
            .type payload,@object
            .local owner_{name}
            owner_{name}:
            payload: .zero {length}
            .size payload,.-payload
        """)

    small = sized("small", ".weak", 5)
    big = sized("big", ".globl", 37)
    run("ar", "rcs", "sizes.a", big)
    common = "mangled_" + "x" * 260
    one, two = common+"a", common+"b"
    ask = assemble("ask", f"""
        .globl choose
        choose: mov {one}(%rip),%eax
                add {two}(%rip),%eax
                ret
    """)
    long_names = assemble("wide", f"""
        .data
        .globl {one},{two}
        {one}: .long 71
        {two}: .long 8
    """)
    run("ar", "rcs", "wide.a", long_names)
    nearby = assemble("nearby", """
        .weak _end_,__stop,__start,__GNU_EH_FRAME_HDRx
        .globl choose
        choose: mov $_end_+19,%eax
                add $__stop+1,%eax
                add $__start+1,%eax
                add $__GNU_EH_FRAME_HDRx+2,%eax
                ret
    """)
    marker = assemble("marker", """
        .weak __dso_handle
        .globl choose
        choose: mov __dso_handle(%rip),%eax
                ret
        .section .data.dead,"aw",@progbits
        .weak __rel_iplt_end
        .quad __rel_iplt_end
    """)
    supplied = assemble("supplied", """
        .data
        .global __dso_handle
        __dso_handle: .long 29
    """)
    optional = assemble("optional", """
        .weak maybe
        .global choose
        choose: lea weak_fields(%rip),%rdx
                mov $maybe@SIZE+17,%eax
                ret
        .data
        .global weak_fields
        weak_fields: .quad maybe+7
                     .long maybe+9
                     .reloc .,R_X86_64_32S,maybe-6
                     .long 0
                     .long maybe - .+3
                     .reloc .,R_X86_64_PLT32,maybe-4
                     .long 0
                     .quad maybe - .+1
                     .long maybe@SIZE+8
                     .quad maybe@SIZE-5
    """)
    available = assemble("available", """
        .data
        .globl maybe,force
        maybe: .zero 13
        .size maybe,.-maybe
        force: .byte 1
    """)
    required = assemble("required", """
        .data
        .globl use_force
        use_force: .quad force
    """)
    missing = assemble("missing", """
        .data
        .globl hard
        hard: .quad maybe
    """)
    run("ar", "rcs", "optional.a", available)
    long_leaf = "a very long leaf file.o"
    long_caller = "long referencing member.o"
    Path(long_leaf).write_bytes(Path(leaf).read_bytes())
    Path(long_caller).write_bytes(Path(caller).read_bytes())
    local_only = assemble("local only", ".local tag\ntag: ret")
    run("ar", "rcs", "long-members.a", long_leaf, local_only, long_caller, dead)
    run("ar", "rcs", "empty.a")
    run("ar", "rcs", "locals-only.a", local_only)
    # Equal-length indexes put the first header at precisely the same
    # offset. Resolving choose must return to the first file for leaf.
    middle = assemble("middle", ".global middle\nmiddle: jmp leaf")
    front = assemble("front", ".global choose\nchoose: jmp middle")
    stop = assemble("stop", ".global stop\nstop: ret")
    run("ar", "rcs", "left.a", front, leaf)
    run("ar", "rcs", "right.a", middle, stop)
    require(Path("left.a").read_bytes()[72:76] == Path("right.a").read_bytes()[72:76],
            "expected equal member offsets in separate archives")
    for path in ["left.a", "long-members.a", "locals-only.a"]:
        Path("sym64-"+path).write_bytes(sym64(path))
    pair = ["left.a", "right.a"]
    pool = ["empty.a", "locals-only.a", *pair, "left.a", "long-members.a"]
    prices = assemble("prices", """
        .globl choose
        choose: mov $price,%eax
          movabs $absolute_fields,%rdx
          ret
        .data
        .global absolute_fields
        absolute_fields:
          .quad price + 2
          .long price - .
          .reloc .,R_X86_64_SIZE32,price+6
          .long 0
          .reloc .,R_X86_64_SIZE64,price+7
          .quad 0
    """)

    def absolute(file, binding, value, length):
        return assemble(file, f"""
            .file "{file}.s"
            {binding} price
            .type price,@object
            .set price,{value}
            .size price,{length}
            .local adjustment_{file}
            .set adjustment_{file},{value}-3
            .type adjustment_{file},@object
            .size adjustment_{file},6
        """)

    quotation = absolute("quote", ".global", 87, 13)
    # Reuse a single global index for 32, 64, PC32 and both SIZE reads.
    # Its address is zero even when GC leaves its definition live.
    zero_quote = absolute("zero_quote", ".global", 0, 23)
    estimate = absolute("estimate", ".weak", 59, 27)
    rejected_quote = absolute("rejected_quote", ".global", 99, 7)
    run("ar", "rcs", "quotes.a", quotation, rejected_quote)
    # GNU as folds repeated definitions. Give the two weak symbol rows
    # a common name after assembly, leaving their distinct values intact.
    twins = Path(assemble("twins", """
        .weak choose, second
        .local selected
        selected:
        choose: mov $41,%eax
                ret
        .size choose,.-choose
        second: mov $47,%eax
                ret
        .size second,.-second
    """))
    blob = twins.read_bytes()
    require(blob.count(b"second\0") == 1, "expected one weak symbol name")
    twins.write_bytes(blob.replace(b"second\0", b"choose\0"))
    # All three slots have identical addresses and sizes. The last
    # one has a different ELF type. Look up the first slot only once.
    identical = Path(assemble("identical", """
        .weak choose, second, third_
        .type choose, @function
        .type second, @function
        .type third_, @object
        choose:
        second:
        third_:
            mov $49,%eax
            ret
        .size choose,.-choose
        .size second,.-second
        .size third_,.-third_
    """))
    blob = identical.read_bytes()
    identical.write_bytes(blob.replace(b"second\0", b"choose\0").replace(b"third_\0", b"choose\0"))
    prices_alias = Path(assemble("prices_alias", """
        .weak price, quote, value
        .type price, @object
        .type quote, @object
        .set price, 59
        .set quote, 59
        .set value, 59
        .size price, 27
        .size quote, 27
        .size value, 27
    """))
    blob = prices_alias.read_bytes()
    prices_alias.write_bytes(blob.replace(b"quote\0", b"price\0").replace(b"value\0", b"price\0"))
    shadow = assemble("shadow", """
        .data
        .local choose
        choose: .long 99
        .global anchor
        anchor: .long 11
    """)
    archived = assemble("archived", """
        .global _start
        _start: mov $60,%eax; mov $41,%edi; syscall
    """)
    run("ar", "rcs", "default.a", archived)
    boot = assemble("boot", """
        .global boot
        boot: mov $60,%eax; mov $45,%edi; syscall
    """)
    run("ar", "rcs", "boot.a", boot)
    custom = assemble("custom", """
        .global _start
        _start: mov $60,%eax; mov $71,%edi; syscall
        .section .text.launch,"ax",@progbits
        .global jump_in
        jump_in: mov $60,%eax; mov $83,%edi; syscall
    """)
    accented = assemble("accented", """
        .global "début"
        "début": mov $60,%eax; mov $44,%edi; syscall
    """)
    forced = assemble("forced", """
        .section .data.extra,"aw",@progbits
        .global invited
        invited: .quad hook
        .section .rodata.hook,"a",@progbits
        .global hook
        hook: .quad 31337
        .section .data.orphan,"aw",@progbits
        .global unused
        unused: .quad 11
    """)
    run("ar", "rcs", "forced.a", forced)
    constants = assemble("constants", """
        .global _start
        _start: mov $60,%eax; mov $base,%edi; add $increment,%edi; syscall
        .data
        .global limits
        limits: .quad ceiling; .quad base@SIZE+4
    """)
    definitions = ["--defsym=base=0x1e", "--defsym=increment=22", "--defsym=ceiling=0xffffffffffffffff"]
    chain = assemble("chain", """
        .globl _start
        nop
        _start: mov .Lfirst(%rip),%rax
                movzbl (%rax),%edi
                mov $60,%eax
                syscall
        .section .data.first,"aw",@progbits
        .Lfirst: .quad .Lsecond+1
        .section .rodata.second,"a",@progbits
        .Lsecond: .byte 88,54
                  .long .Lthird+12
        .section .data.third,"aw",@progbits
        .Lthird: .reloc ., R_X86_64_32S, .Lfourth-1
                 .long 0
        .section .data.fourth,"aw",@progbits
        .Lfourth: .quad .Lfifth-.-15
        .section .rodata.fifth,"a",@progbits
        .Lfifth: .reloc ., R_X86_64_PLT32, .Lsixth-4
                 .long 0
        .section .text.sixth,"ax",@progbits
        .Lsixth: lea .Lzeros(%rip),%rax
                 ret
        .section .bss.anon,"aw",@nobits
        .Lzeros: .zero 80
    """)
    driver = assemble("driver", """
        .global _start
        _start: call message; movzbl (%rax),%edi; mov $60,%eax; syscall
    """)
    run("gcc", "-c", "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pie",
        "-fcf-protection=none", "-ffunction-sections", "-fdata-sections",
        "-fno-asynchronous-unwind-tables", "-x", "c", "-", "-o", "string.o",
        source='const char *message(void) { return "framed output"; }')
    retained = assemble("retained", """
        .section .data.owned,"awR",@progbits
        .globl owner
        owner: .quad payload
        .section .rodata.payload,"a",@progbits
        .globl payload
        payload: .quad 73
        .section .bss.empty,"awR",@nobits
        .globl zeros
        zeros: .zero 33
        .section .text.helper,"axR",@progbits
        .globl helper
        helper: mov $17,%eax;ret
        .section .rodata.loose,"a",@progbits
        .globl unused
        unused: .long 0xbad
    """)
    run("ar", "rcs", "held.a", retained)
    merge = assemble("merge", """
        .section .rodata.words,"aM",@progbits,8
        .balign 8
        .global first_words
        first_words: .quad 78
        .section .rodata.str1.1,"aMS",@progbits,1
        .global locale
        locale: .asciz "static linker"
        .section .rodata.str2.2,"aMS",@progbits,2
        .balign 2
        .global wide
        wide: .short 0x263a, 0x20,0x41,0
        .section .data,"aw",@progbits
        .global tabs
        tabs: .quad first_words, locale+1, wide+4
        .text
        .globl _start
        _start: mov $60,%eax
         mov tabs(%rip),%rdx
         movzbl (%rdx),%edi
         syscall
    """)
    null = assemble("null", """
        .global _start
        _start:
          mov $60,%eax
          mov absolute(%rip),%edi
          syscall
        .data
        .global absolute
        absolute:
            .reloc ., R_X86_64_64, 47
            .quad 0
            .reloc ., R_X86_64_32, 0x12345678
            .long 0
            .reloc ., R_X86_64_32S, -2
            .long 0
            .reloc ., R_X86_64_PC32, -9
            .long 0
            .reloc ., R_X86_64_PC64, 0x123
            .quad 0
            .reloc ., R_X86_64_SIZE32, 33
            .long 0
            .reloc ., R_X86_64_SIZE64, 3
            .quad 0
            .reloc ., R_X86_64_PLT32, 0
            .long 0
    """)

    def check_null(path):
        blob = path.read_bytes()
        base = symbols(path)["absolute"][0]
        values = struct.unpack_from("<QIiiqIQi", blob, at(blob, base))
        require(values == (47, 0x12345678, -2, -9-(base+16), 0x123-(base+20), 33, 3, -(base+40)),
                "wrong STN_UNDEF addend or place")

    tentative = assemble("tentative", """
        .global _start
        _start:
            mov total(%rip),%edi
            add counts(%rip),%edi
            mov $60,%eax
            syscall
        .data
        .global counts
        counts: .long total@SIZE
                .quad total@SIZE-3
                .quad total
    """)
    common_large = assemble("common_large", ".comm total,31,8")
    aligned = assemble("aligned", ".comm total,16,64")
    superpage = assemble("superpage", ".comm total,16,65536")
    sparse = assemble("sparse", """
        .globl choose
        choose:
            mov big(%rip),%eax
            add spare(%rip),%eax
            ret
        .data
        .balign 8192
        .globl big
        big: .long 9
        .bss
        .balign 8388608
        .globl spare
        spare: .skip 4
    """)
    dormant = assemble("dormant", ".comm total,43,64")
    weak_data = assemble("weak-data", """
        .data
        .globl weak_anchor
        .weak total
        .type total,@object
        weak_anchor:
        total: .long 9
        .size total,4
    """)
    initialized = assemble("initialized", """
        .data
        .globl total
        .type total,@object
        total: .long 15
        .size total,4
    """)
    run("ar", "rcs", "tentative.a", aligned)
    run("ar", "rcs", "larger.a", dormant)
    garbage = assemble("unreferenced-common", ".comm garbage,32,16")
    run("gcc", "-c", "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pie",
        "-fcf-protection=none", "-ffunction-sections", "-fno-asynchronous-unwind-tables",
        "-fcommon", "-x", "c", "-", "-o", "tentative-c.o",
        source="int total; int work(void) { total += 3; return total; }")
    call_total = assemble("call-total", """
        .global _start
        _start: call work; mov %eax,%edi; mov $60,%eax; syscall
    """)

    def check_common(image, case):
        size, alignment, kind = {
            "common-pulled": (16, 64, "B"),
            "common-superpage": (31, 65536, "B"),
            "common-strong": (4, 1, "D"),
            "common-first": (4, 1, "D"),
            "common-dormant": (31, 8, "B"),
        }.get(case, (31, 64, "B"))
        names = symbols(image)
        address, segment = names["total"]
        raw = image.read_bytes()
        require(segment == kind and address % alignment == 0, (case, image, segment, address))
        position = at(raw, names["counts"][0])
        require(struct.unpack_from("<IQQ", raw, position) == (size, size-3, address),
                (case, "incorrect address or size of COMMON"))

    entry_names = {"boot-archive": "boot", "custom-entry": "jump_in", "accented-entry": "début"}
    frames, dropped = cfi_cases()
    frame_links = frame_programs(ref, start)

    # Weak winners depend on physical member order. The second member
    # exports a name not required by any input, even after the archive.
    spare = assemble("forced-extra-member-with-a-long-name", """
        .section .rodata.spare,"a",@progbits
        .globl mandatory_extra
        mandatory_extra: .long 123
    """)
    run("ar", "rcs", "all.a", weak, spare, other)
    run("ar", "rcS", "unindexed.a", other, spare, weak)
    run("ar", "rcs", "single.a", strong)
    whole = ["--whole-archive", "all.a", "--no-whole-archive"]
    bare = ["--whole-archive", "unindexed.a", "--no-whole-archive"]
    expanded = {
        "whole-index": [start, weak, spare, other],
        "whole-no-index": [other, spare, weak, start],
        "whole-after": [start, weak, spare, other, strong],
        "whole-gc": ["--gc-sections", start, weak, spare, other],
        "whole-lazy": [start, weak, spare, other, "single.a"],
        "whole-empty": [start, strong],
    }
    Path("empty-whole.a").write_bytes(b"!<arch>\n")
    left = ["--start-group", "left.a", "--end-group"]
    right = ["--start-group", "right.a", "--end-group"]
    # Each earlier group must contribute only the members demanded at
    # that point, in extraction order. Check against the exact flat link.
    staged = {
        "lazy-before-object": [start, fields, spare],
        "lazy-before-whole": [start, strong, weak, spare, other],
        "multiple-groups": [start, front, middle, leaf],
        "separated-groups": [start, front, middle, spare, leaf],
        "bare-before-group": [start, fields],
        "early-group": [start, front, middle, leaf, spare],
        "early-undefined": ["-u", "choose", strong, start],
    }
    archive_case, selected = archive_symbols()
    cases = [
        archive_case,
        common_members(),
        interleaved_symbols(),
        grouped_member(),
        eager_symbols(),
        *zero_slots(),
        single_globals(),
        packed_symbols(),
        ("lazy-before-object", 42, [start, "lib.a", spare], []),
        ("lazy-before-whole", 17, [start, "single.a", *whole], []),
        ("multiple-groups", 29, [start, *left, *right, *left], []),
        ("separated-groups", 29, [start, *left, *right, spare, *left], []),
        ("bare-before-group", 42, [start, "lib.a", *right], []),
        ("early-group", 29, [start, "--start-group", *pair, "--end-group", spare], []),
        ("early-undefined", 17, ["single.a", start], ["-u", "choose"]),
        ("whole-index", 11, [start, *whole], []),
        ("whole-no-index", 13, [*bare, start], []),
        ("whole-after", 17, [start, *whole, strong], []),
        ("whole-gc", 11, [start, *whole], ["--gc-sections"]),
        ("whole-lazy", 11, [start, *whole, "--start-group", "single.a", "--end-group"], []),
        ("whole-empty", 17, [start, "--whole-archive", "empty-whole.a", strong], []),
        ("common-superpage", 31, [tentative, common_large, superpage], ["--gc-sections"]),
        ("sparse-layout", 9, [start, sparse], []),
        ("common-large", 31, [tentative, common_large, aligned, garbage], []),
        ("common-aligned", 31, [tentative, aligned, common_large, garbage], ["--gc-sections"]),
        ("common-pulled", 16, [tentative, "tentative.a"], []),
        ("common-dormant", 31, [tentative, common_large, "larger.a"], []),
        ("common-strong", 19, [tentative, common_large, initialized], []),
        ("common-first", 19, [tentative, initialized, common_large], []),
        ("common-weak", 31, [tentative, common_large, weak_data, aligned], []),
        ("common-late", 31, [tentative, weak_data, common_large, aligned], []),
        ("gcc-common", 3, [call_total, "tentative-c.o"], ["--gc-sections"]),
        ("chain", 54, [chain], ["--gc-sections"]),
        ("compiler-string", 102, [driver, "string.o"], ["--gc-sections"]),
        ("retained", 41, [archived, retained], ["--gc-sections"]),
        ("retained-archive", 41, [archived, "held.a"], ["--gc-sections", "-u", "helper"]),
        ("dormant-archive", 41, [archived, "held.a"], ["--gc-sections"]),
        ("merge", 78, [merge], ["--gc-sections"]),
        ("null-symbol", 47, [null], ["--gc-sections"]),
        ("default-entry", 41, ["default.a"], []),
        ("boot-archive", 45, ["boot.a"], ["--gc-sections", "--entry=boot"]),
        ("custom-entry", 83, [custom], ["--gc-sections", "-e", "jump_in", "--no-gc-sections"]),
        ("accented-entry", 44, [accented], ["-e", "début"]),
        ("forced-archive", 41, [archived, "forced.a"], ["-u", "invited", "--gc-sections"]),
        ("forced-regular", 41, [archived, forced], ["--gc-sections", "--undefined=invited"]),
        ("unrequested-member", 41, [archived, "forced.a"], []),
        ("assignments", 52, [constants], definitions),
        ("repeated-weak", 49, [start, identical, shadow], []),
        ("repeated-constant", 59, [start, prices, prices_alias], []),
        ("weak-twins", 41, [start, twins, shadow], []),
        ("nearby", 23, [start, nearby], []),
        ("defined-marker", 29, [start, marker, supplied], ["--gc-sections"]),
        ("absolute", 87, [start, prices, quotation], []),
        ("absolute-weak", 59, [start, prices, estimate], []),
        ("absolute-zero", 0, [start, prices, zero_quote], []),
        ("absolute-zero-gc", 0, [start, prices, estimate, zero_quote], ["--gc-sections"]),
        ("absolute-override", 87, [start, prices, estimate, quotation], []),
        ("absolute-archive", 87, [start, prices, "quotes.a"], ["--gc-sections"]),
        ("absolute-lazy", 59, [start, prices, estimate, "quotes.a"], []),
        ("extended", 29, [start, "long-members.a"], []),
        ("sym64", 29, [start, "sym64-long-members.a"], ["--gc-sections"]),
        ("sym64-empty", 17, [start, strong, "sym64-locals-only.a"], []),
        ("sym64-mixed", 29, [start, "--start-group", "sym64-left.a", "right.a", "--end-group"], []),
        ("no-members", 17, [start, strong, "empty.a"], []),
        ("no-exports", 17, [start, strong, "locals-only.a"], []),
        ("optional-missing", 17, [start, optional], []),
        ("optional-lazy", 17, [start, optional, "optional.a"], ["--gc-sections"]),
        ("optional-present", 30, [start, optional, available], []),
        ("optional-pulled", 30, [start, optional, required, "optional.a"], []),
        ("long-names", 79, [start, ask, long_names], []),
        ("long-archive", 79, [start, ask, "wide.a"], ["--gc-sections"]),
        ("weak-size", 9, [start, lengths, small], ["--gc-sections"]),
        ("strong-size", 73, [start, lengths, small, big], []),
        ("archive-size", 73, [start, lengths, "sizes.a"], ["--gc-sections"]),
        ("blue", 57, [start, blue, red], ["--gc-sections"]),
        ("red", 61, [start, red, blue], ["--gc-sections"]),
        ("unaligned", 67, [start, packet], ["--gc-sections"]),
        ("distinct-zeros", 43, [start, zero, auxiliary], []),
        ("zero-fill", 43, [start, zero], ["--gc-sections"]),
        ("local-names", 47, [start, local, sibling], []),
        ("local-archive", 47, [start, "locals.a"], ["--gc-sections"]),
        ("state", 53, [start, "state.o"], ["--gc-sections"]),
        ("fields", 42, [start, fields], []),
        ("markers", 73, [start, marked], []),
        ("none-global", 73, [start, named, marker_def], ["--gc-sections"]),
        ("none-archive", 73, [start, named, "marked-data.a"], ["--gc-sections"]),
        ("none-local", 73, [start, marker_local], ["--gc-sections"]),
        ("none-dead", 73, [start, unmarked, unused_marker], ["--gc-sections"]),
        ("markers-archive", 73, [start, "marked.a"], ["--gc-sections"]),
        ("weak", 11, [start, weak, other], []),
        ("reverse", 13, [start, other, weak], []),
        ("override", 17, [start, weak, strong], []),
        ("comdat", 19, [start, first, second], []),
        ("reverse-comdat", 23, [start, second, first], ["--gc-sections"]),
        ("collect", 17, [start, strong, dead], ["--gc-sections"]),
        ("archive", 42, [start, "lib.a"], []),
        ("nested", 29, [start, "nested.a"], []),
        ("cycle", 29, [start, "--start-group", *pair, "--end-group"], []),
        ("rescan", 29, [start, "--start-group", *pool, "--end-group"], ["--gc-sections"]),
        ("dormant-later", 17, [start, strong, "--start-group", *pool, "--end-group"], []),
        ("setting", 37, [start, assign], ["--defsym=setting=37"]),
        ("compiler", 31, [start, "unit.o"], []),
        ("frames", 41, [start, frames], ["--gc-sections"]),
        ("frames-archive", 41, [start, "unwind.a"], []),
        ("frames-compiler", 33, [start, "frames.o"], []),
        ("frames-dead", 17, [start, strong, dropped], ["--gc-sections"]),
    ]
    def check_markers(case, table):
        if case.startswith("none-"):
            require(("marker_target" in table) == (case != "none-dead"), (case, "NONE target"))
            require("marker_orphan" not in table and "unused_marker" not in table, (case, "NONE roots"))

    rejected = 0
    for case, code, objs, flags in cases:
        path = Path(case)
        inputs = flags + objs
        run(ref, "-o", path, *inputs)
        run(ref, "--check", path, *inputs)
        execute(path, code)
        repeat = path.with_suffix(".repeat")
        run(ref, "-o", repeat, *inputs)
        data = path.read_bytes()
        require(data == repeat.read_bytes(), f"unstable link in {case}")
        gaps = check_gaps(data, case)
        lint = subprocess.run(["readelf", "--wide", "--all", "--lint", path],
                              stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, timeout=10)
        require(lint.returncode == 0 and not lint.stderr, (case, lint.stderr))
        table = symbols(path)
        if case == "archive-symbols":
            run(ref, "--check", path, *selected)
            require(table["leaf"][1] == "W", "strong provider displaced an already selected weak leaf")
        if case in staged:
            run(ref, "--check", path, *staged[case])
        if case in expanded:
            run(ref, "--check", path, *expanded[case])
            require(("mandatory_extra" in table) == (case not in {"whole-gc", "whole-empty"}),
                    (case, "unexpected whole archive retention"))
        check_markers(case, table)
        if case == "eager-symbols":
            rejected += check_eager_symbols(ref, path, inputs)
        if case.startswith("zero-slots-"):
            rejected += check_zero_slots(ref, case, path, inputs)
        if case == "single-globals":
            rejected += check_single_globals(ref, path, inputs)
        if case == "packed-symbols":
            rejected += check_packed_symbols(ref, path, inputs)
        if case == "merged-archive":
            rejected += check_common_members(ref, path, inputs)
        if case == "interleaved":
            rejected += check_interleaved(ref, path, inputs)
        if case == "group-member":
            rejected += check_grouped_member(ref, path, inputs)
        if case == "markers":
            run(ref, "--check", path, start, unmarked)
            run(ref, "-o", "without-markers", start, unmarked)
            require(data == Path("without-markers").read_bytes(), "NONE changed the ELF image")
        if case == "frames-dead":
            require(not list(named_sections(data, ".eh_frame")), "unwind data rooted dead code")
        if case == "frames":
            rejected += frame_checks(ref, start, frames, inputs)
        if case == "sparse-layout":
            require(table["big"][0] % 8192 == table["spare"][0] % 8388608 == 0,
                    "sh_addralign lost at a page boundary")
            require(len(data) < 32768, "virtual alignment inflated the file")
        if case == "common-superpage":
            require(len(data) < 32768, "COMMON alignment inflated the file")
        if case in {"cycle", "rescan", "dormant-later"}:
            requested = case != "dormant-later"
            require(("middle" in table) == requested and ("leaf" in table) == requested
                    and "stop" not in table, "wrong archive rescan")
            run(ref, "--check", path, *[x for x in inputs if x not in {"--start-group", "--end-group"}])
        require("unused" not in table, "archive extraction or GC retained a dead definition")
        run(ref, "--audit", path, *inputs)
        rejected += stripped_checks(ref, case, path, inputs, code)
        entry_name = entry_names.get(case, "_start")
        require(struct.unpack_from("<Q", data, 24)[0] == table[entry_name][0], "wrong entry point")
        if case.startswith("common-"):
            check_common(path, case)
            if case in {"common-aligned", "common-large"}:
                require(("garbage" in table) == (case == "common-large"), "incorrect COMMON GC")
                wrong = bytearray(data)
                redirect_symbol(wrong, "total", table["total"][0]+1)
                Path("bad").write_bytes(wrong)
                # A later packed COMMON can keep the shifted range inside the load.
                reason = "load map" if case == "common-large" else "unmapped zero-fill"
                run(ref, "--audit", "bad", *inputs, failure=reason)
                rejected += 1
        if case == "null-symbol":
            check_null(path)
        if case in {"retained", "retained-archive", "dormant-archive"}:
            for name in ["owner", "payload", "helper", "zeros"]:
                require((name in table) == (case != "dormant-archive"), "incorrect retained set")
            if case != "dormant-archive":
                site = at(data, table["owner"][0])
                require(struct.unpack_from("<Q", data, site)[0] == table["payload"][0], "GC lost a dependency")
                require(table["zeros"][1] == "B", "retained BSS missing")
        if case == "chain":
            require(set(table) == {"_start"}, "unexpected seed label")
            # The checker observes all defined bytes and the file size.
            # Only the constructor promises zero-filled gaps.
            require(len(gaps) >= 2, "expected header and segment padding")
            alternate = bytearray(data)
            for begin, end in gaps:
                alternate[begin:end] = b"\xa5" * (end-begin)
            Path("padded").write_bytes(alternate)
            run(ref, "--check", "padded", *inputs)
            run(ref, "--audit", "padded", *inputs)
            Path("long").write_bytes(data + b"\0")
            run(ref, "--check", "long", *inputs, failure="image does not satisfy")
            rejected += 1
            start_pc = table["_start"][0]
            # Follow the first two edges independently to the anonymous bytes.
            first = start_pc+7 + struct.unpack_from("<i", data, at(data, start_pc+3))[0]
            second = struct.unpack_from("<Q", data, at(data, first))[0] - 1
            require(data[at(data, second)] == 88, "wrong inferred base or addend")
            for addr, reason in [(first, "unmapped contribution"), (second, "observed bytes"),
                                 (second+1, "observed bytes"), (second+2, "missing load segment")]:
                changed = bytearray(data)
                changed[at(data, addr)] ^= 1
                Path("stale").write_bytes(changed)
                run(ref, "--audit", "stale", *inputs, failure=reason)
                rejected += 1
        if case == "compiler-string":
            require(b"framed output" in data, "missing mergeable literal")
        if case == "merge":
            site = at(data, table["tabs"][0])
            require(struct.unpack_from("<QQQ", data, site) ==
                    (table["first_words"][0], table["locale"][0]+1, table["wide"][0]+4),
                    "wrong mergeable addend")
            wide = at(data, table["wide"][0])
            require(struct.unpack_from("<4H", data, wide) == (0x263a, 0x20, 0x41, 0), "wrong string bytes")
            for pos in range(8):
                stale = bytearray(data)
                stale[wide+pos] ^= 1
                Path("stale").write_bytes(stale)
                run(ref, "--audit", "stale", *inputs, failure="observed bytes")
                rejected += 1
        if case.startswith("forced-"):
            offset = at(data, table["invited"][0])
            require(struct.unpack_from("<Q", data, offset)[0] == table["hook"][0], "lost forced dependency")
        if case == "unrequested-member":
            require("invited" not in table and "hook" not in table, "unexpected forced member")
        if case == "custom-entry":
            require("_start" in table, "did not turn off GC")
            run(ref, "--audit", path, custom, failure="wrong entry point")
            run(ref, "--check", path, custom, failure="image does not satisfy")
            rejected += 2
        if case == "assignments":
            require(table["ceiling"] == (2**64 - 1, "A"), "wrong high constant")
            offset = at(data, table["limits"][0])
            require(struct.unpack_from("<QQ", data, offset) == (2**64 - 1, 4), "bad constant value or size")
            changed = [definitions[0], "--defsym=increment=23", definitions[2], constants]
            run(ref, "--audit", path, *changed, failure="stale absolute assignment")
            run(ref, "--check", path, *changed, failure="image does not satisfy")
            rejected += 2
            # The last --defsym of a name counts.
            run(ref, "-o", "last-defsym", "--defsym=base=23", *inputs)
            require(data == Path("last-defsym").read_bytes(), "an earlier --defsym of the name counted")
            run(ref, "--audit", path, "--defsym=base=23", *inputs)
            run(ref, "--audit", path, *definitions, "--defsym=base=23", constants, failure="stale absolute assignment")
            rejected += 1
        if case in {"repeated-weak", "repeated-constant"}:
            name, kind = ("choose", "FUNC") if case == "repeated-weak" else ("price", "OBJECT")
            rows = [r.split() for r in run("readelf", "-Ws", path).splitlines()
                    if r.endswith(" " + name) and "WEAK" in r]
            require(len(rows) == 1 and rows[0][3] == kind, "ambiguous global or wrong type")
        if case == "weak-twins":
            rows = [row.split() for row in run("nm", "-n", path).splitlines() if row.endswith(" choose")]
            require(len(rows) == 2 and {row[1] for row in rows} == {"d", "W"}, "spurious weak symbol")
            [value] = [int(row[0], 16) for row in rows if row[1] == "W"]
            require(value == table["selected"][0], "published the losing weak definition")
        if case.startswith("absolute"):
            require(table["price"][0] == code and "adjustment_rejected_quote" not in table,
                    "wrong absolute binding or archive membership")
            require(("adjustment_quote" in table) == (quotation in inputs or case == "absolute-archive"),
                    "missing or unselected local absolute")
            require(("adjustment_estimate" in table) == (estimate in inputs), "wrong local absolute symbols")
            require(("adjustment_zero_quote" in table) == (zero_quote in inputs), "wrong zero definition")
            length = {0: 23, 87: 13, 59: 27}[code]
            site = table["absolute_fields"][0]
            offset = at(data, site)
            expected = struct.pack("<QiIQ", code+2, code-(site+8), length+6, length+7)
            require(data[offset:offset+len(expected)] == expected, "wrong absolute operands")
            changed = bytearray(data)
            redirect_symbol(changed, "price", code+1)
            Path("bad").write_bytes(changed)
            run(ref, "--check", "bad", *inputs, failure="image does not satisfy")
            run(ref, "--audit", "bad", *inputs, failure="stale absolute definition")
            rejected += 2
            for i in [0, 8, 12, 16]:
                damaged = bytearray(data)
                damaged[offset+i] ^= 1
                Path("bad").write_bytes(damaged)
                run(ref, "--check", "bad", *inputs, failure="image does not satisfy")
                run(ref, "--audit", "bad", *inputs, failure="observed bytes")
                rejected += 2
        if case.startswith("optional-"):
            resolved = code == 30
            require(("maybe" in table) == resolved, "wrong weak binding")
            require(("force" in table) == resolved, "wrong archive membership")
            addr = table["maybe"][0] if resolved else 0
            size = 13 if resolved else 0
            site = table["weak_fields"][0]
            offset = at(data, site)
            expected = struct.pack("<QIiiiqIq", addr+7, addr+9, addr-6,
                                   addr+3-(site+16), addr-4-(site+20), addr+1-(site+24),
                                   size+8, size-5)
            require(data[offset:offset+len(expected)] == expected, "wrong weak operands")
            for i in [0, 8, 12, 16, 20, 24, 32, 36]:
                damaged = bytearray(data)
                damaged[offset+i] ^= 1
                Path("bad").write_bytes(damaged)
                run(ref, "--check", "bad", *inputs, failure="image does not satisfy")
                run(ref, "--audit", "bad", *inputs, failure="observed bytes")
                rejected += 2
        if case in {"extended", "no-exports"}:
            require("tag" not in table, "extracted a local-only member")
        if case.startswith("long-"):
            require(table[two][0] == table[one][0]+4, "truncated or aliased symbol names")
        if case.endswith("-size"):
            length = 5 if case == "weak-size" else 37
            offset = at(data, table["widths"][0])
            expected = struct.pack("<qIQ", length-81, length-2, 24)
            require(data[offset:offset+len(expected)] == expected, "wrong SIZE operand")
            for i in [0, 7, 8, 11, 12, 19]:
                damaged = bytearray(data)
                damaged[offset+i] ^= 1
                Path("bad").write_bytes(damaged)
                run(ref, "--check", "bad", *inputs, failure="image does not satisfy")
                run(ref, "--audit", "bad", *inputs, failure="observed bytes")
                rejected += 2
        if case in ("blue", "red"):
            # Neither choose nor the caller names peer, tail or scratch.
            # The only reference to outside is in the surviving peer.
            outside = f"outside_{case}"
            require({"peer", "tail", "scratch", outside} <= table.keys(), "missing COMDAT sibling")
            require("other" not in table, "dead group's sibling retained")
            loser = "red" if case == "blue" else "blue"
            require(f"outside_{loser}" not in table, "edge from a discarded COMDAT")
            pointer = struct.unpack_from("<Q", data, at(data, table["peer"][0]))[0]
            require(pointer == table[outside][0], "wrong sibling relocation")
            require(struct.unpack_from("<I", data, at(data, table["tail"][0]))[0] == code, "wrong tail")
        if case == "unaligned":
            # Check every byte of the same section, including both sides
            # of each unaligned relocation and the gap between them.
            base = table["packet"][0]
            target = table["choose"][0]
            offset = at(data, base)
            expected = struct.pack("<BQBiB", 0x81, target+5, 67, target-(base+10), 0xfe)
            require(data[offset:offset+len(expected)] == expected, "wrong mixed data")
            for i in range(len(expected)):
                damaged = bytearray(data)
                damaged[offset+i] ^= 1
                Path("bad").write_bytes(damaged)
                run(ref, "--check", "bad", *inputs, failure="image does not satisfy")
                run(ref, "--audit", "bad", *inputs, failure="observed bytes")
                rejected += 2
        if case == "local-names":
            aliased = bytearray(data)
            redirect_symbol(aliased, "same", table["right_value"][0]+4)
            Path("bad").write_bytes(aliased)
            run(ref, "--audit", "bad", *inputs, failure="misplaced local")
            rejected += 1
        if case == "distinct-zeros":
            aliased = bytearray(data)
            redirect_symbol(aliased, "auxiliary", table["storage"][0])
            Path("bad").write_bytes(aliased)
            run(ref, "--audit", "bad", *inputs, failure="load map")
            rejected += 1
        if case == "zero-fill":
            require(len(data) < 65536, "NOBITS occupied space in the file")
            addr = table["storage"][0]
            require(addr % 64 == 0, "unaligned BSS")
            ph = struct.unpack_from("<Q", data, 32)[0]
            count = struct.unpack_from("<H", data, 56)[0]
            rows = [ph+56*i for i in range(count)]
            [row] = [p for p in rows if struct.unpack_from("<Q", data, p+16)[0] == addr]
            require(struct.unpack_from("<QQ", data, row+32) == (0, 2097152), "bad BSS sizes")
            for pos, value in [(row+32, 1), (row+40, 2097151)]:
                damaged = bytearray(data)
                struct.pack_into("<Q", damaged, pos, value)
                Path("bad").write_bytes(damaged)
                run(ref, "--check", "bad", *inputs, failure="image does not satisfy")
                run(ref, "--audit", "bad", *inputs, failure="unmapped zero-fill")
                rejected += 2
        if case == "fields":
            require(table["answer"][0] % 64 == 0, "unaligned rodata")
            for offset, value in [(64+48, 4097), (64+56+48, 3), (64+56+4, 7)]:
                damaged = bytearray(data)
                struct.pack_into("<I", damaged, offset, value)
                Path("bad").write_bytes(damaged)
                reason = "load permissions" if offset == 64+56+4 else "load map"
                run(ref, "--audit", "bad", *inputs, failure=reason)
                rejected += 1
            offsets = [0, 24, 56, 64+56+4, 64+56+16, at(data, table["_start"][0])+1,
                       at(data, table["answer"][0]), at(data, table["saved"][0]),
                       at(data, table["saved"][0])+8, at(data, table["saved"][0])+16,
                       struct.unpack_from("<Q", data, 40)[0]+64+8]
            for offset in offsets:
                damaged = bytearray(data)
                damaged[offset] ^= 1
                Path("bad").write_bytes(damaged)
                run(ref, "--check", "bad", *inputs, failure="image does not satisfy")
                rejected += 1
            # Directory fields not used to execute the code are still
            # part of --check. Include both reserved null rows and names.
            shoff = struct.unpack_from("<Q", data, 40)[0]
            count, shstr = struct.unpack_from("<HH", data, 60)
            headers = [shoff+64*i for i in range(count)]
            [st] = [p for p in headers if struct.unpack_from("<I", data, p+4)[0] == 2]
            symoff, symlen, strings, first = struct.unpack_from("<QQII", data, st+24)
            require(0 < first < symlen//24, "bad local/global boundary")
            require(data[shoff:shoff+64] == bytes(64), "nonzero null section header")
            require(data[symoff:symoff+24] == bytes(24), "nonzero null symbol")
            strtab = struct.unpack_from("<Q", data, headers[strings]+24)[0]
            names = struct.unpack_from("<Q", data, headers[shstr]+24)[0]
            for offset in [62, shoff, shoff+63, st+40, st+44, st+56, symoff, symoff+23,
                           symoff+24*first+5, symoff+24*first+6, strtab+1, names+1]:
                damaged = bytearray(data)
                damaged[offset] ^= 1
                Path("bad").write_bytes(damaged)
                run(ref, "--check", "bad", *inputs, failure="image does not satisfy")
                rejected += 1
            Path("short").write_bytes(data[:-1])
            run(ref, "--check", "short", *inputs, failure="image does not satisfy")
            rejected += 1
        for i, linker in enumerate(producers):
            alt = path.with_suffix(f".alt{i}")
            mode = [] if linker == "ld.bfd" else ["--no-incremental"]
            run(linker, *mode, "-static", "--build-id=none", "-o", alt, *inputs)
            execute(alt, code)
            run(ref, "--audit", alt, *inputs)
            check_markers(case, symbols(alt))
            if case == "eager-symbols":
                rejected += check_eager_symbols(ref, alt, inputs)
            if case.startswith("zero-slots-"):
                rejected += check_zero_slots(ref, case, alt, inputs)
            if case == "single-globals":
                rejected += check_single_globals(ref, alt, inputs)
                # Dropping the FILE record at link time uses a different
                # allocation path from stripping the resulting image.
                bare = Path("single-stripped")
                run(linker, *mode, "-static", "--build-id=none", "--strip-all", "-o", bare, *inputs)
                execute(bare, code)
                run(ref, "--audit-stripped", bare, *inputs)
            if case == "packed-symbols":
                rejected += check_packed_symbols(ref, alt, inputs)
            if case == "merged-archive":
                rejected += check_common_members(ref, alt, inputs)
            if case == "interleaved":
                rejected += check_interleaved(ref, alt, inputs)
            if case == "group-member":
                rejected += check_grouped_member(ref, alt, inputs)
            rejected += stripped_checks(ref, case, alt, inputs, code)
            if case.startswith("common-"):
                check_common(alt, case)
            if case == "null-symbol":
                check_null(alt)
            blob = bytearray(alt.read_bytes())
            blob[at(blob, symbols(alt)[entry_name][0])+1] ^= 1
            Path("stale").write_bytes(blob)
            run(ref, "--audit", "stale", *inputs, failure="observed bytes")
            rejected += 1
    rejected += check_section_anchors(ref)
    # No definition, reference or group distinguishes these files. Only
    # the regular object's four bytes belong in the result. There are no
    # labels from which --audit could reconstruct their placement.
    regular = assemble("anonymous", '.file "regular.s"\n.data\n.long 17')
    hidden = assemble("unrequested", '.file "extra.s"\n.data\n.long 91')
    run("ar", "rcs", "anonymous.a", hidden)
    direct = [start, strong, regular]
    with_archive = direct + ["anonymous.a"]
    run(ref, "-o", "regular", *direct)
    for i, linker in enumerate([ref, *producers]):
        out = Path(f"anonymous-{i}")
        flags = [] if linker == ref else ["-static", "--build-id=none", "-e", "_start"]
        if linker != ref and linker != "ld.bfd":
            flags.append("--no-incremental")
        run(linker, *flags, "-o", out, *with_archive)
        execute(out, 17)
        if linker == ref:
            run(ref, "--check", out, *with_archive)
            require(out.read_bytes() == Path("regular").read_bytes(), "unselected archive changed output")
        run("objcopy", "-O", "binary", "-j", ".data", out, "contents")
        require(Path("contents").read_bytes() == struct.pack("<I", 17), "unexpected anonymous data")
    run(ref, "--check", "weak", start, other, weak, failure="image does not satisfy")
    rejected += 1
    archive = bytearray(Path("long-members.a").read_bytes())
    names = 68 + int(archive[56:66])
    names += names % 2
    first = names + 60 + int(archive[names+48:names+58])
    first += first % 2
    require(archive[names:names+2] == b"//" and archive[first:first+2] == b"/0", "GNU archive format")
    for file, pos, contents in [
        ("suffix.a", first+1, b"1"), ("bad-number.a", first+3, b"9"),
        ("bad-long-name.a", names+60+len(long_leaf), b"x"),
        ("bad-extent.a", first+48, b"9999999999"),
    ]:
        broken = archive.copy()
        broken[pos:pos+len(contents)] = contents
        Path(file).write_bytes(broken)
    wide = Path("sym64-long-members.a").read_bytes()
    # The high half must not disappear in either the count or a header address.
    for name, pos in [("count", 68), ("offset", 76), ("label", 15), ("slot", 83)]:
        mutated = bytearray(wide)
        mutated[pos] ^= 1
        Path("bad-sym64-" + name + ".a").write_bytes(mutated)
    malformed = bytearray(Path("lib.a").read_bytes())
    malformed[72] ^= 1
    Path("bad.a").write_bytes(malformed)
    writable_code = assemble("writable", '.section .text.mixed,"awx",@progbits\n.globl mixed\nmixed: .byte 0')
    bad_tls = assemble("bad-tls", '.section .unsupported,"awT",@progbits\n.globl thread_var\nthread_var: .long 7')
    # Use the same sizes and contents but a different required alignment.
    # A valid page-aligned load may still violate the object's alignment.
    run(ref, "--audit", "common-aligned", "--gc-sections", tentative, common_large, superpage,
        failure="load map")
    rejected += 1
    obj = bytearray(Path(sparse).read_bytes())
    shoff = struct.unpack_from("<Q", obj, 40)[0]
    rows = [shoff+64*i for i in range(struct.unpack_from("<H", obj, 60)[0])]
    [bss] = [row for row in rows if struct.unpack_from("<I", obj, row+4)[0] == 8]
    for value in [3, 12288, 1 << 47]:
        struct.pack_into("<Q", obj, bss+48, value)
        Path("bad-align.o").write_bytes(obj)
        run(ref, "-o", "rejected", start, "bad-align.o", failure="invalid section alignment")
        require(not Path("rejected").exists(), "invalid alignment left an image")
        rejected += 1
    obj = bytearray(Path(packet).read_bytes())
    shoff = struct.unpack_from("<Q", obj, 40)[0]
    sections = [shoff+64*i for i in range(struct.unpack_from("<H", obj, 60)[0])]
    [rela] = [row for row in sections if struct.unpack_from("<I", obj, row+4)[0] == 4
              and struct.unpack_from("<Q", obj, row+32)[0] == 48]
    pos = struct.unpack_from("<Q", obj, rela+24)[0]
    struct.pack_into("<Q", obj, pos+24, 8)
    Path("overlap.o").write_bytes(obj)
    struct.pack_into("<Q", obj, pos+24, 12)
    Path("past.o").write_bytes(obj)
    obj = bytearray(Path(marked).read_bytes())
    [rela] = named_sections(obj, ".rela.text")
    pos = struct.unpack_from("<Q", obj, rela+24)[0]
    require(struct.unpack_from("<Q", obj, pos+8)[0] == 0, "expected a symbol-free marker")
    for field, value, name in [("Q", 8, "outside"), ("I", 0xffffffff, "symbol")]:
        mutant = obj.copy()
        struct.pack_into("<" + field, mutant, pos if name == "outside" else pos+12, value)
        Path("marker-" + name + ".o").write_bytes(mutant)
    broken = bytearray(Path(blue).read_bytes())
    shoff = struct.unpack_from("<Q", broken, 40)[0]
    first_group = next(shoff+64*i for i in range(struct.unpack_from("<H", broken, 60)[0])
                       if struct.unpack_from("<I", broken, shoff+64*i+4)[0] == 17)
    pos = struct.unpack_from("<Q", broken, first_group+24)[0]
    member = shoff+64*struct.unpack_from("<I", broken, pos+4)[0]
    no_flag = broken.copy()
    no_flag[member+9] &= ~2
    Path("no-group-flag.o").write_bytes(no_flag)
    orphan = broken.copy()
    # Truncate the last member out of the group, keeping SHF_GROUP set.
    struct.pack_into("<Q", orphan, first_group+32,
                     struct.unpack_from("<Q", broken, first_group+32)[0]-4)
    Path("orphan.o").write_bytes(orphan)
    broken[pos+8:pos+12] = broken[pos+4:pos+8]
    Path("duplicate-section.o").write_bytes(broken)
    too_big = assemble("overflow", """
        .global choose
        choose: ret
        .reloc .,R_X86_64_SIZE32,payload+4294967291
        .long 0
    """)
    truncated = bytearray(Path(long_names).read_bytes())
    shoff = struct.unpack_from("<Q", truncated, 40)[0]
    symtab = next(shoff+64*i for i in range(struct.unpack_from("<H", truncated, 60)[0])
                  if struct.unpack_from("<I", truncated, shoff+64*i+4)[0] == 2)
    strings = shoff + 64*struct.unpack_from("<I", truncated, symtab+40)[0]
    base, size = struct.unpack_from("<QQ", truncated, strings+24)
    truncated[base+size-1] = 65
    Path("no-terminator.o").write_bytes(truncated)
    # Incomplete units and missing string terminators prevent pooling.
    # The section is then copied whole. Executable .rodata is an error.
    good = Path(merge).read_bytes()
    table = struct.unpack_from("<Q", good, 40)[0]
    count = struct.unpack_from("<H", good, 60)[0]
    headers = [table+64*i for i in range(count)]
    def merge_section(stride):
        [header] = [pos for pos in headers if struct.unpack_from("<Q", good, pos+8)[0] & 16
                    and struct.unpack_from("<Q", good, pos+56)[0] == stride]
        return header
    string = merge_section(1)
    wide = merge_section(2)
    storage = merge_section(8)
    def last(pos):
        off, length = struct.unpack_from("<QQ", good, pos+24)
        return off+length-1
    for pos, replacement in [(string+8, 0x26), (storage+56, 0), (storage+56, 3),
                             (last(string), 97), (last(wide), 97), (last(wide)-1, 97)]:
        bad = bytearray(good)
        bad[pos] = replacement
        odd = f"odd-merge-{pos}.o"
        Path(odd).write_bytes(bad)
        if pos == string+8:
            run(ref, "-o", "rejected", odd, failure="expected ordinary code")
            require(not Path("rejected").exists(), "malformed merge input produced output")
            rejected += 1
            continue
        out = Path(odd).stem + f"-{replacement}"
        run(ref, "-o", out, odd)
        run(ref, "--check", out, odd)
        run(ref, "--audit", out, odd)
        off, length = struct.unpack_from("<QQ", bad, (string if pos == last(string) else
                                                      storage if pos == storage+56 else wide)+24)
        require(bad[off:off+length] in Path(out).read_bytes(), (out, "bytes of an unpooled section"))
    # A COMMON symbol's value is an alignment, never a section offset.
    good = Path(common_large).read_bytes()
    start_common, length, _ = symbol_table(good)
    require(length == 48, "expected a single COMMON declaration")
    # Reach the highest legal alignment without creating a large file.
    # The PC32 use in tentative must fail at this distance.
    edge = bytearray(good)
    struct.pack_into("<Q", edge, start_common+24+8, 1 << 46)
    Path("edge-common.o").write_bytes(edge)
    args = [start, strong, "edge-common.o"]
    run(ref, "-o", "edge", *args)
    run(ref, "-o", "edge.repeat", *args)
    raw = Path("edge").read_bytes()
    require(len(raw) < 32768 and raw == Path("edge.repeat").read_bytes(),
            "alignment boundary bloated or destabilized file")
    require(symbols("edge")["total"][0] == 1 << 46, "lost high COMMON alignment")
    run(ref, "--check", "edge", *args)
    run(ref, "--audit", "edge", *args)
    run(ref, "-o", "rejected", tentative, "edge-common.o", failure="unrepresentable")
    require(not Path("rejected").exists(), "out-of-range PC32 left an image")
    rejected += 1
    for pos, fmt, value, reason in [
        (4, "B", 1, "expected global COMMON"),
        (4, "B", 0x21, "expected global COMMON"),
        (4, "B", 0x12, "unsupported COMMON"),
        (8, "Q", 0, "unsupported COMMON"),
        (8, "Q", 3, "unsupported COMMON"),
        (8, "Q", 1 << 47, "unsupported COMMON"),
        (16, "Q", 1 << 48, "invalid executable entry or load limit"),
    ]:
        bad = bytearray(good)
        struct.pack_into("<"+fmt, bad, start_common+24+pos, value)
        Path("bad-common.o").write_bytes(bad)
        run(ref, "-o", "rejected", tentative, "bad-common.o", failure=reason)
        require(not Path("rejected").exists(), "malformed COMMON left an image")
        rejected += 1
    # Check all six fields of STN_UNDEF even when no row refers to it.
    for obj in [null, archived]:
        good = Path(obj).read_bytes()
        first, _, _ = symbol_table(good)
        for field in [0, 4, 5, 6, 8, 16]:
            malformed = bytearray(good)
            malformed[first+field] = 1
            Path("bad-null.o").write_bytes(malformed)
            run(ref, "-o", "rejected", "bad-null.o", failure="malformed STN_UNDEF")
            require(not Path("rejected").exists(), "nonzero STN_UNDEF left an image")
            rejected += 1
    # Preserve every symbol, including the null entry. Change only sh_info.
    good = Path(local).read_bytes()
    header, _ = symbol_table_header(good)
    first, = struct.unpack_from("<I", good, header+44)
    count = symbol_table(good)[1] // 24
    require(1 < first < count, "need nontrivial local and global symbol ranges")
    for split in [0, first-1, first+1, count+1]:
        bad = bytearray(good)
        struct.pack_into("<I", bad, header+44, split)
        Path("bad-split.o").write_bytes(bad)
        inputs = [start, "bad-split.o", sibling]
        run(ref, "-o", "rejected", *inputs, failure="invalid symbol table sh_info")
        require(not Path("rejected").exists(), "bad symbol boundary left an image")
        run(ref, "--check", "local-names", *inputs, failure="image does not satisfy")
        rejected += 2
    # A weak reference can still denote a nonzero, linker-provided value.
    for spelling in ["_TLS_MODULE_BASE_", "__rel_iplt_end",
                     "__GNU_EH_FRAME_HDR", "__start_bad.name", "__stop_bad.name"]:
        reserved = assemble("reserved", f"""
            .weak {spelling}
            .globl choose
            choose: ret
            .data
            .quad {spelling}
        """)
        run(ref, "-o", "rejected", start, reserved, failure="unresolved symbol or duplicate definition")
        require(not Path("rejected").exists(), "a reserved name left an image")
        rejected += 1
    for args, reason in [
        ([start, marker, supplied], "unresolved symbol or duplicate definition"),
        ([start, prices, quotation, rejected_quote], "duplicate definition"),
        ([start, optional, missing], "unresolved symbol"),
        ([start, ask, "no-terminator.o"], "unterminated symbol name"),
        ([start, too_big, small], "unrepresentable"),
        ([start, "no-group-flag.o"], "invalid group membership"),
        ([start, "orphan.o"], "section without group"),
        ([start, "duplicate-section.o"], "invalid group membership"),
        ([start, "overlap.o"], "unrepresentable"),
        ([start, "past.o"], "out-of-section relocation"),
        ([start, "marker-outside.o"], "unsupported x86-64 relocation"),
        ([start, "marker-symbol.o"], "bad marker symbol index"),
        ([start, named], "unresolved symbol"),
        ([start, strong, writable_code], "expected ordinary"),
        ([start, strong, bad_tls], "expected ordinary"),
        ([start], "unresolved symbol"),
        ([start, strong, strong], "duplicate definition"),
        (["-e", "absent", archived], "entry missing"),
        (["--entry=", archived], "invalid symbol name"),
        (["--merge-constants", archived], "usage"),
        (["--no-merge-constants", archived], "usage"),
        (["--defsym==9", archived], "invalid symbol name"),
        (["--defsym=ceiling=0xfffffffffffffffff", archived], "assignment outside ELF64"),
        (["--defsym=increment=0x", archived], "usage"),
        (["--defsym=base=010", archived], "usage"),
        (["--defsym=_start=1", archived], "duplicate definition"),
        (["--defsym=boot=2", "-e", "boot", archived], "missing live target"),
        (["-u", "absent", archived], "unresolved symbol"),
        (["--undefined=", archived], "invalid symbol name"),
        ([archived, "-e"], "usage"),
        ([strong], "entry missing"),
        ([start, "bad.a"], "archive index mismatch"),
        ([start, "bad-sym64-count.a"], "truncated or overflowing armap offset table"),
        ([start, "bad-sym64-offset.a"], "archive index mismatch"),
        ([start, "bad-sym64-label.a"], "expected GNU index"),
        ([start, strong, "bad-sym64-slot.a"], "archive index mismatch"),
        ([start, "lib.a", "bad.a"], "archive index mismatch"),
        ([start, "--start-group", "lib.a", "bad.a", "--end-group"], "archive index mismatch"),
        ([start, "--whole-archive", "bad.a"], "archive index mismatch"),
        ([start, "--whole-archive", "single.a", strong], "duplicate definition"),
        ([start, "lib.a", "--whole-archive", "single.a"], "duplicate definition"),
        ([start, "--whole-archive", "--start-group", "bad.a", "--end-group"], "archive index mismatch"),
        ([start, "lib.a", strong], "duplicate definition"),
        ([start, *left, *right], "unresolved symbol"),
        ([start, *left, "right.a"], "unresolved symbol"),
        (["--archive-mode=gnu", start, *pair], "unresolved symbol"),
        (["single.a", start], "unresolved symbol"),
        ([start, strong, "bad.a", spare], "archive index mismatch"),
        ([start, "--start-group", strong, "bad.a", "--end-group"], "archive index mismatch"),
        ([start, "--start-group", *left], "usage"),
        ([start, "--start-group", "lib.a"], "usage"),
        ([start, "--start-group", "--end-group", "--end-group"], "usage"),
        ([start, "--end-group"], "usage"),
        ([start, "suffix.a"], "bad archive name offset"),
        ([start, "bad-number.a"], "invalid archive number"),
        ([start, "bad-long-name.a"], "bad archive long name"),
        ([start, "bad-extent.a"], "truncated archive member"),
        (["--defsym=setting=4294967296", start, assign], "unrepresentable"),
    ]:
        run(ref, "-o", "rejected", *args, failure=reason)
        require(not Path("rejected").exists(), "a refusal left an image")
        rejected += 1
    modes, alternates, controls = archive_policies(
        ref, producers, start, initialized, weak_data, dormant)
    print(f"Lean reference: {len(cases)+2+modes+frame_links} deterministic links, "
          f"{len(producers)*(len(cases)+2)+alternates} external links, "
          f"{rejected+controls} rejected controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve(strict=True)
    bald = args.bald.resolve(strict=True) if args.bald else None
    with tempfile.TemporaryDirectory() as directory:
        with chdir(directory):
            producers = ["ld.bfd"]
            if bald:
                lld = Path("ld.lld").absolute()
                lld.symlink_to(bald)
                producers.append(lld)
                os.environ["BALD_CACHE"] = "0"
            check(ref, producers)
            check_static(ref, producers)
            check_extended(ref, producers)
            check_bss_load(ref, producers)
            check_notes(ref, producers)
            check_catalogue(ref, producers)
            check_bsd(ref, producers)
            check_padding(ref, producers)
            check_link_order(ref, producers)
            check_live(ref, producers)
            check_rust_archive(ref, producers)
            check_lazy(ref, producers)
            check_versions(ref, producers)
            check_crel(ref, producers)
            check_excluded(ref, producers)
            check_groups(ref, producers)
            check_linkonce(ref, producers)
            check_mixed(ref, producers)
            check_properties(ref, producers)
            check_empty_symbols(ref, producers)
            check_common_types(ref, producers, bald)
            check_large_common(ref, producers)
            check_bindings(ref, producers, bald)
            check_localized(ref, producers)
            check_local_rows(ref, producers)
            check_empty_local(ref, producers)
            check_anonymous(ref, producers)
            check_boundaries(ref, producers)
            check_frame_end(ref, producers)
            check_got_arrays(ref, producers)
            check_got_bounds(ref, producers)
            check_got_merge(ref, producers)
            check_init_anchor(ref, producers)
            check_iplt(ref, producers)
            check_handle(ref, producers)
            check_modes(ref)
            check_sharing(ref, producers)
            check_string_units(ref, producers)
            check_pooling(ref)
            check_dense(ref, producers)
            check_relocated_constants(ref, producers)
            check_subranges(ref, producers)
            check_sections(ref, producers)
            check_absent(ref, producers)
            check_weak_dynamic(ref, producers)
            check_weak_load(ref, producers)
            check_direct_load(ref, producers)
            check_entities(ref, producers)
            check_arrays(ref, producers)
            check_startup(ref, producers)
            check_ordinary(ref, producers)
            check_narrow(ref, producers)
            check_readonly_zero(ref, producers)
            check_shared_code(ref, bald)
            check_defining(ref, bald)
            check_spared(ref, bald)
            check_indexed_slots(ref, bald)
            check_partition(ref, bald)


if __name__ == "__main__":
    main()
