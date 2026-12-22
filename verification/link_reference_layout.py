"""Exercise packed x86-64 sections, shared loads and SECTIONS placement."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_reference_assignments import check_assignments
from link_reference_cursors import check_cursors
from link_reference_empty_sections import check_empty
from link_reference_fill import check_fill
from link_reference_subalign import check_subalign
from link_reference_declared_notes import check_declared_notes
from link_reference_overlay import check_overlay
from link_reference_forward import check_forward
from link_reference_memory import check_memory
from link_reference_common_rules import check_common_rules
from link_reference_discard import check_discard
from link_reference_insert import check_insert
from link_reference_load_addresses import check_load_addresses
from link_reference_output_alignment import check_output_alignment
from link_reference_sources import check_sources
from link_reference_file_rules import check_file_rules
from link_reference_patterns import check_patterns
from link_reference_packed_inputs import check_packed_inputs
from link_reference_phdr import check_phdr, many_outputs, without_sections
from link_reference_vacant import check_vacant
from link_reference_wide import check_wide
from link_reference_provide import check_provide
from link_reference_reservations import check_reservations
from link_reference_roots import check_roots
from link_reference_script_data import check_data
from link_reference_script_symbols import check_globals, check_symbols
from link_reference import (
    assemble, at, check_gaps, execute, named_sections, require, run, symbol_table, symbols,
)


SCRIPT = """
SECTIONS {
  . = 0x410040;
  .boot : { *(.text) }
  .calls : { *(.text.*) }
  . = ALIGN(4096);
  .constants : { *(.rodata*) }
  . = ALIGN(4096);
  .rw : { *(.data) *(SORT_BY_NAME(.data.*)) *(.data*) }
  .zero : { *(.bss*) }
}
"""


def objects():
    main = assemble("entry", """
        .globl _start
        _start:
            call get
            add left(%rip),%eax
            add right(%rip),%eax
            add aux(%rip),%eax
            add tail(%rip),%eax
            add first(%rip),%eax
            add second(%rip),%eax
            add last(%rip),%eax
            mov %eax,%edi
            mov $60,%eax
            syscall
        .data
        .globl left
        left: .long 1
        .section .data.z,"aw"
        .globl tail
        tail: .long 8
        .bss
        .globl first
        first: .skip 5
    """)
    other = assemble("provider", """
        .balign 64
        .globl get
        get: call leaf
             ret
        .section .text.leaf,"ax"
        .balign 16
        .globl leaf
        leaf: mov table(%rip),%eax
              ret
        .section .rodata,"a"
        .globl table
        table: .long 32
        .data
        .balign 64
        .globl right
        right: .long 2
        .section .data.a,"aw"
        .globl aux
        aux: .long 4
        .bss
        .balign 128
        .globl second
        second: .skip 65536
        .section .bss.extra,"aw",@nobits
        .globl last
        last: .skip 4
    """)
    return [main, other]


def section(data, name):
    [row] = named_sections(data, name)
    return row, struct.unpack_from("<I4Q", data, row+4)


def loads(data):
    start = struct.unpack_from("<Q", data, 32)[0]
    count = struct.unpack_from("<H", data, 56)[0]
    for pos in range(start, start+count*56, 56):
        kind, flags, off, addr, _, size, mem, align = struct.unpack_from("<II6Q", data, pos)
        if kind == 1:
            require(align == 4096 and addr % align == off % align, ("load alignment", pos))
            yield flags, pos, addr, size, mem


def check_layout(ref, image, inputs, script):
    run(ref, "-o", image, *inputs)
    repeat = image.with_suffix(".repeat")
    run(ref, "-o", repeat, *inputs)
    data = image.read_bytes()
    require(data == repeat.read_bytes() and len(data) < 24576, "unstable or sparse output")
    check_gaps(data, image)
    if not script:
        run(ref, "-o", "runtime", "--runtime", *inputs)
        require(Path("runtime").read_bytes() == data, "ordinary layout changed in runtime mode")
    execute(image, 47)
    run(ref, "--check", image, *inputs)
    run(ref, "--audit", image, *inputs)
    run("strip", "-o", "stripped", image)
    run(ref, "--audit-stripped", "stripped", *inputs)
    table = {key: value for key, (value, _) in symbols(image).items()}
    require(table["get"] == table["_start"] + 64, "wrong intra-section code alignment")
    require(table["right"] == table["left"] + 64, "wrong intra-section data alignment")
    require(table["second"] == table["first"] + 128, "wrong intra-section BSS alignment")
    require(table["last"] == table["second"] + 65536, "wrong trailing BSS")
    require(not any(data[at(data, table["left"])+4:at(data, table["right"])]), "nonzero data gap")

    dirs = struct.unpack_from("<Q", data, 40)[0]
    symoff, length, names = symbol_table(data)
    rows = {}
    for pos in range(symoff+24, symoff+length, 24):
        start = names + struct.unpack_from("<I", data, pos)[0]
        rows[data[start:data.index(0, start)].decode()] = pos
    for output, members, kind, flags, align in [
        (".boot" if script else ".text", ["_start", "get"], 1, 6, 64),
        (".calls" if script else ".text.leaf", ["leaf"], 1, 6, 16),
        (".rw" if script else ".data", ["left", "right"], 1, 3, 64),
        (".zero" if script else ".bss", ["first", "second"], 8, 3, 128),
    ]:
        row, (ty, attrs, addr, off, size) = section(data, output)
        require((ty, attrs, addr) == (kind, flags, table[members[0]]), (output, ty, attrs, addr))
        require(struct.unpack_from("<Q", data, row+48)[0] == align, ("sh_addralign", output))
        for name in members:
            require(struct.unpack_from("<H", data, rows[name]+6)[0] == (row-dirs)//64,
                    ("wrong st_shndx", name))
            require(addr <= table[name] < addr + size, ("outside section", name))
            if kind == 1:
                require(at(data, table[name]) == off + table[name]-addr, ("wrong sh_offset", name))

    ph = list(loads(data))
    require(sorted(p[0] for p in ph) == [4, 4, 5, 6], ("expected four loads", ph))
    [(_, rx, base, size, mem)] = [p for p in ph if p[0] == 5]
    require(base == table["_start"] and size == mem == table["leaf"]+7-base, ("code span", ph))
    [(_, rw, base, size, mem)] = [p for p in ph if p[0] == 6]
    require(base == table["left"] and base+size == max(table["tail"], table["aux"])+4
            and base+mem == table["last"]+4, ("data and BSS span", ph))
    if script:
        require(table["_start"] == 0x410040 and base == 0x412000 and table["table"] == 0x411000,
                ("script addresses", table))
        require(table["right"] < table["aux"] < table["tail"], "selector sort or first claim")
    else:
        require(table["tail"] < table["aux"], "default input order")

    [bss] = named_sections(data, ".zero" if script else ".bss")
    for pos, fmt, value in [
        (rx+4, "I", 7), (rw+4, "I", 4), (rw+32, "Q", table["first"]-base+1),
        (rw+40, "Q", mem-1), (rows["right"]+6, "H", 0), (bss+48, "Q", 1),
    ]:
        changed = bytearray(data)
        struct.pack_into("<"+fmt, changed, pos, value)
        Path("broken").write_bytes(changed)
        run(ref, "--check", "broken", *inputs, failure="image does not satisfy")
        if pos in (rx+4, rw+4, rw+32, rw+40):
            run(ref, "--audit-stripped", "broken", *inputs, failure="observed bytes")
    return table


def check_keep(ref, linkers, files):
    roots = assemble("roots", """
        .section .data.keep,"awG",@progbits,anchor,comdat
        .globl anchor
        anchor: .quad target
        .section .data.target,"aw"
        .globl target
        target: .long 19
        .section .data.dead,"aw"
        .globl unused
        unused: .long 20
        .section .data.sibling_target,"aw"
        .globl sibling_target
        sibling_target: .quad chain
        .section .data.chain,"aw"
        .globl chain
        chain: .long 22
        .section .data.unselected_target,"aw"
        .globl unselected_target
        unselected_target: .long 23
    """)
    loser = assemble("discarded", """
        .section .data.keep,"awG",@progbits,anchor,comdat
        .globl anchor
        anchor: .quad unused
        .section .data.sibling,"awG",@progbits,anchor,comdat
        .globl discarded_sibling
        discarded_sibling: .quad sibling_target
    """)
    dormant = assemble("lazy", """
        .section .data.keep,"aw"
        .globl unrequested
        unrequested: .quad unselected_target
    """)
    run("ar", "rcs", "lazy.a", dormant)
    script = Path("keep.ld")
    script.write_text(SCRIPT.replace("*(.data)", "KEEP(*(.data.keep)) *(.data)"))
    args = ["--gc-sections", "-T", script, *files, roots, "lazy.a"]
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"retained-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 47)
        table = symbols(image)
        require("unused" not in table and "unrequested" not in table, "too many roots")
        data = image.read_bytes()
        field = at(data, table["anchor"][0])
        require(struct.unpack_from("<Q", data, field)[0] == table["target"][0], "lost KEEP edge")
        run(ref, "--audit", image, *args)
    # GNU ld scans every member of the matched group, even in a
    # discarded copy. Only targets participate in subsequent placement.
    for k, pattern in enumerate([".data.keep", ".data.sibling"]):
        script.write_text(SCRIPT.replace("*(.data)", f"KEEP(*({pattern})) *(.data)"))
        for i, linker in enumerate([[ref], *linkers]):
            image = Path(f"losing-group-{k}-{i}")
            run(*linker, "-o", image, *args, loser)
            execute(image, 47)
            chosen = symbols(image)
            require({"unused", "sibling_target", "chain"} <= chosen.keys(), "lost COMDAT edges")
            require(not {"discarded_sibling", "unrequested", "unselected_target"} & chosen.keys(),
                    "revived discarded bytes or dormant member")
            require(("anchor" in chosen) == ("target" in chosen) == (k == 0), "wrong KEEP winner")
            data = image.read_bytes()
            if k == 0:
                field = at(data, chosen["anchor"][0])
                require(struct.unpack_from("<Q", data, field)[0] == chosen["target"][0], "loser won")
            run(ref, "--audit", image, *args, loser)
            run(ref, "--audit-stripped", image, *args, loser)
        run(ref, "--check", f"losing-group-{k}-0", *args, loser)
    run(ref, "--check", "losing-group-0-0", *args, loser, failure="image does not satisfy")
    script.write_text(SCRIPT)
    run(ref, "-o", "collected", *args, loser)
    require(not {"anchor", "target", "sibling_target", "chain", "unused"} & symbols("collected").keys(), "stale KEEP roots")
    run(ref, "--check", "retained-0", *args, failure="image does not satisfy")


def check_kept_table(ref, linkers):
    # The entry calls only the function. KEEP roots the pointer table,
    # whose relocations are the sole reason its targets remain live.
    start = assemble("invoke", """
        .globl _start
        _start: call result
                mov %eax,%edi
                mov $60,%eax
                syscall
    """)
    count = 32
    body = [".globl result\nresult: mov $42,%eax\nret\n"]
    for i in reversed(range(count)):
        body.append(f"""
            .section .rodata.ptr.{i:02d},"a"
            .globl ptr_{i}
            ptr_{i}: .quad item_{i}
        """)
        kind = '.bss,"aw",@nobits' if i % 2 else '.data,"aw",@progbits'
        value = ".skip 8" if i % 2 else f".quad {i+1}"
        body.append(f"""
            .section {kind},unique,{i+1}
            .globl item_{i}
            item_{i}: {value}
        """)
    member = assemble("table", "".join(body))
    run("ar", "rcs", "table.a", member)
    script = Path("table.ld")
    source = """SECTIONS {
        . = 0x440000;
        .code : { *(.text) }
        . = ALIGN(4096);
        .table : { KEEP(*(SORT_BY_NAME(.rodata.ptr.*))) }
        . = ALIGN(4096);
        .items : { *(.data) }
        .zero : { *(.bss) }
    }"""
    script.write_text(source)
    args = ["--gc-sections", "-T", script, start, "table.a"]
    for k, linker in enumerate([[ref], *linkers]):
        image = Path(f"table-{k}")
        run(*linker, "-o", image, *args)
        execute(image, 42)
        data = image.read_bytes()
        table = symbols(image)
        for i in range(count):
            slot = table[f"ptr_{i}"][0]
            addr = table[f"item_{i}"][0]
            require(slot == 0x441000+8*i, "wrong KEEP sort order")
            # The two target sections keep their reverse input order.
            base = 0x442000 + (8*(count//2) if i % 2 else 0)
            index = (count-1-i)//2
            require(addr == base+8*index, ("misplaced table target", i, addr))
            require(struct.unpack_from("<Q", data, at(data, slot))[0] == addr, "lost table edge")
        run(ref, "--audit", image, *args)
    run(ref, "--check", "table-0", *args)
    script.write_text(source.replace("KEEP(*(SORT_BY_NAME(.rodata.ptr.*)))", "*(SORT_BY_NAME(.rodata.ptr.*))"))
    run(ref, "-o", "table-dead", *args)
    require(not any(n.startswith(("ptr_", "item_")) for n in symbols("table-dead")), "stale table")


def check_selectors(ref, linkers, files):
    # The adapter uses the GNU interpretation of REVERSE. In particular,
    # equal names retain input order even when sorted in descending order.
    script = Path("order.ld")
    base = "*(.data) *(SORT_BY_NAME(.data.*)) *(.data*)"
    orphans = """
        SECTIONS {
          . = 0x410040;
          .text : { *(.text) }
          .unused : { *(.text.missing) }
          . = ALIGN(4096);
          .rodata : { *(.rodata) }
          . = ALIGN(4096);
          .data : { *(.data) }
          .bss : { *(.bss) }
        }
    """
    cases = [
        (orphans, (0, 64, 72, 68)),
        (SCRIPT.replace(base, "*(SORT_BY_NAME(SORT_BY_ALIGNMENT(.data*)))"), (4, 0, 8, 12)),
        (SCRIPT.replace(base, "*(REVERSE(.data*))"), (8, 64, 4, 0)),
        # Rebuild the exact-name index after a wildcard. It must not
        # resurrect .data.z, or lose either occurrence of .data.
        (SCRIPT.replace(base, "*(.data.z) *(.data.a*) *(.data.z) *(.data) *(.data*)"), (8, 64, 4, 0)),
        (SCRIPT.replace(base, "KEEP(*(SORT_BY_ALIGNMENT(.data))) *(.data.a*) *(.data) *(.data.z)"), (4, 0, 8, 12)),
    ]
    for i, (source, offsets) in enumerate(cases):
        script.write_text(source)
        args = ["-T", script, *files]
        for j, linker in enumerate([[ref], *linkers]):
            image = Path(f"order-{i}-{j}")
            run(*linker, "-o", image, *args)
            execute(image, 47)
            run(ref, "--audit", image, *args)
            table = symbols(image)
            for name, delta in zip(["left", "right", "aux", "tail"], offsets, strict=True):
                require(table[name][0] == 0x412000 + delta, (linker, name, delta))
            if i == 0 and j == 0:
                data = image.read_bytes()
                require(not list(named_sections(data, ".unused")), "empty match emitted a header")
                for name in [".text.leaf", ".data.z", ".data.a", ".bss.extra"]:
                    section(data, name)
    return len(cases)*len(linkers)


def check_headers(ref, linkers, gnu, files):
    # The leading gap is exactly the header byte count, with no
    # rounding before the first (byte-aligned) input.
    script = Path("headers.ld")
    source = SCRIPT.replace("*(.data)", ". = SIZEOF_HEADERS; *(.data)")
    script.write_text(source)
    args = ["-T", script, *files]
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"sized-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 47)
        size, stride, count = struct.unpack_from("<3H", image.read_bytes(), 52)
        gap = symbols(image)["left"][0] - 0x412000
        actual = size + count*stride
        if i == 0:
            require(count == 5 and gap == actual, "incorrect SIZEOF_HEADERS")
            run(ref, "--check", image, *args)
        if linker in gnu:
            require(gap == actual, (linker, "incorrect GNU header size", gap, actual))
        # An external producer can reserve more headers than it emits.
        # Such an image runs but fails a script using the final size.
        run(ref, "--audit", image, *files)
        run(ref, "--audit", image, *args, failure=None if gap == actual else "load map")

    # Give a different producer an extra PT_NULL. A gap computed with
    # six headers must be accepted only while that sixth row is present.
    script.write_text(source.replace("SIZEOF_HEADERS", "400"))
    other = Path("extra-header")
    run(ref, "-o", other, *args)
    script.write_text(source)
    for mode in ["--audit", "--audit-stripped"]:
        run(ref, mode, other, *args, failure="load map")
    data = bytearray(other.read_bytes())
    require(not any(data[344:400]), "no room for an extra PT_NULL")
    struct.pack_into("<H", data, 56, 6)
    other.write_bytes(data)
    execute(other, 47)
    for mode in ["--audit", "--audit-stripped"]:
        run(ref, mode, other, *args)
    run(ref, "--check", other, *args, failure="image does not satisfy")

    # With five headers the calls require a new load. With six the
    # calls join the first load. Only the second script has a solution.
    choose = SCRIPT.replace(".calls :", ".calls (SIZEOF_HEADERS == 344 ? 0x420000 : 0x410100) :")
    script.write_text(choose)
    run(ref, "-o", "unstable", *args, failure="unsupported script")
    require(not Path("unstable").exists(), "unstable count wrote an image")
    script.write_text(choose.replace("== 344", ">= 344"))
    far = Path("far-calls")
    run(ref, "-o", far, *args)
    execute(far, 47)
    run(ref, "--check", far, *args)
    require(struct.unpack_from("<H", far.read_bytes(), 56)[0] == 6, "wrong fixed point")
    require(symbols(far)["leaf"][0] == 0x420000, "stale script pass")


def check_custom(ref, linkers):
    caller = assemble("custom", """
        .section .startup,"ax"
        .globl _start
        _start:
            call lookup
            add payload(%rip),%eax
            add scratch(%rip),%eax
            mov %eax,%edi
            mov $60,%eax
            syscall
        .section .item.second,"aw"
        .balign 32
        .globl payload
        payload: .long 5
    """)
    helper = assemble("extra", """
        .section .routine.lookup,"ax"
        .balign 32
        .globl lookup
        lookup: mov value(%rip),%eax
                add head(%rip),%eax
                sub trailing(%rip),%eax
                ret
        .section .lookup.table,"a"
        .globl value
        value: .long 37
        .section .item.first,"aw"
        .globl head
        head: .long 1
        .section .scratch.1,"aw",@nobits
        .balign 128
        .globl scratch
        scratch: .skip 256
    """)
    tail = assemble("tail", ".section .rodata\n.globl trailing\ntrailing: .long 1")
    run("ar", "rcs", "custom.a", helper)
    script = Path("custom.ld")
    source = """SECTIONS {
        . = 0x440000;
        .code : { *(.startup) *(.routine.*) }
        . = ALIGN(4096);
        .tables : { *(.lookup*) *(.rodata) }
        . = ALIGN(4096);
        .payload : { *(SORT_BY_NAME(.item.*)) }
        .space : { *(.scratch.*) }
    }"""
    script.write_text(source)
    files = [caller, "--start-group", "custom.a", "--end-group", tail]
    args = ["-T", script, *files]
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"custom-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 42)
        table = symbols(image)
        require(table["lookup"][0] == 0x440020 and table["value"][0] == 0x441000,
                (linker, "custom code and read-only placement"))
        require(table["head"][0] == 0x442000 and table["payload"][0] == 0x442020 and
                table["scratch"][0] == 0x442080, (linker, "custom data placement"))
        run(ref, "--audit", image, *args)
    run(ref, "--check", "custom-0", *args)
    run(ref, "--audit-stripped", "custom-0", *args)
    run(ref, "-o", "no-script", *files)
    execute(Path("no-script"), 42)
    for check in ("--check", "--audit", "--audit-stripped"):
        run(ref, check, "no-script", *files)
    # The lookup member is extracted during the earlier group search.
    # An orphan inserted by the planner must not widen the input profile.
    script.write_text(source.replace("*(.routine.*)", ""))
    run(ref, "-o", "unclaimed", *args, failure="expected ordinary")
    script.write_text(source)
    dormant = assemble("dormant", '.section .private,"a"\n.globl unused\nunused: .long 1')
    run("ar", "rcs", "dormant.a", dormant)
    # An unused member needs no rule. Pulling the very same member into
    # the link requires a selector for its otherwise private section.
    run(ref, "-o", "dormant", *args, "dormant.a")
    require(Path("dormant").read_bytes() == Path("custom-0").read_bytes(), "unused archive changed layout")
    selected = ["-u", "unused", *args, "dormant.a"]
    run(ref, "-o", "unclaimed-private", *selected, failure="expected ordinary")
    script.write_text(source.replace("*(.lookup*)", "*(.lookup*) *(.private)"))
    run(ref, "-o", "dormant-good", *args, "dormant.a")
    require("unused" not in symbols(Path("dormant-good")), "selector extracted a dormant member")
    run(ref, "-o", "selected-private", *selected)
    run(ref, "--check", "selected-private", *selected)
    require(symbols(Path("selected-private"))["unused"][0] == 0x441004, "misplaced selected member")
    execute(Path("selected-private"), 42)
    script.write_text(source)
    for flags, kind in [("awx", "progbits"), ("ax", "nobits"), ("aw", "init_array")]:
        bad = assemble("unsupported", f'.section .item.bad,"{flags}",@{kind}\n.globl illegal\nillegal: .skip 8')
        run(ref, "-o", "unsupported", *args, bad, failure="expected ordinary")


def check_counter(ref, linkers, files):
    script = Path("counter.ld")
    source = SCRIPT.replace("*(.data) *(SORT_BY_NAME(.data.*)) *(.data*)", """
    . = . + 8;
    *(.data)
    . = ALIGN(256);
    ASSERT(. == ADDR(.rw) + 256, "alignment");
    *(SORT_BY_NAME(.data.*))
    *(.data*)
    . = . + 16;
    """).replace("*(.bss*)", "*(.bss) . = ALIGN(512); *(.bss*) . = . + 48;")
    script.write_text(source)
    args = ["--script", script, *files]
    for i, linker in enumerate([[ref], *linkers]):
        image = Path(f"counter-{i}")
        run(*linker, "-o", image, *args)
        execute(image, 47)
        table = symbols(image)
        for name, delta in [("left", 8), ("right", 64), ("aux", 256), ("tail", 260),
                            ("first", 384), ("second", 512), ("last", 512+65536)]:
            require(table[name][0] == 0x412000+delta, (linker, name, table[name]))
        data = image.read_bytes()
        require(section(data, ".rw")[1][-1] == 280, "trailing initialized gap")
        require(section(data, ".zero")[1][-1] == 128+65536+4+48, "trailing BSS gap")
        run(ref, "--audit", image, *args)
    run(ref, "--check", "counter-0", *args)
    run(ref, "--audit-stripped", "counter-0", *args)

    script.write_text(source.replace(". = ALIGN(512)", ". = . + 64M"))
    image = Path("virtual-gap")
    run(ref, "-o", image, *args)
    execute(image, 47)
    require(image.stat().st_size < 24576, "a virtual gap occupied disk space")
    table = symbols(image)
    require(table["last"][0] == table["second"][0]+65536+(64 << 20), "virtual gap")
    run(ref, "--check", image, *args)

    for bad in [
        source.replace("== ADDR", "!= ADDR"),
        source.replace(". = . + 8", ". = . - 1"),
        SCRIPT.replace("*(.data)", ". = . + 64M; *(.data)"),
        source.replace(". = . + 16", ". = . + 64M"),
        source.replace(". = . + 8", "here = . / 0"),
        source.replace("*(.text.*)", "*(.text.*) ASSERT(DEFINED(missing), \"defined\");"),
        source.replace(".boot :", ".empty : { . = . + 1; } .boot :"),
    ]:
        script.write_text(bad)
        run(ref, "-o", "refused", *args, failure="unsupported script")
        require(not Path("refused").exists(), "refused counter wrote an image")

    # Alignment alone could otherwise request the same huge file gap.
    raw = bytearray(Path(files[1]).read_bytes())
    [row] = named_sections(raw, ".data")
    struct.pack_into("<Q", raw, row+48, 1 << 30)
    Path("wide.o").write_bytes(raw)
    script.write_text(SCRIPT)
    run(ref, "-o", "refused", "-T", script, files[0], "wide.o", failure="unsupported script")
    require(not Path("refused").exists(), "oversized initialized gap wrote an image")


def check_padding(ref):
    # Read the gap inside .data, the gaps before .data.x and .bss,
    # and the gap between two inputs to .bss.
    entry = assemble("read_gaps", """
        .global _start
        _start:
            mov first(%rip),%dil
            xor $1,%dil
            or inner-1(%rip),%dil
            or outer-1(%rip),%dil
            or zero-1(%rip),%dil
            or last-1(%rip),%dil
            mov $60,%eax
            syscall
        .data
        .global first
        first: .byte 1
        .section .data.x,"aw"
        .balign 64
        .global outer
        outer: .byte 2
        .bss
        .balign 64
        .global zero
        zero: .skip 1
    """)
    extra = assemble("gap_inputs", """
        .data
        .balign 64
        .global inner
        inner: .byte 3
        .bss
        .balign 64
        .global last
        last: .skip 1
    """)
    padding_case(ref, "gaps", [entry, extra])
    script = Path("padding.ld")
    script.write_text("""
        PHDRS {
          code PT_LOAD FILEHDR PHDRS FLAGS(5);
          data PT_LOAD FLAGS(6);
          stack PT_GNU_STACK FLAGS(6);
        }
        SECTIONS {
          .text 0x400000 + SIZEOF_HEADERS : { *(.text) } :code
          .data 0x402000 : { *(.data) } :data
          .more 0x402080 : { *(.data.x) }
          .zero 0x4020c0 (NOLOAD) : { *(.bss) }
        }
    """)
    padding_case(ref, "declared-gaps", ["-T", script, entry, extra])


def padding_case(ref, name, args):
    image = Path(name)
    run(ref, "-o", image, *args)
    execute(image, 0)
    original = image.read_bytes()
    data = bytearray(original)
    run(ref, "--check", image, *args)
    run(ref, "--audit", image, *args)
    run(ref, "--audit-stripped", without_sections(data), *args)
    table = symbols(image)
    addresses = [table[key][0] for key in ("inner", "outer", "zero", "last")]
    [(_, row, start, filesz, memsz)] = [p for p in loads(data) if p[0] == 6]
    require(addresses == [start + 64*i for i in range(1, 5)], "gap addresses")
    require((filesz, memsz) == (129, 257), "zero tail extent")
    off = struct.unpack_from("<Q", data, row+8)[0]
    require(data[off+1:off+64] == data[off+65:off+128] == bytes(63), (name, "initialized padding"))
    # Bytes past p_filesz on the same page must be zero in memory even
    # if the physical file has nonzero data at those offsets.
    data[off+191] = data[off+255] = 0x40
    image.write_bytes(data)
    run(ref, "--check", image, *args)
    execute(image, 0)
    # The constructor initializes file-backed padding.
    # Validation leaves such padding unconstrained.
    data[off+63], data[off+127] = 1, 2
    image.write_bytes(data)
    run(ref, "--check", image, *args)
    execute(image, 3)
    # A repair must restore every gap, including the intentionally
    # corrupted padding that the field validator leaves unconstrained.
    repaired = Path(name + "-repaired")
    run(ref, "--repair", image, "-o", repaired, *args)
    require(repaired.read_bytes() == original, (name, "repair retained stale padding"))
    execute(repaired, 0)


def check_mixed_alignment(ref):
    obj = assemble("mixed", """
        .globl _start
        _start:
            mov first(%rip),%edi
            add wide(%rip),%edi
            add second(%rip),%edi
            mov $60,%eax
            syscall
        .section .bss.aligned,"aw",@nobits,unique,1
        .globl first
        shared_label:
        first: .skip 4
        .section .bss.aligned,"aw",@nobits,unique,2
        .balign 1048576
        .globl wide
        wide: .skip 4
    """)
    other = assemble("sibling", """
        .section .bss.aligned,"aw",@nobits
        .balign 32
        .globl second
        shared_label:
        second: .skip 4
    """)
    image = Path("interleaved")
    run(ref, "-o", image, obj, other)
    run(ref, "--check", image, obj, other)
    run(ref, "--audit", image, obj, other)
    execute(image, 0)
    data = image.read_bytes()
    table = symbols(image)
    first, wide, second = (table[k][0] for k in ("first", "wide", "second"))
    require(first % 32 == 0 and second == first+32, "ordinary siblings were separated")
    require(wide > second and wide % 1048576 == 0 and len(data) < 24576, "over-aligned BSS")
    rows = [struct.unpack_from("<3Q", data, p+16) for p in named_sections(data, ".bss.aligned")]
    require([(addr, size) for addr, _, size in rows] == [(first, 36), (wide, 4)], rows)
    require([(a, f, m) for flags, _, a, f, m in loads(data) if flags == 6] ==
            [(first, 0, 36), (wide, 0, 4)], "a large gap consumed space")

    # The emitted directory uses the first copy of each name. Changing
    # just the index to another copy preserves the observable layout.
    symoff, length, _ = symbol_table(data)
    for text, names, entries in [
        (b".bss.aligned", ".shstrtab", named_sections(data, ".bss.aligned")),
        (b"shared_label", ".strtab", range(symoff, symoff+length, 24)),
    ]:
        _, (_, _, _, pool, size) = section(data, names)
        name = b"\0" + text + b"\0"
        initial = data.index(name, pool, pool+size)+1
        duplicate = data.index(name, initial, pool+size)+1
        rows = [p for p in entries if pool+struct.unpack_from("<I", data, p)[0] == initial]
        require(len(rows) == 2, ("first name offset", text, rows))
        changed = bytearray(data)
        struct.pack_into("<I", changed, rows[1], duplicate-pool)
        Path("alternate").write_bytes(changed)
        run(ref, "--check", "alternate", obj, other, failure="image does not satisfy")
        run(ref, "--audit", "alternate", obj, other)


def many_inputs(ref):
    # One program header per input would exceed Linux's 64 KiB PHDR limit.
    count = 1172
    obj = assemble("many", ".global _start\n_start: mov $60,%eax; xor %edi,%edi; syscall\n" +
                   "".join(f'.section .bss,"aw",@nobits,unique,{i+1}\n.skip 1\n' for i in range(count)))
    image = Path("many")
    run(ref, "-o", image, obj)
    execute(image, 0)
    data = image.read_bytes()
    require(len(list(loads(data))) == 3, "contribution count leaked into load count")
    require(section(data, ".bss")[1][-1] == count, "missing input occurrence")

    # Distinct names require all their headers, yet only one writable
    # load. Even the last zero-filled byte is read by the executable.
    extra = assemble("distinct", """
        .globl _start
        _start:
            movzbl final_byte(%rip),%edi
            mov $60,%eax
            syscall
        .data
        .long 1
    """ + "".join(f'.section .bss.s{i},"aw",@nobits\n.skip 1\n' for i in range(count-1))
        + f'.section .bss.s{count-1},"aw",@nobits\nfinal_byte: .skip 1\n')
    image = Path("separate")
    run(ref, "-o", image, extra)
    execute(image, 0)
    data = image.read_bytes()
    ph = list(loads(data))
    require([p[0] for p in ph] == [4, 5, 6], "section count leaked into load count")
    _, phdr, base, size, mem = ph[-1]
    require(size == 4 and mem == count+4, ("distinct section extent", size, mem))
    disk = struct.unpack_from("<Q", data, phdr+8)[0]
    shoff = struct.unpack_from("<Q", data, 40)[0]
    require(struct.unpack_from("<H", data, 60)[0] == count+6, "missing distinct sections")
    for i in range(count):
        values = struct.unpack_from("<I4Q", data, shoff+64*(3+i)+4)
        require(values == (8, 3, base+4+i, disk+4, 1), ("NOBITS row", i, values))
    require(section(data, f".bss.s{count-1}")[1][-3] == base+3+count, "last NOBITS address")
    many_outputs(ref, loads, count, extra)


def check(ref, bald):
    common = ["-static", "-e", "_start", "--build-id=none"]
    gnu = [["ld.bfd", *common]]
    if bald:
        gnu.append([bald, "--flavor", "ld.bfd", "--no-incremental", *common])
    linkers = gnu + ([[bald, "--no-incremental", *common]] if bald else [])
    files = objects()
    cursor_mutations = check_cursors(ref, linkers, loads)
    check_custom(ref, linkers)
    check_keep(ref, linkers, files)
    check_kept_table(ref, linkers)
    extra = check_selectors(ref, gnu, files)
    extra += check_patterns(ref, linkers)
    extra += check_file_rules(ref, linkers, gnu)
    extra += check_sources(ref, linkers, gnu)
    extra += check_insert(ref, linkers, gnu)
    extra += check_common_rules(ref, linkers)
    extra += check_discard(ref, linkers, gnu)
    extra += check_symbols(ref, linkers, gnu)
    extra += check_provide(ref, linkers, gnu)
    extra += check_roots(ref, linkers, gnu)
    segments, segment_mutations = check_phdr(ref, linkers, loads)
    packed, packed_mutations = check_packed_inputs(ref, linkers)
    vacant, vacant_mutations = check_vacant(ref, linkers, gnu)
    wide, wide_mutations = check_wide(ref, linkers, loads)
    fills, fill_mutations = check_fill(ref, gnu)
    subaligned, sub_mutations = check_subalign(ref, gnu)
    note_links, note_mutations = check_declared_notes(ref, gnu, linkers)
    extra += segments + packed + vacant + wide + fills + subaligned + note_links
    segment_mutations += packed_mutations + vacant_mutations + wide_mutations + fill_mutations
    overlays, overlay_mutations = check_overlay(ref, gnu)
    extra += overlays
    segment_mutations += sub_mutations + note_mutations + overlay_mutations
    extra += check_empty(ref, linkers)
    extra += check_forward(ref, linkers)
    extra += check_memory(ref, linkers, gnu, loads)
    extra += check_load_addresses(ref, linkers, gnu, loads)
    extra += check_output_alignment(ref, linkers, gnu)
    extra += check_assignments(ref, linkers)
    extra += check_reservations(ref, linkers, gnu, loads)
    extra += check_globals(ref, linkers)
    extra += check_data(ref, linkers, gnu)
    check_counter(ref, linkers, files)
    check_headers(ref, linkers, gnu, files)
    check_mixed_alignment(ref)
    many_inputs(ref)
    check_padding(ref)
    script = Path("placement.ld")
    script.write_text(SCRIPT)
    check_layout(ref, Path("packed"), files, False)
    args = ["-T", script, *files]
    expected = check_layout(ref, Path("scripted"), args, True)
    run(ref, "--check", "scripted", *files, "--script=placement.ld")
    for i, linker in enumerate(linkers):
        external = Path(f"other-{i}")
        run(*linker, "-o", external, *args)
        execute(external, 47)
        run(ref, "--audit", external, *args)
        table = symbols(external)
        for name, value in expected.items():
            require(table[name][0] == value, (linker, name, table[name][0], value))

    # A different but internally consistent layout is fine until a
    # script constrains its addresses. Both audits must enforce them.
    run(ref, "--audit", "scripted", *files)
    script.write_text(SCRIPT.replace("0x410040", "0x420040"))
    run(ref, "--check", "scripted", *args, failure="image does not satisfy")
    for mode in ["--audit", "--audit-stripped"]:
        run(ref, mode, "scripted", *args, failure="load map")
    run(ref, "-o", "runtime-script", "--runtime", *args)
    run(ref, "--check", "runtime-script", "--runtime", *args)
    execute(Path("runtime-script"), 47)
    run(ref, "-o", "refused", *args, "--script=placement.ld", failure="usage:")

    # Cross-section expressions and a distant NOBITS-only load.
    sparse = SCRIPT.replace(".calls :", ".calls ALIGN(ADDR(.boot) + SIZEOF(.boot), 16) :")
    script.write_text(sparse.replace(".zero :", ".zero 0x800000 :"))
    run(ref, "-o", "sparse", *args)
    run(ref, "--check", "sparse", *args)
    run(ref, "--audit", "sparse", *args)
    execute(Path("sparse"), 47)
    data = Path("sparse").read_bytes()
    require(len(data) < 24576, "virtual gap occupied file space")
    require(any(p[2:] == (0x800000, 0, 128+65536+4) for p in loads(data)), "missing BSS load")

    for bad in [
        "SECTIONS {",
        SCRIPT.replace("0x410040", "DEFINED(get) ? 1 : 0x410040"),
        SCRIPT.replace("0x410040", "0x400000"),
        SCRIPT.replace("0x410040", "0x410041").replace(".boot :", ".boot 0x410041 :"),
        SCRIPT.replace(". = ALIGN(4096);", "", 1),
        SCRIPT.replace("*(.text)", "*(.text .data)"),
        SCRIPT.replace("*(.data)", "*(.data .bss)"),
        SCRIPT.replace("*(.data)", "BYTE(unknown) *(.data)"),
    ]:
        script.write_text(bad)
        run(ref, "-o", "refused", *args, failure="unsupported script")
        require(not Path("refused").exists(), "refusal wrote an output")
    print(f"Packed layout: default, scripted, custom, GC and many-input links, {9*len(linkers)+extra} external links, "
          f"{39 + cursor_mutations + segment_mutations} image mutations, padding, sparse BSS, separate cursors and script controls passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve(strict=True)
    bald = args.bald.resolve(strict=True) if args.bald else None
    with tempfile.TemporaryDirectory() as directory, chdir(directory):
        check(ref, bald)


if __name__ == "__main__":
    main()
