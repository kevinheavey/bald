"""Exercise the x86-64 GOT planner on real objects, including alternate linkers."""

import argparse
from contextlib import chdir
from pathlib import Path
import re
import shutil
import struct
import tempfile

from link_reference import named_sections
from link_reference_layout import loads
from link_reference_script_symbols import symbol_offset
from link_reference_tools import assemble, at, execute, require, run, symbols
from link_pic_strip import check_stripping
from link_pic_script_pie import check_script_pie


def section(data, name):
    [header] = named_sections(data, name)
    return struct.unpack_from("<QQQ", data, header + 16)


def damage(ref, args, data, *offsets):
    for pos in offsets:
        broken = bytearray(data)
        broken[pos] ^= 1
        Path("damaged").write_bytes(broken)
        run(ref, "--check", "damaged", *args, failure="does not satisfy")


def link(ref, name, args, expected, others=()):
    path = Path(name)
    run(ref, "-o", path, *args)
    run(ref, "--check", path, *args)
    execute(path, expected)
    run(ref, "-o", name + "-again", *args)
    data = path.read_bytes()
    require(data == Path(name + "-again").read_bytes(), "nondeterministic PIC image")
    for linker in others:
        other = Path(name + "-" + Path(linker).name)
        run(linker, "-static", "-o", other, *args)
        execute(other, expected)
    return data, symbols(path)


def rip(data, addr, opcode):
    pos = at(data, addr)
    require(data[pos:pos+len(opcode)] == opcode, (opcode, data[pos:pos+len(opcode)]))
    disp, = struct.unpack_from("<i", data, pos + len(opcode))
    return addr + len(opcode) + 4 + disp


def without_tables(data):
    # Keep only the program headers and their loads. Erase all links
    # to the section table, then truncate the appended tables.
    phoff, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    end = phoff + 56*count
    last = end
    for at_header in range(phoff, end, 56):
        kind, _, pos, _, _, size = struct.unpack_from("<IIQQQQ", data, at_header)
        if kind == 1:
            last = max(last, pos + size)
    buf = bytearray(data[:last])
    struct.pack_into("<Q", buf, 40, 0)
    struct.pack_into("<HHH", buf, 58, 0, 0, 0)
    return buf


def no_labels(ref, data, args, damage):
    buf = without_tables(data)
    Path("stripped").write_bytes(buf)
    run(ref, "--audit-stripped", "stripped", *args)
    run(ref, "--audit", "stripped", *args, failure="uncaught exception")
    for pos in damage:
        buf[pos] ^= 1
        Path("fault").write_bytes(buf)
        run(ref, "--audit-stripped", "fault", *args, failure="uncaught exception")
        buf[pos] ^= 1


def audit_shared(ref, others, args):
    # Check what real producers emitted, without fixing a particular
    # order or address for the table. Both uses of each key must agree.
    for name in ["shared", *("shared-" + Path(tool).name for tool in others)]:
        run(ref, "--audit", name, *args)
        data = Path(name).read_bytes()
        syms = symbols(name)
        a = rip(data, syms["_start"][0], b"\x4c\x8b\x15")
        b = rip(data, syms["invoke"][0], b"\xff\x15")
        require(a == rip(data, syms["fetch"][0], b"\x48\x8b\x05"), "external data slot")
        require(b == rip(data, syms["relay"][0], b"\xff\x25"), "external call slot")
        faults = [at(data, a), at(data, b), at(data, syms["invoke"][0])+2,
                  at(data, syms["fetch"][0])+3]
        no_labels(ref, data, args, faults)
        for pos in faults:
            broken = bytearray(data)
            broken[pos] ^= 1
            Path("broken").write_bytes(broken)
            run(ref, "--audit", "broken", *args, failure="do not implement GOT references")

    for linker in others:
        audit_got_pie(ref, linker, args)

    # Swap both physical slots and retarget all instructions. This
    # implements the same inputs with a different allocation order.
    swapped = bytearray(Path("shared").read_bytes())
    syms = symbols("shared")
    va, pos, _ = section(swapped, ".got")
    struct.pack_into("<QQ", swapped, pos, syms["fetch"][0], syms["value"][0])
    for label, op_size, slot in [("_start", 3, va+8), ("fetch", 3, va+8),
                                 ("relay", 2, va), ("invoke", 2, va)]:
        field = syms[label][0] + op_size
        struct.pack_into("<i", swapped, at(swapped, field), slot-field-4)
    path = Path("swapped")
    path.write_bytes(swapped)
    path.chmod(0o700)
    execute(path, 42)
    run(ref, "--audit", path, *args)
    run(ref, "--check", path, *args, failure="does not satisfy")
    run(ref, "--audit-stripped", path, *args)


def audit_got_pie(ref, linker, args):
    # The user entry is observed after the producer's relative loader.
    # Both GOT slots must receive a visit, despite the four references.
    for pack in ("pack-relative-relocs", "nopack-relative-relocs"):
        path = Path("external-" + Path(linker).name + "-" + pack)
        opts = ["-z", pack, *args]
        run(linker, "-static", "-pie", "--no-dynamic-linker", "-o", path, *opts)
        run(ref, "--audit", path, "-static-pie", *opts)
        run(ref, "--check", path, "-static-pie", *opts, failure="does not satisfy")
        data = path.read_bytes()
        table = ".relr.dyn" if pack == "pack-relative-relocs" else ".rela.dyn"
        _, pos, size = section(data, table)
        if table == ".rela.dyn":
            require(size == 48, "expected exactly two GOT relocations")
            # Reverse the two actions. The same load result must follow.
            reordered = bytearray(data)
            reordered[pos:pos+size] = data[pos+24:pos+size] + data[pos:pos+24]
            Path("reverse").write_bytes(reordered)
            run(ref, "--audit", "reverse", "-static-pie", *opts)
            # Repeating one action leaves another slot unrelocated.
            reordered[pos:pos+24] = reordered[pos+24:pos+size]
            Path("duplicate").write_bytes(reordered)
            run(ref, "--audit", "duplicate", "-static-pie", *opts,
                failure="inconsistent static PIE relocation table")
        phoff, = struct.unpack_from("<Q", data, 32)
        count, = struct.unpack_from("<H", data, 56)
        [dynamic] = [p for p in range(phoff, phoff + count * 56, 56)
                     if struct.unpack_from("<I", data, p)[0] == 2]
        bad = bytearray(data)
        struct.pack_into("<I", bad, dynamic, 3)  # PT_INTERP
        Path("interpreter").write_bytes(bad)
        run(ref, "--audit", "interpreter", "-static-pie", *opts, failure="expected static PT_LOAD")
        syms = symbols(path)
        field = at(data, syms["fetch"][0]) + 3
        no_labels(ref, data, ["-static-pie", *opts], [pos, 24, field, dynamic])
        for offset, msg in [(pos, "inconsistent static PIE relocation table"),
                            (24, "wrong entry point"), (field, "invalid static PIE program map")]:
            broken = bytearray(data)
            broken[offset] ^= 1
            Path("invalid").write_bytes(broken)
            run(ref, "--audit", "invalid", "-static-pie", *opts, failure=msg)


def shared(ref, others):
    start = assemble("start", """
        .globl _start
        _start:
            mov value@GOTPCREL(%rip),%r10
            mov (%r10),%edi
            call relay
            cmp %eax,%edi
            jne failed
        .globl invoke
        invoke:
            call *fetch@GOTPCREL(%rip)
            add %eax,%edi
            mov $60,%eax
            syscall
        failed: ud2
        .globl relay
        relay: jmp *fetch@GOTPCREL(%rip)
    """)
    fetch = assemble("fetch", """
        .globl fetch
        fetch:
            mov value@GOTPCREL(%rip),%rax
            mov (%rax),%eax
            ret
        .section .text.unused,"ax"
        dead:
            mov unused@GOTPCREL(%rip),%rax
        .section .data.unused,"aw"
        .globl unused
        unused: .quad 1
    """)
    value = assemble("value", ".data; .globl value; value: .long 21")
    run("ar", "rcs", "library.a", fetch, value)
    args = ["--gc-sections", start, "library.a"]
    run(ref, "-o", "failed", "--relax-gp", *args, failure="gp relaxation requires RISC-V")
    indirect = ["--no-relax", *args]
    data, syms = link(ref, "shared", indirect, 42, others)
    require("unused" not in syms, "GC retained a dead GOT use")
    va, pos, size = section(data, ".got")
    require(size == 16 and va % 8 == 0 and at(data, va) == pos, "expected two slots")
    require(struct.unpack_from("<QQ", data, pos) == (syms["value"][0], syms["fetch"][0]),
            "wrong GOT contents")
    require(rip(data, syms["_start"][0], b"\x4c\x8b\x15") ==
            rip(data, syms["fetch"][0], b"\x48\x8b\x05") == va, "slots not shared")
    require(rip(data, syms["invoke"][0], b"\xff\x15") == va + 8, "call slot")
    require(rip(data, syms["relay"][0], b"\xff\x25") == va + 8, "shared jump slot")
    damage(ref, indirect, data, pos, pos+8, at(data, syms["_start"][0])+3,
           at(data, syms["fetch"][0])+3)
    audit_shared(ref, others, indirect)
    data, syms = link(ref, "relaxed", args, 42, others)
    run(ref, "--audit", "relaxed", *args)
    no_labels(ref, data, args, [at(data, syms["invoke"][0])+2])
    require(not list(named_sections(data, ".got")), "unused GOT after relaxation")
    require(rip(data, syms["_start"][0], b"\x4c\x8d\x15") ==
            rip(data, syms["fetch"][0], b"\x48\x8d\x05") == syms["value"][0], "LEA target")
    require(rip(data, syms["invoke"][0], b"\x67\xe8") == syms["fetch"][0], "direct call")
    require(rip(data, syms["relay"][0], b"\x67\xe9") == syms["fetch"][0], "direct jump")
    damage(ref, args, data, at(data, syms["_start"][0])+1, at(data, syms["invoke"][0]),
           at(data, syms["relay"][0])+1)
    run(ref, "--check", "relaxed", *indirect, failure="does not satisfy")
    run(ref, "--check", "shared", *args, failure="does not satisfy")

    # Both external PIE controls retained two slots. The reference
    # can remove all four indirections and enter the program directly.
    opts = ["-static-pie", "--relax", *args]
    pie, labels = link(ref, "all-direct", opts, 42)
    for tab in (".got", ".relr.dyn", ".rela.dyn", ".pic.start"):
        require(not list(named_sections(pie, tab)), "unexpected " + tab)
    require(struct.unpack_from("<Q", pie, 24)[0] == labels["_start"][0], "unexpected bootstrap")
    run(ref, "--audit", "all-direct", *opts)
    no_labels(ref, pie, opts, [at(pie, labels["invoke"][0])+2])
    for bias in (-0x200000, 0x2000000000):
        at_bias(pie, bias)

    # A live input part without an incoming edge needs a label.
    orphan = assemble("orphan", ".section .rodata; .globl extra; extra: .long 13")
    with_extra = ["--no-relax", start, "library.a", orphan]
    run(ref, "-o", "extra", *with_extra)
    run(ref, "--audit", "extra", *with_extra)
    run(ref, "--audit-stripped", "extra", *with_extra, failure="cannot locate every PIC")

    # Plain GOTPCREL has no relaxation promise. Its two uses still share one slot.
    run("as", "--64", "-mrelax-relocations=no", "-o", "plain.o", source="""
        .globl _start,second
        _start: mov value@GOTPCREL(%rip),%rax
        second: mov value@GOTPCREL(%rip),%r10
        mov (%rax),%edi
        add (%r10),%edi
        mov $60,%eax
        syscall
        .section .note.GNU-stack,"",@progbits
    """)
    data, syms = link(ref, "plain", ["plain.o", value], 42, others)
    va, pos, size = section(data, ".got")
    require(size == 8 and struct.unpack_from("<Q", data, pos)[0] == syms["value"][0], "plain GOT")
    require(rip(data, syms["_start"][0], b"\x48\x8b\x05") ==
            rip(data, syms["second"][0], b"\x4c\x8b\x15") == va, "plain displacement")


def storage(ref, others):
    """The linker's own table after an object with COMMON storage, whose
    last symbol is absolute."""
    start = assemble("table", """
        .globl _start
        _start:
            mov buffer@GOTPCREL(%rip),%r10
            push limit@GOTPCREL(%rip)
            pop %rdi
            mov %edi,(%r10)
            mov buffer(%rip),%edi
            mov $60,%eax
            syscall
        .comm buffer,64,16
    """)
    last = assemble("limit", ".globl limit; .set limit,9; .set own,5; .data; .long own")
    link(ref, "storage", [start, last], 9, others)


def lazy_members(ref, others):
    # The only GOT use is in the last member. Its dependency comes earlier,
    # just after a dormant executable-stack request.
    entry = assemble("pick-entry", """
        .globl _start
        _start: call fetch; mov %eax,%edi; mov $60,%eax; syscall
    """)
    target = assemble("pick-data", ".data; .globl value; value: .long 42")
    fetch = assemble("pick-fetch", """
        .globl fetch
        fetch: mov value@GOTPCREL(%rip),%rax; mov (%rax),%eax; ret
    """)
    run("as", "--64", "-o", "stack.o", source="""
        .globl trampoline
        trampoline: ret
        .section .note.GNU-stack,"x",@progbits
    """)
    for name, mode in [("pick", "rcs"), ("pick-thin", "rcsT")]:
        archive = name + ".a"
        run("ar", mode, archive, "stack.o", target, fetch)
        args = ["--no-relax", "--gc-sections", entry, archive]
        for pie in (False, True):
            opts = ["-static-pie", *args] if pie else args
            path = name + ("-pie" if pie else "-fixed")
            data, syms = link(ref, path, opts, 42, () if pie else others)
            got, pos, n = section(data, ".got")
            require("trampoline" not in syms and n == 8, "wrong lazy selection")
            require(struct.unpack_from("<Q", data, pos)[0] == syms["value"][0], "wrong lazy slot")
            if pie:
                require(decode_relr(data) == [got], "wrong lazy relocation")
                at_bias(data, -0x200000)
            else:
                run(ref, "--audit", path, *opts)
            run(ref, "-o", "bad-stack", "-u", "trampoline", *opts, failure="unsupported stack request")
            require(not Path("bad-stack").exists(), "selected executable stack escaped inspection")


def bindings(ref, others):
    # Normal, undefined weak, and absolute targets use different value rules.
    start = assemble("bindings", """
        .weak missing
        .globl _start
        _start:
            mov missing@GOTPCREL(%rip),%rax
            mov limit@GOTPCREL(%rip),%rdi
            add %eax,%edi
            mov $60,%eax
            syscall
    """)
    data, _ = link(ref, "bindings", ["--defsym=limit=42", start], 42, others)
    _, pos, size = section(data, ".got")
    require(size == 16 and struct.unpack_from("<QQ", data, pos) == (0, 42), "fixed values")
    # Local names must not be interned across input symbol tables.
    files = [assemble("local" + fn, f"""
        .globl {fn}
        {fn}: mov item@GOTPCREL(%rip),%rax; mov (%rax),%eax; ret
        .data
        item: .long {n}
    """) for fn, n in [("one", 10), ("two", 32)]]
    caller = assemble("local_start", """
        .globl _start
        _start: call one; mov %eax,%edi; call two; add %eax,%edi; mov $60,%eax; syscall
    """)
    data, _ = link(ref, "locals", ["--no-relax", caller, *files], 42, others)
    _, pos, size = section(data, ".got")
    targets = struct.unpack_from("<QQ", data, pos)
    require(size == 16 and [data[at(data, x)] for x in targets] == [10, 32], "aliased local keys")

    # A live GNU unique definition determines the OS ABI even when
    # the image uses its own entry point and dynamic directory.
    entry = assemble("unique-start", """
        .globl _start
        _start: mov answer@GOTPCREL(%rip),%rax
                mov (%rax),%edi
                mov $60,%eax
                syscall
    """)
    definition = assemble("unique-data", """
        .data
        .globl answer
        .type answer,@gnu_unique_object
        answer: .long 42
    """)
    args = ["-static-pie", "--no-relax", entry, definition]
    data, _ = link(ref, "unique-pie", args, 42)
    info = symbol_offset(data, "answer") + 4
    require(data[7] == 3 and data[info] == 0xa1, "lost GNU unique binding or ABI")
    require(decode_relr(data) == [section(data, ".got")[0]], "missing unique slot")
    damage(ref, args, data, 7, info)
    at_bias(data, 0x40000000)


def at_bias(data, bias):
    # Force a particular bias even on hosts without ASLR. Only the
    # kernel-facing headers change. All code, pointers and RELR words
    # retain their original link-time contents.
    image = bytearray(data)
    struct.pack_into("<H", image, 16, 2)
    entry, phoff = struct.unpack_from("<QQ", data, 24)
    struct.pack_into("<Q", image, 24, entry + bias)
    count, = struct.unpack_from("<H", data, 56)
    for i in range(count):
        off = phoff + 56*i
        if struct.unpack_from("<I", data, off)[0] in (1, 2, 4, 7, 0x6474e550, 0x6474e553):
            addr, = struct.unpack_from("<Q", data, off+16)
            struct.pack_into("<QQ", image, off+16, addr+bias, addr+bias)
    path = Path("biased")
    path.write_bytes(image)
    path.chmod(0o700)
    execute(path, 42)


def decode_relr(data):
    va, pos, size = section(data, ".relr.dyn")
    require(at(data, va) == pos and size % 8 == 0, "bad RELR placement")
    sites = []
    cursor = None
    for word, in struct.iter_unpack("<Q", data[pos:pos+size]):
        if word & 1:
            require(cursor is not None, "bitmap before address")
            sites.extend(cursor+8*i for i in range(63) if word & (2 << i))
            cursor += 504
        else:
            sites.append(word)
            cursor = word + 8
    return sites


def external_pie(ref, linker, args):
    # These producers leave relocation to a runtime. Apply their own
    # independently decoded RELR streams before entering the same code.
    path = Path("pie-" + Path(linker).name)
    run(linker, "-static", "-pie", "--no-dynamic-linker", "-z", "pack-relative-relocs",
        "-o", path, *args)
    # GNU ld may substitute an immediate for the undefined weak
    # load and leave an R_X86_64_NONE row even with --no-relax.
    if linker != "ld.bfd":
        run(ref, "--audit", path, "-static-pie", *args)
    data = path.read_bytes()
    syms = symbols(path)
    ptr = syms["pointers"][0]
    value = syms["value"][0]
    got, pos, size = section(data, ".got")
    [slot] = [got+i for i in range(0, size, 8) if struct.unpack_from("<Q", data, pos+i)[0] == value]
    sites = decode_relr(data)
    require(sites == sorted([slot, *(ptr+8*i for i in [*range(65), 67])]), "external RELR sites")
    for bias in (0x40000000, 0x2000000000):
        loaded = bytearray(data)
        for addr in sites:
            pos = at(data, addr)
            initial, = struct.unpack_from("<Q", data, pos)
            require(initial == value - (8 if addr == ptr+67*8 else 0), "external implicit addend")
            struct.pack_into("<Q", loaded, pos, initial+bias)
        at_bias(loaded, bias)


def static_pie(ref, others):
    # Span more than one bitmap. A fixed word and an absent weak symbol
    # must survive between relative pointers, including a negative addend.
    start = assemble("pie-start", """
        .weak absent
        .globl _start
        _start:
            cmpq $1,(%rsp)
            jne failed
            lea value(%rip),%rdi
            mov value@GOTPCREL(%rip),%r10
            cmp %rdi,%r10
            jne failed
            mov absent@GOTPCREL(%rip),%rax
            test %rax,%rax
            jne failed
            lea pointers(%rip),%rsi
            mov $65,%ecx
        again:
            lodsq
            cmp %rdi,%rax
            jne failed
            loop again
            lodsq
            cmp $17,%rax
            jne failed
            lodsq
            test %rax,%rax
            jne failed
            lodsq
            add $8,%rax
            cmp %rdi,%rax
            jne failed
            mov (%r10),%edi
            mov $60,%eax
            syscall
        failed: ud2
        .data
        .balign 8
        .globl pointers
        pointers:
            .rept 65
            .quad value
            .endr
            .quad constant,absent,value-8
    """)
    value = assemble("pie-value", ".data; .globl value; value: .long 42")
    args = ["--no-relax", "--defsym=constant=17", start, value]
    for linker in others:
        output = Path("control-" + Path(linker).name)
        run(linker, "-static", "-o", output, *args)
        execute(output, 42)
        external_pie(ref, linker, args)
    for relax in (False, True):
        name = "pie-relaxed" if relax else "pie"
        opts = ["-static-pie", *args, "--relax" if relax else "--no-relax"]
        data, syms = link(ref, name, opts, 42)
        check_stripping(name)
        require(struct.unpack_from("<H", data, 16)[0] == 3, "expected ET_DYN")
        ph = run("readelf", "-lW", name)
        require("INTERP" not in ph and "DYNAMIC" in ph, "unexpected program headers")
        dynamic = run("readelf", "-dW", name)
        require("(RELR)" in dynamic and "(RELRSZ)" in dynamic and "(RELRENT)" in dynamic
                and "(NEEDED)" not in dynamic, "bad dynamic directory")
        got, goff, size = section(data, ".got")
        require(size == (8 if relax else 16), "unexpected weak slot")
        require(struct.unpack_from("<Q", data, goff+size-8)[0] == 0, "weak GOT contents")
        ptr = syms["pointers"][0]
        expected = [ptr+8*i for i in [*range(65), 67]]
        if not relax:
            expected.append(got)
        require(decode_relr(data) == sorted(expected), "incorrect relative sites")
        _, relr, n = section(data, ".relr.dyn")
        require(n < 8*len(expected), "RELR was not compressed")
        _, dyn, _ = section(data, ".dynamic")
        entry, = struct.unpack_from("<Q", data, 24)
        damage(ref, opts, data, 16, 24, at(data, entry), relr, relr+n-1,
               dyn+8, dyn+24, at(data, ptr), at(data, ptr+65*8), goff)
        for bias in (-0x200000, 0, 0x40000000, 0x2000000000):
            at_bias(data, bias)
    simple = assemble("simple", """
        .globl _start
        _start: mov $42,%edi; mov $60,%eax; syscall
    """)
    data, syms = link(ref, "simple", ["-static-pie", simple], 42)
    check_stripping("simple")
    shadow = assemble("shadow", '.section .hash,"a",@progbits; .long 1')
    run(ref, "-o", "shadow", "-static-pie", simple, shadow, failure="reserved static PIE section .hash")
    require(not list(named_sections(data, ".relr.dyn")) and
            struct.unpack_from("<Q", data, 24)[0] == syms["_start"][0], "unneeded bootstrap")
    at_bias(data, 0x2000000000)
    run(ref, "--audit", "simple", "-static-pie", simple)
    no_labels(ref, data, ["-static-pie", simple], [16, 24])
    link(ref, "simple-runtime", ["--runtime", "-static-pie", simple], 42)
    Path("script.ld").write_text("SECTIONS { .text 0x450000 : { *(.text) } }")
    _, labels = link(ref, "script-plain", ["-T", "script.ld", "-static-pie", simple], 42)
    require(labels["_start"][0] == 0x450000, "scripted PIE entry")
    Path("simple-pie.ld").write_text("""
      SECTIONS {
        .text 0x410000 : { *(.text) }
        .dynstr 0x420000 : { *(.dynstr) }
        .dynsym : { *(.dynsym) }
        .hash : { *(.hash) }
        .dynamic 0x430000 : { *(.dynamic) }
      }
    """)
    args = ["-T", "simple-pie.ld", "-static-pie", simple]
    plain, names = link(ref, "simple-script", args, 42)
    require(struct.unpack_from("<Q", plain, 24)[0] == names["_start"][0] == 0x410000 and
            not list(named_sections(plain, ".pic.start")), "unexpected scripted bootstrap")
    at_bias(plain, 0x40000000)
    run(ref, "--audit", "simple-script", *args)
    no_labels(ref, plain, args, [16, 24])
    for source, reason in [
        (".long value", "absolute 32-bit"),
        (".quad value", "writable pointer"),
        (".long fixed - .", "PC-relative use"),
    ]:
        bad = assemble("bad", ".globl _start; _start: nop; " + source)
        run(ref, "-o", "failed", "-static-pie", "--defsym=fixed=1", bad, value, failure=reason)
        require(not Path("failed").exists(), "rejected PIE left an image")


def compiler(ref, others, cc):
    # Use compiler-selected operands and let a later thin archive supply
    # the GOT-bearing function (including its own archive demand).
    start = assemble("c-start", """
        .globl _start
        _start: call calculate; mov %eax,%edi; mov $60,%eax; syscall
    """)
    run(cc, "-O2", "-c", "-fPIC", "-fno-plt", "-fcf-protection=none",
        "-fno-stack-protector", "-fasynchronous-unwind-tables", "-o", "calculate.o",
        "-x", "c", "-", source="""
        extern int value;
        extern int add(int);
        int calculate(void) { return add(value) + 1; }
    """)
    defs = assemble("defs", """
        .globl value,add
        .protected value
        add: lea 1(%rdi),%eax; ret
        .data
        value: .long 40
    """)
    archive = cc + "-thin.a"
    run("ar", "rcsT", archive, "calculate.o", defs)
    args = ["--gc-sections", start, archive]
    name = cc + "-static"
    link(ref, name, args, 42, others)
    require("PROTECTED" in run("readelf", "-sW", name), "lost visibility")
    data, syms = link(ref, cc + "-pie", ["-static-pie", "--no-relax", *args], 42)
    frames = run("readelf", "-wf", cc + "-pie")
    ranges = re.findall(r"FDE.*pc=([0-9a-f]+)\.\.([0-9a-f]+)", frames)
    require(any(int(lo, 16) == syms["calculate"][0] < int(hi, 16) for lo, hi in ranges),
            "relocated frame does not cover calculate")
    require(len(decode_relr(data)) == 2, "missing compiler pointer")
    indexed, _ = link(ref, cc + "-indexed", ["--eh-frame-hdr", "-static-pie", *args], 42)
    require(section(indexed, ".eh_frame_hdr")[2] == 20, "wrong number of live FDEs")
    at_bias(indexed, -0x200000)
    at_bias(data, 0x100000000)


def scripted(ref, others):
    start = assemble("scripted", """
        .section .startup,"ax"
        .globl _start
        _start: mov value@GOTPCREL(%rip),%rax
                mov (%rax),%edi
                mov $60,%eax
                syscall
        .section .counter,"aw"
        .globl value
        value: .long 42
    """)
    script = Path("got.ld")
    script.write_text("""PHDRS { code PT_LOAD FLAGS(5); ram PT_LOAD FLAGS(6); }
    SECTIONS {
        .text 0x440000 : { *(.startup) } :code
        .got 0x441000 : { *(.got) } :ram
        .data : { *(.counter) } :ram
    }""")
    run(ref, "-o", "declared", "--no-relax", "-T", script, start,
        failure="explicit PHDRS are unsupported for PIC links")
    require(not Path("declared").exists(), "unsupported PHDRS left an image")

    script.write_text("""SECTIONS {
        . = 0x440000;
        .text : { *(.startup) }
        . = ALIGN(4096);
        .got : { *(.got) }
        .data : { *(.counter) }
    }""")
    args = ["--no-relax", "-T", script, start]
    data, syms = link(ref, "scripted", args, 42, others)
    got, _, size = section(data, ".got")
    require((syms["_start"][0], got, size, syms["value"][0]) == (0x440000, 0x441000, 8, 0x441008),
            "script ignored the synthetic table")
    require(rip(data, syms["_start"][0], b"\x48\x8b\x05") == got, "scripted GOT reference")

    # The instruction and the slot use virtual addresses even when the
    # table is loaded from ROM. Only the header and LOADADDR use the LMA.
    script.write_text("""MEMORY {
        ROM (rx) : ORIGIN = 0x440000, LENGTH = 4096
        RAM (rw) : ORIGIN = 0x441000, LENGTH = 4096
    }
    SECTIONS {
        .text : { *(.startup) } >ROM
        .got : { *(.got) } >RAM AT>ROM
        .data : { *(.counter) LONG(LOADADDR(.got)) } >RAM AT>ROM
    }""")
    link(ref, "split", args, 42, others)
    for name in ["split", *("split-" + Path(tool).name for tool in others)]:
        data = Path(name).read_bytes()
        syms = symbols(name)
        got, pos, n = section(data, ".got")
        value = syms["value"][0]
        entry = syms["_start"][0]
        require((got, n) == (0x441000, 8) and rip(data, entry, b"\x48\x8b\x05") == got,
                (name, "GOT virtual address"))
        require(struct.unpack_from("<Q", data, pos)[0] == value, "GOT target VMA")
        [ph] = [p for flags, p, addr, _, _ in loads(data) if flags == 6 and addr == got]
        physical = struct.unpack_from("<Q", data, ph+24)[0]
        require(physical == 0x440010 and struct.unpack_from("<I", data, at(data, value+4))[0] == physical,
                (name, "GOT load address"))
        if name == "split":
            damage(ref, args, data, ph+24, at(data, entry)+3, pos, at(data, value+4))


def script_words(ref, others):
    # The retained slot for script_value points after the GOT.
    # Removing sentinel's slot shifts the data and the assignment.
    obj = assemble("assigned", """
        .globl _start
        _start:
            mov script_value@GOTPCREL(%rip),%rax
            mov sentinel@GOTPCREL(%rip),%rcx
            cmp %rax,4(%rax)
            jne .Lbad
            mov (%rax),%edi
            add (%rcx),%edi
            mov $60,%eax
            syscall
        .Lbad: ud2
        .section .data.keep,"aw",@progbits
        .globl sentinel
        sentinel: .long 21
    """)
    script = Path("words.ld")
    script.write_text("""SECTIONS {
        . = 0x440000;
        .text : { *(.text) }
        . = ALIGN(4096);
        .got : { *(.got) }
        .got.plt : { *(.got.plt) }
        .data : {
            *(.data.keep)
            script_value = .;
            LONG(21)
            QUAD(script_value)
        }
    }""")
    for flag, size in [("--no-relax", 16), ("--relax", 8)]:
        args = [flag, "-e", "_start", "--gc-sections", "-T", script, obj]
        data, syms = link(ref, "words" + flag, args, 42, others)
        got, pos, n = section(data, ".got")
        value = got + size + 4
        require(n == size and syms["script_value"][0] == value, "wrong scripted slot count or dot")
        require(struct.unpack_from("<Q", data, pos)[0] == value, "stale script assignment")
        site = at(data, value)
        require(struct.unpack_from("<IQ", data, site) == (21, value), "stale script words")
        damage(ref, args, data, pos, site, site+4)

    # Moving the ordinary definition out of reach forces the retry.
    # It adds a slot before the generated data, shifting dot again.
    script.write_text("""SECTIONS {
        .text 0x440000 : { *(.text) }
        .got 0x441000 : { *(.got) }
        .got.plt : { *(.got.plt) }
        .data : { script_value = .; LONG(21) QUAD(script_value) }
        .far 0x100000000 : { *(.data.keep) }
    }""")
    args = ["-e", "_start", "--gc-sections", "-T", script, obj]
    fixed, _ = link(ref, "far-fixed", ["--no-relax", *args], 42, others)
    retried, syms = link(ref, "far-retried", ["--relax", *args], 42)
    require(fixed == retried and syms["sentinel"][0] == 2**32, "inconsistent range retry")
    got, pos, n = section(retried, ".got")
    value = got + n
    require(n == 16 and struct.unpack_from("<QQ", retried, pos) == (value, 2**32),
            "stale GOT after range retry")
    require(struct.unpack_from("<IQ", retried, at(retried, value)) == (21, value),
            "stale data after range retry")


def prefixed(ref, others):
    # GNU as marks these FS-relative operations relaxable. Use a
    # nonzero FS base so dropping it changes the executed function.
    # The freestanding process exits without returning to a C runtime.
    obj = assemble("prefixed", """
        .globl _start,wrong,shadow,move,invoke,jump
        _start:
            lea shadow(%rip),%rsi
            lea wrong@GOTPCREL(%rip),%rcx
            sub %rcx,%rsi
            mov $0x1002,%edi
            mov $158,%eax
            syscall
            test %eax,%eax
            jne wrong
            xor %edi,%edi
        move:   mov %fs:wrong@GOTPCREL(%rip),%r8
            call *%r8
        invoke: call *%fs:wrong@GOTPCREL(%rip)
        jump:   jmp *%fs:wrong@GOTPCREL(%rip)
        right:
            add $14,%edi
            cmp $42,%edi
            je stop
            ret
        wrong:
            mov $7,%edi
        stop:
            mov $60,%eax
            syscall
        .data
        .balign 8
        shadow: .quad right
    """)
    link(ref, "segmented-control", ["--no-relax", obj], 42, others)
    data, syms = link(ref, "segmented", ["--relax", obj], 42)
    pie, _ = link(ref, "segmented-pie", ["-static-pie", "--relax", obj], 42)
    at_bias(pie, 0x2000000000)
    va, _, size = section(data, ".got")
    require(size == 8, "prefixed instructions should keep one shared slot")
    for label, op in [("move", b"\x64\x4c\x8b\x05"), ("invoke", b"\x64\xff\x15"),
                      ("jump", b"\x64\xff\x25")]:
        require(rip(data, syms[label][0], op) == va, "lost segment-relative addressing")


def provided(ref, others):
    # Only the selected member requests the default. The conditional
    # pass must read its GOT relocation before the assignment exists.
    entry = assemble("request", """
        .globl _start
        _start: call fetch
                mov %eax,%edi
                mov $60,%eax
                syscall
    """)
    fetch = assemble("provide", """
        .globl fetch
        fetch: mov fallback@GOTPCREL(%rip),%rax
               ret
    """)
    script = Path("provide.ld")
    script.write_text("""SECTIONS {
        .text 0x440000 : { *(.text) }
        .got 0x441000 : { *(.got) }
        .got.plt : { *(.got.plt) }
        PROVIDE_HIDDEN(fallback = 42);
        PROVIDE(unused = 99);
    }""")
    for flags in ("rcs", "rcsT"):
        archive = "provide-" + flags + ".a"
        run("ar", flags, archive, fetch)
        args = ["--no-relax", "-e", "_start", "-T", script, entry, archive]
        data, syms = link(ref, "provided-" + flags, args, 42, others)
        _, pos, size = section(data, ".got")
        require(size == 8 and struct.unpack_from("<Q", data, pos)[0] == 42, "wrong fallback slot")
        require("unused" not in syms and data[symbol_offset(data, "fallback")+5] == 2,
                "wrong conditional visibility")

    # The generated QUAD goes before the lazy archive in the input
    # list. Its insertion must not change which file owns fetch.
    script.write_text("""SECTIONS {
        .text 0x440000 : { request.o(.text) }
        .service 0x440100 : { *.a:provide.o(.text) }
        .got 0x441000 : { *(.got) }
        .got.plt : { *(.got.plt) }
        .data : { QUAD(fetch) }
        PROVIDE_HIDDEN(fallback = 42);
    }""")
    for flags in ("rcs", "rcsT"):
        name = "placed-" + flags
        args = ["--no-relax", "-e", "_start", "-T", script, entry, "provide-" + flags + ".a"]
        link(ref, name, args, 42, others)
        for out in [name, *(name + "-" + Path(tool).name for tool in others)]:
            data = Path(out).read_bytes()
            _, pos, _ = section(data, ".data")
            require(symbols(out)["fetch"][0] == struct.unpack_from("<Q", data, pos)[0] == 0x440100,
                    (out, "archive selector lost after inserting script data"))


def boundaries(ref):
    # A remote BSS symbol is addressable through a nearby GOT entry
    # even though a direct LEA could not reach it.
    start = assemble("far-start", """
        .globl _start
        _start: mov far@GOTPCREL(%rip),%rdi; mov $60,%eax; syscall
    """)
    far = assemble("far", """
        .bss
        .skip 0x80000000
        .skip 0x80000000
        .globl far
        far: .zero 8
    """)
    run(ref, "-o", "far", start, far)
    run(ref, "--check", "far", start, far)
    data = Path("far").read_bytes()
    va, pos, size = section(data, ".got")
    syms = symbols("far")
    require(size == 8 and rip(data, syms["_start"][0], b"\x48\x8b\x3d") == va,
            "out-of-reach relaxation")
    require(struct.unpack_from("<Q", data, pos)[0] == syms["far"][0] >= 2**32, "truncated address")

    # Noncanonical addends and non-load instructions keep their indirection.
    obj = assemble("other-use", """
        .globl _start,read_high
        _start: mov $42,%edi; mov $60,%eax; syscall
        read_high: mov value@GOTPCREL+4(%rip),%eax
        .data
        .globl value
        value: .quad 42
    """)
    data, syms = link(ref, "offset", [obj], 42)
    va, _, size = section(data, ".got")
    require(size == 8 and rip(data, syms["read_high"][0], b"\x8b\x05") == va+4,
            "lost GOT addend")
    for idx, row in enumerate([
        ".reloc _start+3,R_X86_64_GOTPCREL,value-4",
        ".reloc _start,R_X86_64_GOTPCREL,value-4; .reloc _start+1,R_X86_64_PC32,value-4",
        ".reloc _start,R_X86_64_GOTPCREL,value+0x100000000",
    ]):
        obj = assemble("bad-got", f"""
            .globl _start,value
            _start: .byte 0,0,0,0,0
            {row}
            .data
            value: .long 42
        """)
        reason = "out-of-section" if idx == 0 else "unrepresentable"
        run(ref, "-o", "failed", obj, failure=reason)
        require(not Path("failed").exists(), "rejected GOT use left an image")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    others = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        shared(ref, others)
        storage(ref, others)
        lazy_members(ref, others)
        bindings(ref, others)
        static_pie(ref, others)
        links, edits = check_script_pie(ref, others, at_bias, section, without_tables)
        print(f"Scripted PIE passed {links} external audits and {edits} damage repairs")
        compiler(ref, others, "gcc")
        if shutil.which("clang"):
            compiler(ref, others, "clang")
        scripted(ref, others)
        script_words(ref, others)
        prefixed(ref, others)
        provided(ref, others)
        boundaries(ref)
    print("x86-64 PIC links, GOT readback, relaxation, static PIE and damage checks passed")


if __name__ == "__main__":
    main()
