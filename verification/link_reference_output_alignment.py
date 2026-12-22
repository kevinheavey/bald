"""Output alignment, inherited input alignment, ELF rows and binary replay."""

from pathlib import Path
import shutil
import struct

from link_reference_phdr import without_sections
from link_reference_tools import assemble, at, execute, named_sections, require, run, symbols


SOURCE = """
SECTIONS {
  .text 0x410000 : { *(.text*) }
  . = 0x420010;
  .data : ALIGN(1 << 8) {
    *(.data .data.a) *(.data.b)
    LONG(ALIGNOF(.data))
    LONG(LOADADDR(.data))
  }
  .bss (NOLOAD) : ALIGN(128) { *(.bss*) }
  width = ALIGNOF(.data);
  zero_width = ALIGNOF(.bss);
}
"""


def check_output_alignment(ref, linkers, gnu):
    obj = assemble("forced", """
        .globl _start
        _start:
            mov first(%rip),%edi
            add second(%rip),%edi
            add scratch(%rip),%edi
            mov $60,%eax
            syscall
        .section .data.a,"aw"
        .balign 16
        .globl first
        first: .long 17
        .section .data.b,"aw"
        .balign 8
        .globl second
        second: .quad 25
        .bss
        .globl scratch
        scratch: .zero 19
    """)
    script = Path("forced.ld")
    tools = [*linkers]
    if lld := shutil.which("ld.lld"):
        tools.append([lld, "--build-id=none", "-static", "-e", "_start"])
    args = ["-T", script, obj]
    count = 0

    def compare(src, group, size, base, load=None, start=None):
        nonlocal count
        script.write_text(src)
        for i, tool in enumerate([[ref], *group]):
            out = Path(f"align-{count}-{i}")
            run(*tool, "-o", out, *args)
            execute(out, 42)
            data = out.read_bytes()
            if start is not None:
                kind, flags, off, v, _, _, _, align = struct.unpack_from("<II6Q", data, 64+56)
                require((kind, flags, v, align) == (1, 6, start, size) and off % size == v % size,
                        (src, tool, hex(v), hex(off), align))
                if not i:
                    corrupt = bytearray(data)
                    struct.pack_into("<Q", corrupt, 64+56+48, 4096)
                    Path("bad-load-align").write_bytes(corrupt)
                    run(ref, "--audit", "bad-load-align", *args, failure="uncaught exception")
            table = symbols(out)
            want = {"first": base, "second": base+8, "scratch": (base+24+127) & -128,
                    "width": size, "zero_width": 128}
            require({k: table[k][0] for k in want} == want, (src, tool, table))
            require(struct.unpack_from("<II", data, at(data, base+16)) == (size, load or base),
                    (src, tool, "in-body alignment"))
            for name, alignment in [(".data", size), (".bss", 128)]:
                [row] = named_sections(data, name)
                require(struct.unpack_from("<Q", data, row+48)[0] == alignment, (tool, name))
                if not i:
                    corrupt = bytearray(data)
                    struct.pack_into("<Q", corrupt, row+48, alignment//2)
                    Path("bad-align").write_bytes(corrupt)
                    run(ref, "--check", "bad-align", *args, failure="uncaught exception")
            if not i:
                run(ref, "--check", out, *args)
            run(ref, "--audit", out, *args)
            raw = bytearray(data)
            raw[40:48], raw[58:64] = bytes(8), bytes(6)
            Path("align-bare").write_bytes(raw)
            run(ref, "--audit-stripped", "align-bare", *args)
        count += len(group)

    compare(SOURCE, tools, 256, 0x420100)
    for n in [0, 4, 16, 8192]:
        size = max(n, 16)
        compare(SOURCE.replace("1 << 8", str(n)), tools, size, (0x420010+size-1) & -size)
    compare(SOURCE.replace(".data :", ".data : AT(0x510000)"), tools, 256, 0x420100, 0x510000)
    declared = "PHDRS { code PT_LOAD FLAGS(5); ram PT_LOAD FLAGS(6); }" + SOURCE
    declared = declared.replace("1 << 8", "16384").replace("*(.text*) }", "*(.text*) } :code")
    declared = declared.replace("}\n  .bss", "} :ram\n  .bss")
    declared = declared.replace("*(.bss*) }", "*(.bss*) } :ram")
    compare(declared, tools, 16384, 0x424000, start=0x424000)
    script.write_text(declared.replace("16384", "1 << 22"))
    run(ref, "-o", "excessive-gap", *args, failure="invalid declared load map")
    require(not Path("excessive-gap").exists(), "unbounded declared load padding")
    lead = assemble("before", '.section .lead,"aw"\n.long 9\n')
    args.append(lead)
    compare(declared.replace(".data :", ".lead : { *(.lead) } :ram .data :"),
            tools, 16384, 0x424000, start=0x420010)
    args.pop()
    compare(SOURCE.replace("1 << 8", "36"), gnu, 64, 0x420040)
    compare(SOURCE.replace(".data :", ".data 0x420011 :"), gnu, 256, 0x420100)
    compare(SOURCE.replace(".data :", ".data BLOCK(256) :"), gnu, 256, 0x420100)
    script.write_text(SOURCE.replace("1 << 8", "32"))
    run(ref, "--audit-stripped", "align-bare", *args, failure="uncaught exception")
    for attr in ["ALIGN()", "ALIGN(missing)", "ALIGN(-1)", "ALIGN(8) ALIGN(16)",
                 "ALIGN(16) AT(0x510000)", "ALIGN(1 << 48)"]:
        script.write_text(SOURCE.replace("ALIGN(1 << 8)", attr))
        run(ref, "-o", "reject-align", *args, failure="uncaught exception")
        require(not Path("reject-align").exists(), attr)
    # An all-NOBITS LOAD has no file-backed member to supply its
    # offset. The initial residue can still be larger than a page.
    sparse = assemble("sparse-lead", '.section .lead,"aw",@nobits\n.zero 5')
    # GNU ld can use only the page residue for this empty file range.
    producers = [t for t in tools if t[0] != "ld.bfd"]
    for alignment, start in [(16384, 0x432010), (32768, 0x436010)]:
        check_sparse(ref, producers, script, [*args, sparse], alignment, start)
        count += len(producers)
    return count


def check_sparse(ref, producers, script, args, alignment, start):
    # In the second case the least congruent offset exceeds the entire
    # stripped file. Only the output rule requests this alignment.
    source = f"""
PHDRS {{ code PT_LOAD FLAGS(5); data PT_LOAD FLAGS(6); heap PT_LOAD FLAGS(6); }}
SECTIONS {{
  .text 0x410000 : {{ *(.text*) }} :code
  .data 0x420000 : {{ *(.data*) }} :data
  .lead {start:#x} (NOLOAD) : {{ *(.lead) }} :heap
  .bss (NOLOAD) : ALIGN({alignment}) {{ *(.bss*) }} :heap
}}
"""
    script.write_text(source)
    strip_headers = "--strip-section-headers" in run("strip", "--help")
    pos = 64+112
    for i, tool in enumerate([[ref], *producers]):
        out = Path(f"sparse-aligned-{alignment}-{i}")
        run(*tool, "-o", out, *args)
        execute(out, 42)
        data = out.read_bytes()
        kind, flags, off, addr, _, n, mem, align = struct.unpack_from("<II6Q", data, pos)
        require((kind, flags, addr, n, mem, align) == (1, 6, start, 0, 0x2003, alignment)
                and off % align == addr % align, (tool, addr, n, mem, off, align))
        run(ref, "--audit", out, *args)
        if strip_headers:
            stripped = out.with_suffix(".stripped")
            run("strip", "--strip-section-headers", "-o", stripped, out)
            execute(stripped, 42)
            run(ref, "--audit-stripped", stripped, *args)
        if i:
            continue
        run(ref, "--check", out, *args)
        broken = bytearray(data)
        struct.pack_into("<Q", broken, pos+8, 16)
        Path("bad-residue").write_bytes(broken)
        run(ref, "--audit", "bad-residue", *args, failure="uncaught exception")
        if alignment == 32768:
            check_sparse_tail(ref, script, source, args, data, pos, off, align)


def check_sparse_tail(ref, script, source, args, data, pos, off, align):
    require(len(data) < off == 0x6010, (len(data), off))
    bare = without_sections(data)
    run(ref, "--audit-stripped", bare, *args)
    # A weaker rule preserves the address of scratch. A larger
    # p_align preserves the residue. Neither explains this LOAD.
    script.write_text(source.replace("32768", "16384"))
    run(ref, "--audit-stripped", bare, *args, failure="load map")
    # The inputs still fit if only the requested tail is missing.
    script.write_text(source.replace("*(.bss*)", "*(.bss*) . += 64;"))
    run(ref, "--audit-stripped", bare, *args, failure="load map")
    padded = Path("padded-heap")
    run(ref, "-o", padded, *args)
    run(ref, "--audit-stripped", without_sections(padded.read_bytes()), *args)
    execute(padded, 42)
    script.write_text(source)
    for field, value in [(8, off+align), (32, 1), (48, 65536)]:
        corrupt = bytearray(data)
        struct.pack_into("<Q", corrupt, pos+field, value)
        run(ref, "--audit-stripped", without_sections(corrupt), *args, failure="load map")
