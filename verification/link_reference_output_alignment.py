"""Output alignment, inherited input alignment, ELF rows and binary replay."""

from pathlib import Path
import shutil
import struct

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

    def compare(src, group, size, base, load=None):
        nonlocal count
        script.write_text(src)
        for i, tool in enumerate([[ref], *group]):
            out = Path(f"align-{count}-{i}")
            run(*tool, "-o", out, *args)
            execute(out, 42)
            data = out.read_bytes()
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
    return count
