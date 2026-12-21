"""Pack two C archive members into script-selected ROM and RAM loads."""

from pathlib import Path
import platform
import shutil
import struct

from link_arch_audit import stripped
from link_arch_tools import assemble, execute as emulate
from link_reference_tools import execute, require, run, symbols


ROM_RAM = """
MEMORY {
  ROM (rx) : ORIGIN = 0x401000, LENGTH = 48K
  RAM (rw) : ORIGIN = 0x420000, LENGTH = 64K
}
REGION_ALIAS("FLASH", ROM);
PHDRS {
  table PT_PHDR PHDRS FLAGS(4);
  headers PT_LOAD FILEHDR PHDRS FLAGS(4);
  code PT_LOAD FLAGS(5);
  data PT_LOAD FLAGS(6);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  .entry : { *(.text) *(.text.invoke) } >FLASH :code
  .functions : ALIGN(128) { *(.text.*) } >ROM :code
  .state : { *(.data .data.* .sdata .sdata.*) } >RAM :data
  .arena (NOLOAD) : { *(.bss .bss.* .sbss .sbss.*) } >RAM :data
  ASSERT(ADDR(.arena) + SIZEOF(.arena) <= ORIGIN(RAM) + LENGTH(RAM), "overflow")
}
"""


def packed_archives(args):
    for target, flags, body in [
        ("x86_64", [], "call invoke\nmov %eax,%edi\nmov $60,%eax\nsyscall"),
        ("aarch64", [], "bl invoke\nmov x8,#93\nsvc #0"),
        ("riscv64", ["-march=rv64i", "-mabi=lp64", "-mno-relax"], "call invoke\nli a7,93\necall"),
    ]:
        name = "packed-c-" + target
        entry = assemble(args.clang, target, name, ".globl _start\n_start: " + body, *flags)
        for unit, source in [
            ("invoke", """
                extern int left(void), right(void);
                int invoke(void) { return left() + right(); }
            """),
            ("left", """
                volatile int initial __attribute__((aligned(64))) = 18;
                volatile int scratch[1024] __attribute__((aligned(256)));
                int left(void) { return initial + scratch[1023]; }
                int unused(void) { return 1; }
            """),
            ("right", """
                volatile int rest __attribute__((aligned(128))) = 24;
                volatile int high[1536] __attribute__((aligned(8192)));
                int right(void) { return rest + high[1535]; }
            """),
        ]:
            run(args.clang, "--target=" + target + "-linux-gnu", *flags, "-O2", "-ffreestanding",
                "-fno-pic", "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-fno-unwind-tables",
                "-ffunction-sections", "-fdata-sections", "-c", "-x", "c", "-o", name+unit+".o", "-", source=source)
        lib = name + ".a"
        run("ar", "rcs", lib, name+"left.o", name+"right.o")
        script = Path(name + ".ld")
        script.write_text(ROM_RAM)
        options = [] if target == "x86_64" else ["--no-relax"]
        inputs = [*options, "--gc-sections", "-e", "_start", "-T", script, entry, name+"invoke.o", lib]
        qemu = shutil.which("qemu-" + target)
        for i, tool in enumerate([args.ref, args.bald, args.lld]):
            if not tool:
                continue
            path = Path(f"{name}-{i}")
            run(tool, "-o", path, *inputs)
            if target == "x86_64" and platform.machine() == "x86_64":
                execute(path, 42)
            elif qemu:
                emulate(qemu, str(path), 42)
            table = symbols(path)
            keys = ("invoke", "left", "right", "initial", "rest", "scratch", "high")
            actual = [table[k][0] for k in keys]
            require("unused" not in table and actual[-1] % 8192 == 0, (path, actual))
            if i == 0:
                run(args.ref, "--check", path, *inputs)
                expected = actual
            else:
                require(expected == actual, (path, expected, actual))
            audit_headers(args.ref, path, inputs)
    print("C archive packing, header-only LOADs, GC and aligned BSS passed on x86-64, AArch64 and RV64")


def audit_headers(ref, path, inputs):
    image = path.read_bytes()
    run(ref, "--audit", path, *inputs)
    Path("packed-bare").write_bytes(stripped(image))
    run(ref, "--audit-stripped", "packed-bare", *inputs)
    # RV64 linkers may add the attributes row. The header-only LOAD
    # must cover that row too, even after the section directory is gone.
    count, = struct.unpack_from("<H", image, 56)
    extent = 64 + 56*count
    pos = 64 + 56 + 32
    require(struct.unpack_from("<QQ", image, pos) == (extent, extent), (path, extent))
    for flag, raw in [("--audit", bytearray(image)), ("--audit-stripped", stripped(image))]:
        struct.pack_into("<QQ", raw, pos, extent-56, extent-56)
        Path("packed-short").write_bytes(raw)
        run(ref, flag, "packed-short", *inputs, failure="declared program header mismatch")
