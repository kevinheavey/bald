"""Script entry selection and strong archive roots, including a freestanding C image."""

import os
from pathlib import Path
import shutil
import struct

from link_reference_tools import assemble, execute, require, run, symbols


def without_entry(linker):
    i = linker.index("-e")
    return linker[:i] + linker[i+2:]


def check_roots(ref, linkers, gnu):
    choices = assemble("entry-choices", "\n".join(f"""
        .section .text.{name},"ax"
        .globl {name}
        {name}: mov ${n},%edi
        mov $60,%eax
        syscall
    """ for name, n in [("_start", 13), ("boot", 42), ("other", 27)]))
    table = assemble("entry-records", """
        .globl handler, extra, discarded
        .data
        handler: .long 1
        .section .data.more,"aw"
        extra: .long 2
        .section .data.unused,"aw"
        discarded: .long 3
    """)
    run("ar", "rcs", "entry-records.a", table)
    script = Path("entry.ld")
    base = "SECTIONS { .text 0x410000 : { *(.text*) } .data 0x412000 : { *(.data*) } }"
    direct = [without_entry(linker) for linker in linkers]
    lazy = direct[len(gnu):]
    if lld := shutil.which("ld.lld"):
        lazy.append([lld, "-static", "--build-id=none"])
        direct.append(lazy[-1])
    external = 0

    def compare(source, entry, status, *, family=direct, mode=(), names=()):
        nonlocal external
        script.write_text(source)
        inputs = ["--gc-sections", "-T", script, choices, "entry-records.a"]
        for linker in [[ref], *family]:
            path = Path("chosen-entry")
            path.unlink(missing_ok=True)
            run(*linker, "-o", path, *(mode if linker == [ref] else []), *inputs)
            execute(path, status)
            rows = symbols(path)
            actual = struct.unpack_from("<Q", path.read_bytes(), 24)[0]
            require(rows[entry][0] == actual, (linker, rows, entry))
            require(set(rows).intersection({"handler", "extra", "discarded"}) == set(names),
                    (linker, source, rows))
            if linker == [ref]:
                run(ref, "--check", path, *mode, *inputs)
            else:
                external += 1
            run(ref, "--audit", path, *mode, *inputs)
            run("strip", "-o", "entry.stripped", path)
            run(ref, "--audit-stripped", "entry.stripped", *mode, *inputs)

    compare("ENTRY(boot); EXTERN(handler, extra); " + base, "boot", 42, names=("handler", "extra"))
    compare(base + " ENTRY(boot) EXTERN(extra)", "boot", 42, names=("extra",))
    compare("ENTRY(boot) " + base, "_start", 13, family=linkers, mode=["-e", "_start"])
    repeated = "ENTRY(boot) ENTRY(other) " + base
    compare(repeated, "boot", 42, family=lazy)
    compare(repeated, "other", 27, family=direct[:len(gnu)], mode=["--archive-mode=gnu"])
    compare("EXTERN(handler extra) ENTRY(_start) " + base, "_start", 13, names=("handler", "extra"))
    compare(base.replace("SECTIONS {", "SECTIONS { ENTRY(boot)"), "boot", 42,
            family=direct[:len(gnu)])
    for bad, reason in [
        ("ENTRY()", "one ENTRY"),
        ("ENTRY(boot other)", "one ENTRY"),
        ("ENTRY(.)", "invalid script root"),
        ("EXTERN(extra,,handler)", "invalid EXTERN"),
        ("EXTERN(ghost)", "unresolved symbol"),
    ]:
        script.write_text(bad + " " + base)
        run(ref, "-o", "invalid-entry", "-T", script, choices, failure=reason)
        require(not Path("invalid-entry").exists(), bad)
    return external + compiled(ref, direct)


PROGRAM = """
extern unsigned compute(unsigned);
extern const unsigned char start_of_table[], end_of_table[];
extern const unsigned long config[];
volatile unsigned lives = 7;
volatile unsigned event[128] __attribute__((aligned(128)));
__attribute__((used,section(".hooks.boot")))
static const unsigned char mode[4] = {3, 9, 11, 21};

__attribute__((noreturn,section(".boot"))) void firmware(void) {
    unsigned v = event[127] + compute(lives) + start_of_table[0];
    if (config[0] != (unsigned long)start_of_table || config[1] != 4 ||
        (unsigned long)end_of_table - (unsigned long)start_of_table != 4 ||
        config[2] != 64 + 56 * 6)
        v = 1;
    event[0] = v;
    __asm__ volatile("syscall" : : "a"(60L), "D"((long)event[0]) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
"""

SCRIPT = """
ENTRY(firmware)
EXTERN(registry)
MEMORY {
  FLASH (rx) : ORIGIN = 0x401000, LENGTH = 8K
  TABLES (r) : ORIGIN = 0x403000, LENGTH = 4K
  RAM (rw) : ORIGIN = 0x404000, LENGTH = 8K
}
PHDRS {
  phdr PT_PHDR PHDRS FLAGS(4);
  boot PT_LOAD FILEHDR PHDRS FLAGS(5);
  code PT_LOAD FLAGS(5);
  ro PT_LOAD FLAGS(4);
  ram PT_LOAD FLAGS(6);
  stack PT_GNU_STACK FLAGS(6);
}
SECTIONS {
  .boot : { *(.boot) } >FLASH :boot
  .text 0x402000 : { *(.text*) } >FLASH :code
  .rodata : {
    PROVIDE(start_of_table = .);
    KEEP(*(SORT_BY_NAME(.hooks.*)))
    HIDDEN(end_of_table = .);
    . = ALIGN(8);
    config = .;
    QUAD(start_of_table)
    QUAD(end_of_table - start_of_table)
    QUAD(SIZEOF_HEADERS)
  } >TABLES :ro
  .data : { *(.data*) } >RAM :ram
  .bss : { *(.bss*) } >RAM
  ASSERT(SIZEOF(.bss) == 512, "BSS")
  ASSERT(ADDR(.rodata) == ORIGIN(TABLES), "table")
}
"""


def compiled(ref, linkers):
    script = Path("firmware.ld")
    script.write_text(SCRIPT)
    external = 0
    for index, cc in enumerate(["gcc", os.environ.get("CLANG", "clang")]):
        if not shutil.which(cc):
            continue

        def compile_source(name, text):
            obj = f"firmware-{index}-{name}.o"
            run(cc, "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pie", "-fno-pic",
                "-ffunction-sections", "-fdata-sections", "-fno-asynchronous-unwind-tables",
                "-c", "-x", "c", "-o", obj, "-", source=text)
            return obj

        start = compile_source("start", PROGRAM)
        helpers = compile_source("helper", "unsigned compute(unsigned x) { return x * 5 + 4; }")
        records = compile_source("records", "unsigned registry = 8, dropped = 9;")
        lib = f"firmware-{index}.a"
        run("ar", "rcs", lib, helpers, records)
        inputs = ["--gc-sections", "-T", script, start, lib]
        for i, linker in enumerate([[ref], *linkers]):
            path = Path(f"firmware-{index}-{i}")
            run(*linker, "-o", path, *inputs)
            execute(path, 42)
            rows = symbols(path)
            require("registry" in rows and "dropped" not in rows, (cc, linker, rows))
            require(rows["event"][0] == 0x404080, (cc, linker, "aligned BSS"))
            if i == 0:
                run(ref, "--check", path, *inputs)
            else:
                external += 1
            run(ref, "--audit", path, *inputs)
            run("strip", "-o", "firmware.stripped", path)
            run(ref, "--audit-stripped", "firmware.stripped", *inputs)
    return external
