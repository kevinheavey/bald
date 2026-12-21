"""Place executable and writable sections in declared MEMORY regions."""

from pathlib import Path
import shutil
import struct

from link_reference import named_sections
from link_reference_script_symbols import symbol_offset
from link_reference_tools import assemble, at, execute, require, run, symbols


SOURCE = """
MEMORY {
  ROM (rx) : ORIGIN = 0x410000, LENGTH = 32K
  RAM (rw) : ORIGIN = 0x430000, LENGTH = 0x2040
}
SECTIONS {
  rom_start = ORIGIN(ROM);
  .boot : { *(.text) } >ROM
  .helper : { *(.text.*) } >ROM
  ram_start = ORIGIN(RAM);
  .payload : {
    *(.data*)
    LONG(ORIGIN(ROM))
    LONG(LENGTH(RAM))
    QUAD(ADDR(.helper))
  } >RAM
  .arena (NOLOAD) : {
    . = ALIGN(64);
    lo = .;
    . = . + 8K;
    hi = .;
  } >RAM
  capacity = LENGTH(RAM);
  origin_abs = ABSOLUTE(ORIGIN(RAM));
  ram_end = ORIGIN(RAM) + LENGTH(RAM);
  ASSERT(ADDR(.boot) == ORIGIN(ROM), "bad entry placement")
}
"""


def check_memory(ref, linkers, gnu, loads):
    obj = assemble("banks", """
        .global _start
        _start:
          call helper
          movzbl hi-1(%rip),%edi
          add %eax,%edi
          movb $2,lo(%rip)
          movzbl lo(%rip),%eax
          add %eax,%edi
          mov $60,%eax
          syscall
        .section .text.helper,"ax"
        .balign 64
        .global helper
        helper:
          mov item(%rip),%eax
          ret
        .data
        .global item
        item: .long 40
    """)
    script = Path("memory.ld")
    args = ["--gc-sections", "-T", script, obj]
    implicit = SOURCE.replace(" >RAM", "").replace(" >ROM", "")
    for j, source in enumerate([SOURCE, implicit.replace("(rx)", "(rx!w)").replace("(rw)", "(w!x)")]):
        script.write_text(source)
        for i, linker in enumerate([[ref], *linkers]):
            image = Path(f"banks-{j}-{i}")
            run(*linker, "-o", image, *args)
            execute(image, 42)
            run(ref, "--audit", image, *args)
            run("strip", "-s", "-o", "memory-stripped", image)
            run(ref, "--audit-stripped", "memory-stripped", *args)
            data = image.read_bytes()
            sym = symbols(image)
            for name, value in [("rom_start", 0x410000), ("helper", 0x410040),
                                ("item", 0x430000), ("ram_start", 0x430000),
                                ("lo", 0x430040), ("hi", 0x432040), ("ram_end", 0x432040),
                                ("capacity", 0x2040), ("origin_abs", 0x430000)]:
                require(sym[name][0] == value, (image, name, sym[name]))
            require(sym["origin_abs"][1] == "A", (image, "absolute origin"))
            require(sym["ram_end"][1] == ("B" if i == 0 or linker in gnu else "A"),
                    (image, "origin section"))
            require(struct.unpack_from("<IIQ", data, at(data, 0x430004)) ==
                    (0x410000, 0x2040, 0x410040), (image, "generated descriptors"))
            [rw] = [s for s in loads(data) if s[2] == 0x430000]
            require(rw[0] == 6 and rw[3:] == (20, 0x2040), (image, rw))
            if i == 0:
                run(ref, "--check", image, *args)
                [row] = named_sections(data, ".arena")
                addr, _, size = struct.unpack_from("<QQQ", data, row+16)
                require(addr == 0x430014 and addr+size == sym["ram_end"][0],
                        "NOLOAD did not spend the remaining bank")
            # The site-appropriate row and the LLD absolute symbol are
            # valid alternatives. An unrelated allocated row is not.
            bad = bytearray(data)
            other = symbol_offset(data, "item")
            struct.pack_into("<H", bad, symbol_offset(data, "ram_end")+6,
                             struct.unpack_from("<H", data, other+6)[0])
            Path("bad-bank-label").write_bytes(bad)
            run(ref, "--audit", "bad-bank-label", *args, failure="wrong script symbol section")

    for bad in [
        SOURCE.replace("0x2040", "0x203f"),
        SOURCE.replace("32K", "64"),
        SOURCE.replace(".payload :", ".payload 0x42fff0 :"),
        SOURCE.replace(" >RAM", " >MISSING"),
        SOURCE.replace("RAM (rw)", "ROM (rw)"),
        SOURCE.replace("ORIGIN(RAM)", "ORIGIN(UNKNOWN)"),
        SOURCE.replace("8K;", "8K; . = . + 1;"),
        implicit.replace("(rx)", "(w)").replace("(rw)", "(w)"),
        SOURCE.replace("(rx)", "(z)"),
        SOURCE[SOURCE.index("SECTIONS"):],
    ]:
        script.write_text(bad)
        run(ref, "-o", "bank-overflow", *args, failure="unsupported script")
        require(not Path("bank-overflow").exists(), "invalid bank layout produced an image")
    script.write_text(SOURCE.replace("0x2040", "0x203f"))
    for mode in ("--audit", "--audit-stripped"):
        run(ref, mode, "banks-0-0", *args, failure="unsupported script")
    return 2 * len(linkers) + check_expressions(ref, linkers, script, args)


EXPRESSIONS = """
MEMORY {
  ROM (rx) : ORIGIN = MIN(5M, (4M + 64K)), LENGTH = 1 << (1 ? 15 : 20)
  RAM (rw) : ORIGIN = ORIGIN(ROM) + 4 * LENGTH(ROM), LENGTH = MAX(4K, 8K) + 64
}
""" + SOURCE[SOURCE.index("SECTIONS"):]


def check_expressions(ref, linkers, script, args):
    family = list(linkers)
    if lld := shutil.which("ld.lld"):
        family.append([lld, "-static", "--build-id=none", "-e", "_start"])
    expected = Path("banks-0-0").read_bytes()
    short = EXPRESSIONS.replace("ORIGIN =", "org =").replace("LENGTH =", "len =")
    aliases = EXPRESSIONS.replace("SECTIONS", """
        REGION_ALIAS("FLASH", ROM);
        REGION_ALIAS("CODE", FLASH);
        REGION_ALIAS("WORK", RAM);
        SECTIONS""").replace(">ROM", ">CODE", 1).replace(">RAM", ">WORK", 1)
    aliases = aliases.replace("rom_start = ORIGIN(ROM)", "rom_start = ORIGIN(CODE)")
    aliases = aliases.replace("LONG(ORIGIN(ROM))", "LONG(ORIGIN(FLASH))")
    aliases = aliases.replace("LENGTH(RAM)", "LENGTH(WORK)").replace("ORIGIN(RAM)", "ORIGIN(WORK)")
    cases = [EXPRESSIONS, short, aliases]
    for n, source in enumerate(cases):
        script.write_text(source)
        for i, linker in enumerate([[ref], *family]):
            image = Path(f"computed-{n}-{i}")
            run(*linker, "-o", image, *args)
            execute(image, 42)
            run(ref, "--audit", image, *args)
            run(ref, "--audit-stripped", image, *args)
            if i == 0:
                run(ref, "--check", image, *args)
                require(image.read_bytes() == expected, "computed bank differs from literal layout")
            sym = symbols(image)
            require((sym["helper"][0], sym["item"][0], sym["hi"][0]) ==
                    (0x410040, 0x430000, 0x432040), (image, "computed memory bounds"))
    for before, after in [
        ("8K) + 64", "8K) + 63"), ("MAX(4K, 8K)", "MAX(4K, 8K, 16K)"), ("1 <<", "symbol <<"),
        ("1 <<", ". <<"), ("4M", "ORIGIN(RAM)"), ("4M", "LENGTH(ROM)"),
        ("4M", "SIZEOF(.boot)"), ("8K) + 64", "8K) + 64 junk"), ("1 ? 15", "1 ? 15 / 0"),
    ]:
        script.write_text(EXPRESSIONS.replace(before, after))
        run(ref, "-o", "bad-expression", *args, failure="unsupported script")
        require(not Path("bad-expression").exists(), (before, after))
    for before, after in [
        ('"CODE", FLASH', '"FLASH", ROM'), ('"CODE", FLASH', '"CODE", UNKNOWN'),
        ('"FLASH", ROM', '"FLASH", CODE'), ('"FLASH", ROM', '"FLASH", FLASH'),
        ('"FLASH", ROM', '"ROM", RAM'), ('"WORK", RAM', '"WORK", ROM'),
        ("8K) + 64", "8K) + 63"),
    ]:
        script.write_text(aliases.replace(before, after))
        run(ref, "--repair", "banks-0-0", "-o", "bad-alias", *args, failure="unsupported script")
        require(not Path("bad-alias").exists(), (before, after))
        run(ref, "--audit-stripped", "banks-0-0", *args, failure="unsupported script")
    return len(cases) * len(family)
