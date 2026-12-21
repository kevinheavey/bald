"""Place executable and writable sections in declared MEMORY regions."""

from pathlib import Path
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
    return 2 * len(linkers)
