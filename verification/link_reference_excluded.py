"""Static SHF_EXCLUDE sections never contribute output bytes or GC roots."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_positions
from link_reference_tools import assemble, named_sections, require, run


def check_excluded(ref, producers):
    entry = assemble("exclude-entry", """
        .global _start
        _start: call answer; mov %eax,%edi; mov $60,%eax; syscall
    """)
    obj = assemble("exclude-provider", """
        .global answer
        answer: mov $42,%eax; ret
        .section .data.ignored,"awe",@progbits
        .global gone
        gone: .ascii "EXCLUDED_SECTION_SENTINEL"
              .quad answer
        .section .bss.ignored,"aweR",@nobits
        .global dropped_bss
        dropped_bss: .skip 8
        .section .text.ignored,"axe",@progbits
        .global dropped_fn
        dropped_fn: ud2
    """)
    run("ar", "rcs", "exclude.a", obj)
    run("ar", "rcsT", "exclude-thin.a", obj)
    for case, inputs in [
        ("regular", [entry, obj]),
        ("regular-gc", ["--gc-sections", entry, obj]),
        ("archive", [entry, "exclude.a"]),
        ("thin", ["--gc-sections", entry, "exclude-thin.a"]),
    ]:
        for _, path in images(ref, producers, "exclude-" + case, inputs, 42):
            data = path.read_bytes()
            require(b"EXCLUDED_SECTION_SENTINEL" not in data, (path, "retained bytes"))
            for name in (".data.ignored", ".bss.ignored", ".text.ignored"):
                require(not list(named_sections(data, name)), (path, name))
            # GNU ld omits the rows. LLD can leave undefined declarations.
            for name in ("gone", "dropped_bss", "dropped_fn"):
                for pos in symbol_positions(data, name):
                    require(struct.unpack_from("<H", data, pos+6)[0] == 0, (path, name))
            stripped(ref, path, inputs)
    for name in ("gone", "dropped_bss", "dropped_fn"):
        use = assemble("excluded-" + name, f"""
            .global _start
            _start: lea {name}(%rip),%rdi; mov $60,%eax; syscall
        """)
        for inputs in ([use, obj], ["--gc-sections", use, "exclude-thin.a"]):
            run(ref, "-o", "uses-ignored", *inputs, failure="missing")
            require(not Path("uses-ignored").exists(), "live reference to excluded section")
    print("SHF_EXCLUDE, retention, archive and live reference checks passed")
