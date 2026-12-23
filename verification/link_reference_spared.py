"""Sections that GNU ld and Bald keep under --gc-sections and the reference drops."""

from link_reference_tools import assemble, require, run, symbols

START = """
    .global _start
    .section .text._start,"ax",@progbits
    _start: mov $60, %eax
        xor %edi, %edi
        syscall
"""

EXTRA = """
    .section .text.extra,"ax",@progbits
    extra: call helper
"""

# What refers to the function extra, and whether GNU ld keeps it for that.
CASES = {
    "nothing": ("", False),
    "unloaded": ('.section .other,"",@progbits\n.quad extra', False),
    "retained": ('.section .other,"R",@progbits\n.quad extra', True),
    "note": ('.section .note.probe,"",@note\n.long 4, 8, 1\n.asciz "abc"\n.quad extra', True),
    "jcr": ('.section .jcr,"aw",@progbits\n.quad extra', True),
    "init": ('.global _init\n.section .text.init,"ax",@progbits\n_init: jmp extra', True),
    "bound": ('.section .note.probe,"",@note\n.long 4, 8, 1\n.asciz "abc"\n.quad __start_hooks\n'
              '.section hooks,"a",@progbits\n.quad extra', True),
}


def check_spared(ref, bald):
    helper = assemble("spared-helper", """
        .global helper
        .section .text.helper,"ax",@progbits
        helper: ret
    """)
    linkers = [["ld.bfd"]] + ([[bald, "--flavor", "ld.bfd"]] if bald else [])
    for case, (user, keeps) in CASES.items():
        source = assemble(f"spared-{case}", START + EXTRA + user + "\n")
        args = ["--gc-sections", source]
        run(ref, "-o", f"own-{case}", *args, helper)
        require("extra" not in symbols(f"own-{case}"), case)
        # The reference needs no name for what it drops.
        run(ref, "-o", f"dropped-{case}", *args)
        for index, linker in enumerate(linkers):
            linked = f"spared-{case}-{index}"
            run(*linker, "--build-id=none", "-o", linked, *args, helper)
            require(("extra" in symbols(linked)) == keeps, (case, linker))
            run(ref, "--audit", linked, *args, helper)
            run(*linker, "--build-id=none", "-o", f"broken-{case}-{index}", *args,
                failure="undefined reference to `helper'" if keeps else None)
