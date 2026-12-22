"""An empty array can be anchored at the text following split .init."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, at, require, run, symbols


def check_init_anchor(ref, producers):
    head = assemble("anchor-head", """
        .section .init,"ax",@progbits
        .globl boot
        boot: xor %edi,%edi
    """)
    tail = assemble("anchor-tail", """
        .section .init,"ax",@progbits
        .p2align 3
        add $42,%edi; ret
    """)
    for got in (False, True):
        extra = "xor %ecx,%ecx; or result@GOTPCREL(%rip),%rcx; add (%rcx),%edi" if got else ""
        data = '.data; .globl result; result: .long 0' if got else ""
        start = f"anchor-entry-{got}.o"
        run("as", "--64", "-mrelax-relocations=no", "-o", start, source=f"""
            .globl _start, endpoints
            .weak __init_array_start, __init_array_end
            .p2align 5
            _start:
                call boot
                {extra}
                mov $60,%eax
                syscall
            .balign 8
            endpoints: .quad __init_array_start, __init_array_end
            {data}
            .section .note.GNU-stack,"",@progbits
        """)
        args = ["--gc-sections", head, start, tail]
        for tool, path in images(ref, producers, "init-anchor-"+str(got), args, 42):
            stripped(ref, path, args)
            names = symbols(path)
            begin = names["__init_array_start"][0]
            require(begin == names["__init_array_end"][0], path)
            bad = bytearray(path.read_bytes())
            off = at(bad, names["endpoints"][0])
            require(struct.unpack_from("<QQ", bad, off) == (begin, begin), path)
            # The output symbols and both references still agree with
            # each other. Neither can justify this off-by-one address.
            for i, name in enumerate(("__init_array_start", "__init_array_end")):
                struct.pack_into("<Q", bad, off+8*i, begin+1)
                struct.pack_into("<Q", bad, symbol_position(bad, name)+8, begin+1)
            Path("wrong-origin").write_bytes(bad)
            run(ref, "--audit", "wrong-origin", *args, failure="stale linker-defined symbol")
            stripped(ref, "wrong-origin", args, failure="GOT references" if got else "observed bytes")
    print("Empty arrays following aligned startup fragments passed")
