"""Static GOT callers can also use separately pooled local strings."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import at, require, run, symbols


def check_got_merge(ref, producers):
    run("as", "--64", "-mrelax-relocations=no", "-o", "got-merge.o", source="""
        .globl _start, read_path, read_empty, state
        _start:
            xor %ecx,%ecx
            or state@GOTPCREL(%rip),%rcx
        read_path:
            lea .LC0(%rip),%rsi
        read_empty:
            lea .LC1(%rip),%rdx
            mov (%rcx),%edi
            cmpb $47,(%rsi)
            jne failure
            cmpb $0,(%rdx)
            je done
        failure:
            xor %edi,%edi
        done:
            mov $60,%eax
            syscall
        .section .rodata.test.str1.1,"aMS",@progbits,1
        .LC0: .asciz "/dev/null"
        .LC1: .asciz ""
        .data
        state: .long 42
        .section .note.GNU-stack,"",@progbits
    """)
    args = ["--gc-sections", "got-merge.o"]
    for tool, path in images(ref, producers, "got-merge", args, 42):
        stripped(ref, path, args)
        data = path.read_bytes()
        names = symbols(path)

        def target(name):
            pc = names[name][0]
            disp, = struct.unpack_from("<i", data, at(data, pc)+3)
            return pc+7+disp

        text = at(data, target("read_path"))
        empty = at(data, target("read_empty"))
        require(data[text:text+10] == b"/dev/null\0" and data[empty] == 0, path)
        code = at(data, names["_start"][0])
        slot, = struct.unpack_from("<i", data, code+5)
        cursor = at(data, names["_start"][0]+9+slot)
        for pos in {text+3, text+9, empty, cursor, at(data, names["state"][0])}:
            changed = bytearray(data)
            changed[pos] ^= 1
            Path("wrong-merge").write_bytes(changed)
            run(ref, "--audit", "wrong-merge", *args, failure="GOT references")
            stripped(ref, "wrong-merge", args, failure="GOT references")
            if tool == ref:
                run(ref, "--check", "wrong-merge", *args, failure="image does not satisfy")
    print("Shared or reordered string entries with a live GOT pointer passed")
