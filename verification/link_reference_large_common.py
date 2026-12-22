"""SHN_X86_64_LCOMMON storage, coalescing and script selection."""

from pathlib import Path
import struct

from link_reference_ordinary import check_row
from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, require, run, symbols


def check_large_common(ref, producers):
    entry = assemble("large-common-start", """
        .globl _start
        _start: call store
            mov %eax,%edi
            mov $60,%eax
            syscall
    """)
    obj = "large-common.o"
    run("gcc", "-mcmodel=medium", "-fcommon", "-ffreestanding", "-fno-pie",
        "-fno-asynchronous-unwind-tables", "-O2", "-x", "c", "-c", "-", "-o", obj, source="""
        volatile long large[16384];
        long store(void) {
            large[3] += 42;
            return large[3];
        }
    """)
    data = Path(obj).read_bytes()
    at = symbol_position(data, "large")
    require(struct.unpack_from("<H", data, at+6)[0] == 0xff02, "expected SHN_X86_64_LCOMMON")
    run("ar", "rcs", "large-common.a", obj)
    for name, inputs in [("gcc", [entry, obj]), ("archive", ["--gc-sections", entry, "large-common.a"])]:
        for _, path in images(ref, producers, "large-common-"+name, inputs, 42):
            stripped(ref, path, inputs)
            check_row(path.read_bytes(), "large", ".lbss", 8, 0x10000003)

    use = assemble("large-common-use", """
        .globl _start
        _start: movabs $pool,%rax
            mov (%rax),%edi
            add $pool@SIZE,%edi
            add $10,%edi
            mov $60,%eax
            syscall
    """)
    big = assemble("large-aligned", ".largecomm pool,16,128")
    normal = assemble("large-ordinary", ".comm pool,32,8")
    typed = "large-typed.o"
    run("as", "--64", "--elf-stt-common=yes", "-o", typed, source="""
        .largecomm pool,32,8
        .section .note.GNU-stack,"",@progbits
    """)
    strong = assemble("large-strong", """
        .globl pool
        .data
        .type pool,@object
        pool: .long 28
        .size pool,4
    """)
    for case, defs, large in [
        ("both", [big, typed], True),
        ("typed-first", [typed, big], True),
        ("mixed", [big, normal], False),
        ("ordinary-first", [normal, big], False),
        ("override", [big, strong], False),
    ]:
        inputs = [use, *defs]
        for tool, path in images(ref, producers, "large-common-"+case, inputs, 42):
            stripped(ref, path, inputs)
            out = path.read_bytes()
            if case == "override":
                check_row(out, "pool", ".data", 1, 3)
                continue
            check_row(out, "pool", ".lbss" if large else ".bss", 8, 0x10000003 if large else 3)
            ptr, size = struct.unpack_from("<QQ", out, symbol_position(out, "pool")+8)
            require(ptr % 128 == 0 and size == 32, (tool, case, ptr, size))

    both = assemble("large-separate", """
        .globl _start
        _start: mov small(%rip),%edi
            add pool(%rip),%edi
            add initial(%rip),%edi
            mov $60,%eax
            syscall
        .data
        .globl initial
        initial: .long 42
        .comm small,4,4
    """)
    script = Path("large-common.ld")
    script.write_text("""PHDRS { program PT_LOAD FLAGS(5); storage PT_LOAD FLAGS(6); }
    SECTIONS {
        .text 0x401000 : { *(.text*) } :program
        .data 0x402000 : { *(.data*) } :storage
        .bss 0x403000 : { *(.bss*) *(COMMON) } :storage
        .lbss 0x405000 : { *(.lbss*) *(LARGE_COMMON) } :storage
    }""")
    inputs = ["-T", script, both, big]
    for tool, path in images(ref, producers, "large-common-script", inputs, 42):
        table = symbols(path)
        require(table["small"][0] == 0x403000 and table["pool"][0] == 0x405000, (tool, table))
        stripped(ref, path, inputs)

    for field, value, reason in [(4, 0x21, "expected global COMMON declaration"),
                                 (6, 0x03, "unsupported reserved symbol index"),
                                 (8, 3, "unsupported COMMON declaration")]:
        bad = bytearray(data)
        bad[at+field] = value
        Path("large-bad.o").write_bytes(bad)
        run(ref, "-o", "large-bad", entry, "large-bad.o", failure=reason)
        require(not Path("large-bad").exists(), "invalid large COMMON produced an output")
    print("GCC medium-model and mixed large COMMON storage passed")
