"""The two ELF encodings for tentative object definitions."""

from pathlib import Path
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, execute, require, run


def check_common_types(ref, producers, bald=None):
    use = """
        .global _start
        _start: mov pointer(%rip),%rax
                mov (%rax),%edi
                add $total@SIZE,%edi
                {extra}
                add $26,%edi
                mov $60,%eax
                syscall
    """
    start = assemble("typed-use", use.format(extra=""))
    # Keep the displaced section reachable in the stripped image too.
    weak_use = assemble("typed-displace", use.format(extra="add weak_storage(%rip),%edi; sub $99,%edi"))
    # Use the assembler's actual STT_COMMON mode, including a relocation
    # from the defining file so rowKey also sees this type.
    typed = "typed-storage.o"
    run("as", "--64", "--elf-stt-common=yes", "-o", typed, source="""
        .comm total,16,64
        .section .data.pointer,"aw"
        .global pointer
        pointer: .quad total
        .section .note.GNU-stack,"",@progbits
    """)
    data = Path(typed).read_bytes()
    pos = symbol_position(data, "total")
    require(data[pos+4] == 0x15, "assembler did not emit STT_COMMON")
    small = assemble("typed-small", ".comm total,4,8")
    larger = assemble("typed-aligned", ".comm total,8,128")
    weak = assemble("typed-weak", """
        .data
        .global weak_storage
        .weak total
        weak_storage:
        total: .long 99
        .size total,4
    """)
    strong = assemble("typed-strong", """
        .data
        .global total
        .type total,@object
        .size total,4
        total: .long 12
    """)
    for mode in ("rcs", "rcsT"):
        run("ar", mode, f"typed-{mode}.a", typed)
    for case, providers, alignment in [
        ("single", [typed], 64),
        ("object-first", [small, typed], 64),
        ("common-first", [typed, larger], 128),
        ("displace-weak", [weak, typed, larger], 128),
        ("regular", ["typed-rcs.a"], 64),
        ("thin", ["typed-rcsT.a"], 64),
        ("override", [typed, strong], 1),
    ]:
        entry = weak_use if case == "displace-weak" else start
        args = (["--gc-sections"] if case == "thin" else []) + [entry, *providers]
        for tool, path in images(ref, producers, "typed-" + case, args, 42):
            stripped(ref, path, args)
            out = path.read_bytes()
            at = symbol_position(out, "total")
            address, size = struct.unpack_from("<QQ", out, at+8)
            require(address % alignment == 0 and size == (4 if case == "override" else 16),
                    (tool, case, address, alignment, size))
            require(out[at+4] in (0x11, 0x15), (tool, case, out[at+4]))
            if tool == ref and case == "single":
                require(out[at+4] == 0x11, "COMMON allocation did not become an object")
                wrong = bytearray(out)
                wrong[at+4] = 0x12
                Path("typed-function").write_bytes(wrong)
                run(ref, "--check", "typed-function", *args, failure="image does not satisfy")
                run(ref, "--audit", "typed-function", *args, failure="COMMON symbol type")
        if bald:
            # Only the first installation updates the type. LLD reports
            # it for allocated storage, GNU always publishes an object.
            for flavor in ("ld.bfd", "ld.lld"):
                path = Path(f"typed-{case}-{flavor}")
                run(bald, "--flavor", flavor, "--no-incremental", "--no-fork",
                    "-static", "--build-id=none", "-o", path, *args)
                execute(path, 42)
                run(ref, "--audit", path, *args)
                out = path.read_bytes()
                at = symbol_position(out, "total")
                typed_first = case not in ("object-first", "override")
                expected = 0x15 if flavor == "ld.lld" and typed_first else 0x11
                require(out[at+4] == expected, (flavor, case, out[at+4], expected))
    for section in (0, 1, 0xfff1):
        bad = bytearray(data)
        struct.pack_into("<H", bad, pos+6, section)
        Path("typed-wrong.o").write_bytes(bad)
        run(ref, "-o", "typed-rejected", start, "typed-wrong.o", failure="unsupported external")
        require(not Path("typed-rejected").exists(), "invalid STT_COMMON produced an output")
    print("Static STT_COMMON, object coalescing, lazy storage and overrides passed")
