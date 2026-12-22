"""Application-defined and x86-64 large sections in ordinary static links."""

from pathlib import Path
import shutil
import struct

from link_reference_sections import stripped
from link_reference_sharing import section_row
from link_reference_static import images
from link_reference_tools import assemble, at, require, run, symbols


def check_row(data, symbol, name, kind, flags):
    row = section_row(data, symbol)
    start, = struct.unpack_from("<Q", data, 40)
    index, = struct.unpack_from("<H", data, 62)
    strings, = struct.unpack_from("<Q", data, start + 64*index + 24)
    offset, code, attrs = struct.unpack_from("<IIQ", data, row)
    actual = data[strings+offset:].split(b"\0", 1)[0]
    require((actual, code, attrs) == (name.encode(), kind, flags), (symbol, actual, code, attrs))
    return row


def application(ref, producers, cc):
    main = assemble("application-start", """
        .global _start
        _start: mov left(%rip),%edi
                call read_score
                add state(%rip),%eax
                mov %eax,%edi
                mov $60,%eax
                syscall
        .section .scratch.track,"aw",@nobits
        .balign 32
        .global state
        state: .skip 128
    """)
    run(cc, "-x", "c", "-ffreestanding", "-fno-pic", "-O2", "-fno-unwind-tables",
        "-fno-asynchronous-unwind-tables", "-c", "-o", "application.o", "-", source="""
        __attribute__((section(".firmware.v1"))) const int left = 29;
        __attribute__((section(".parameters-2"))) int right = 13;
        __attribute__((section(".early.boot"))) int read_score(int x) { return x + right; }
        __attribute__((section(".unused-entry"))) int unused = 99;
    """)
    run("ar", "rcsT", "application.a", "application.o")
    args = ["--gc-sections", main, "application.a"]
    for _, path in images(ref, producers, cc + "-application", args, 42):
        stripped(ref, path, args)
        data = path.read_bytes()
        check_row(data, "left", ".firmware.v1", 1, 2)
        check_row(data, "right", ".parameters-2", 1, 3)
        check_row(data, "read_score", ".early.boot", 1, 6)
        check_row(data, "state", ".scratch.track", 8, 3)
        table = symbols(path)
        require("unused" not in table and table["state"][0] % 32 == 0, table)
        broken = bytearray(data)
        broken[at(data, table["left"][0])] ^= 1
        Path("bad-application").write_bytes(broken)
        for mode in ("--audit", "--audit-stripped"):
            run(ref, mode, "bad-application", *args, failure="observed bytes")


def large_code(ref, producers, cc):
    # Always exercise SHF_X86_64_LARGE on code, even with a compiler
    # that uses .text for the large code model.
    main = assemble("large-code-start", """
        .section .ltext,"axl",@progbits
        .global _start
        _start: mov $127,%edi
                movabs $compute,%rax
                call *%rax
                mov %eax,%edi
                mov $60,%eax
                syscall
    """)
    run(cc, "-x", "c", "-O2", "-ffreestanding", "-fno-pic", "-fno-pie", "-mcmodel=large",
        "-fno-asynchronous-unwind-tables", "-fno-unwind-tables", "-c", "-o", "large-code.o", "-",
        source="""
        static const unsigned char table[129] = { [127] = 24 };
        unsigned char input[129] = { [127] = 18 };
        int compute(int i) { return table[i] + input[i]; }
    """)
    run("ar", "rcs", "large-code.a", "large-code.o")
    args = ["--gc-sections", main, "large-code.a"]
    for tool, path in images(ref, producers, cc + "-large-code", args, 42):
        stripped(ref, path, args)
        data = path.read_bytes()
        row = check_row(data, "_start", ".ltext", 1, 0x10000006)
        if tool == ref:
            damaged = bytearray(data)
            damaged[row+11] ^= 0x10
            Path("missing-large-code").write_bytes(damaged)
            run(ref, "--check", "missing-large-code", *args, failure="symbol table or metadata differs")


def large_data(ref, producers):
    main = assemble("large-start", """
        .global _start
        _start: movabs $table,%rax
                mov (%rax),%edi
                movabs $initialized,%rax
                add (%rax),%edi
                movabs $staging,%rax
                add (%rax),%edi
                mov $60,%eax
                syscall
    """)
    run("gcc", "-x", "c", "-fno-pic", "-mcmodel=medium", "-mlarge-data-threshold=0",
        "-fno-common", "-c", "-o", "large-data.o", "-", source="""
        int staging[4];
        int initialized[4] = {13, 5};
        const int table[4] = {29, 4};
    """)
    args = [main, "large-data.o"]
    for tool, path in images(ref, producers, "large", args, 42):
        stripped(ref, path, args)
        data = path.read_bytes()
        check_row(data, "table", ".lrodata", 1, 0x10000002)
        check_row(data, "staging", ".lbss", 8, 0x10000003)
        row = check_row(data, "initialized", ".ldata", 1, 0x10000003)
        if tool == ref:
            broken = bytearray(data)
            broken[row+11] ^= 0x10
            Path("missing-large").write_bytes(broken)
            run(ref, "--check", "missing-large", *args, failure="symbol table or metadata differs")
    source = bytearray(Path("large-data.o").read_bytes())
    source[section_row(source, "initialized")+11] |= 0x20
    Path("unknown-flag.o").write_bytes(source)
    run(ref, "-o", "refused-section", main, "unknown-flag.o", failure="unsupported allocated")


def check_ordinary(ref, producers):
    for cc in ["gcc", "clang"]:
        if cc == "gcc" or shutil.which(cc):
            application(ref, producers, cc)
            large_code(ref, producers, cc)
    large_data(ref, producers)
    for name, flags, kind in [(".private", "awx", "progbits"), (".scratch", "ax", "nobits"),
                              (".eh_frame", "aw", "progbits"), (".rela.text", "a", "progbits")]:
        obj = assemble("unsafe-section", f'.section {name},"{flags}",@{kind}\n.global bad\nbad: .skip 8')
        run(ref, "-o", "refused-section", "large-start.o", obj, failure="expected ordinary")
    require(not Path("refused-section").exists(), "invalid input left an image")
    print("Static ELF application sections, permissions and large data passed")
