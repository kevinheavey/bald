"""Fold legacy constructor and destructor lists into modern callback arrays."""

from pathlib import Path
import shutil
import struct

from link_reference_arrays import contents, damaged
from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, named_sections, require, run, symbols


def compiled(ref, producers):
    if not shutil.which("clang"):
        return
    run("clang", "-fno-use-init-array", "-O2", "-ffreestanding", "-fno-pie",
        "-fno-asynchronous-unwind-tables", "-ffunction-sections", "-x", "c",
        "-c", "-o", "legacy.o", "-", source="""
        volatile int result = 1;
        __attribute__((constructor(1000))) static void scale(void) { result *= 5; }
        __attribute__((constructor(102))) static void early(void) { result += 6; }
        __attribute__((constructor)) static void last(void) { result++; }
        __attribute__((destructor(200))) static void finish(void) { result += 24; }
        __attribute__((destructor)) static void halve(void) { result /= 2; }
    """)
    data = Path("legacy.o").read_bytes()
    for name in [".ctors", ".ctors.65433", ".ctors.64535", ".dtors", ".dtors.65335"]:
        require(len(list(named_sections(data, name))) == 1, name)
    run("clang", "-O2", "-ffreestanding", "-fno-stack-protector", "-fno-pie",
        "-fno-asynchronous-unwind-tables", "-x", "c", "-c", "-o", "startup.o", "-",
        source="""
        typedef void (*Fn)(void);
        extern Fn __init_array_start[], __init_array_end[];
        extern Fn __fini_array_start[], __fini_array_end[];
        extern volatile int result;
        __attribute__((force_align_arg_pointer,noreturn))
        void _start(void) {
            for (Fn *p = __init_array_start; p < __init_array_end; ++p) (*p)();
            for (Fn *p = __fini_array_end; p > __fini_array_start; ) (*--p)();
            __asm__ volatile("syscall" : : "a"(60), "D"(result) : "rcx","r11","memory");
            __builtin_unreachable();
        }
    """)
    unused = assemble("dormant", """
        .globl dormant
        dormant: ret
        .section .ctors,"aw",@progbits
        .quad dormant
    """)
    run("ar", "rcsT", "legacy.a", unused, "legacy.o")
    for source in ["legacy.o", "legacy.a"]:
        inputs = ["--gc-sections", "startup.o", source]
        for tool, path in images(ref, producers, source+"-callbacks", inputs, 42):
            require("dormant" not in symbols(path), path)
            stripped(ref, path, inputs)
            contents(path, "init", 14, ["early", "scale", "last"], tool == ref)
            contents(path, "fini", 15, ["finish", "halve"], tool == ref)
            if tool == ref:
                damaged(ref, inputs, path)


def damaged_order(ref, path, inputs):
    # A writer which uses raw offsets, or advances by row number,
    # still produces three valid code pointers in the wrong order.
    data = path.read_bytes()
    section, = named_sections(data, ".fini_array")
    start, size = struct.unpack_from("<QQ", data, section+24)
    require(size == 24, (path, size))
    a, b, c = struct.unpack_from("<3Q", data, start)
    for words in [(c, b, a), (b, c, a), (a, 0x8f8e8d8c8b8a8988, c)]:
        changed = bytearray(data)
        struct.pack_into("<3Q", changed, start, *words)
        require(changed != data, words)
        bad = Path("legacy-damaged")
        bad.write_bytes(changed)
        run(ref, "--audit", bad, *inputs, failure="observed bytes")
        stripped(ref, bad, inputs, failure="observed bytes")


def check_legacy(ref, producers):
    compiled(ref, producers)
    # Both modern and inverted priorities occur. Reverse pointers within
    # each old list, including lists with a numeric suffix.
    obj = assemble("mixed-arrays", """
        .globl _start
        _start: mov $42,%edi; mov $60,%eax; syscall
        .quad __init_array_start, __init_array_end, __fini_array_start, __fini_array_end
        a: ret
        b: ret
        c: ret
        d: ret
        e: ret
        f: ret
        .section .ctors,"aw",@progbits
        .p2align 3
        .quad a,b
        .section .ctors.65434,"aw",@progbits
        .p2align 3
        .quad c,d
        .section .init_array.00100,"aw",@init_array
        .p2align 3
        .quad e
        .section .init_array.00102,"aw",@init_array
        .p2align 3
        .quad f
        .section .dtors,"aw",@progbits
        .p2align 3
        .quad a,b,c
    """)
    # RELA rows need not be sorted. Moving a row must keep the
    # destination slot, while a repeated offset leaves a slot missing.
    data = bytearray(Path(obj).read_bytes())
    header, = named_sections(data, ".rela.dtors")
    off, size = struct.unpack_from("<QQ", data, header+24)
    require(size == 72, "expected three destructor relocations")
    data[off:off+72] = data[off+24:off+72] + data[off:off+24]
    # RELA carries the addends. Every byte in the word-reversed copy
    # must be replaced, including the unshifted middle destructor.
    for name in (".ctors", ".ctors.65434", ".dtors"):
        section, = named_sections(data, name)
        start, count = struct.unpack_from("<QQ", data, section+24)
        data[start:start+count] = bytes(range(0x80, 0x80+count))
    Path("shuffled.o").write_bytes(data)
    for source in [obj, "shuffled.o"]:
        inputs = ["--gc-sections", source]
        for tool, path in images(ref, producers, "legacy-"+source, inputs, 42):
            contents(path, "init", 14, list("edcfba"), tool == ref)
            contents(path, "fini", 15, list("cba"), tool == ref)
            stripped(ref, path, inputs)
            if source == "shuffled.o" and tool == ref:
                damaged_order(ref, path, inputs)
    data[off:off+8] = data[off+24:off+32]
    Path("duplicate.o").write_bytes(data)
    run(ref, "-o", "bad-offset", "duplicate.o", failure="unsupported allocated section")
    require(not Path("bad-offset").exists(), "wrote invalid array")
    for i, row in enumerate([
        ".quad -1", ".quad 0", ".long cb", ".quad cb,0", ".quad cb; .balign 16",
        ".globl table; table: .quad cb", ".quad cb; .reloc 0,R_X86_64_64,cb",
    ]):
        bad = assemble(f"bad-legacy-{i}", f"""
            .globl _start
            _start: ret
            cb: ret
            .section .ctors,"aw",@progbits
            {row}
        """)
        run(ref, "-o", "bad-legacy", bad, failure="unsupported allocated section")
        require(not Path("bad-legacy").exists(), row)
    print("Legacy callback list reversal, priority order and GC passed")
