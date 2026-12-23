"""Sharing of read-only mergeable ELF strings and fixed-width constants."""

from pathlib import Path
import shutil
import struct

from link_reference_static import images, symbol_position, symbol_positions
from link_reference_tools import assemble, at, execute, require, run, symbols


def literal_input(index, word):
    return assemble(f"literal-{index}", f"""
        .section .rodata.str1.1,"aMS",@progbits,1
        .global word{index}
        local_word:
        word{index}: .asciz "{word}"
        .section .rodata.cst4,"aM",@progbits,4
        .balign 4
        .global value{index}
        value{index}: .long 42
    """)


def section_row(data, name):
    index, = struct.unpack_from("<H", data, symbol_position(data, name)+6)
    start, = struct.unpack_from("<Q", data, 40)
    return start+index*64


def reject_damage(ref, path, inputs):
    names = symbols(path)
    blob = bytearray(path.read_bytes())
    # Every input has the same local name. Two have the same address.
    # Displacing one of those two must still be detected.
    locals_ = symbol_positions(blob, "local_word")
    require(len(locals_) == 3, (path, locals_))
    same = [p for p in locals_ if struct.unpack_from("<Q", blob, p+8)[0] == names["word1"][0]]
    require(len(same) == 2, (path, same))
    for field in [8, 16]:
        broken = blob.copy()
        broken[same[0]+field] ^= 1
        Path("bad-local").write_bytes(broken)
        run(ref, "--audit", "bad-local", *inputs, failure="misplaced mergeable local")
    for name in ["word1", "word2", "value1", "_start"]:
        broken = blob.copy()
        broken[at(blob, names[name][0])] ^= 1
        Path("damaged-pool").write_bytes(broken)
        for mode in ["--audit", "--audit-stripped"]:
            run(ref, mode, "damaged-pool", *inputs, failure="observed bytes")
    # Change only the last object's copy of a shared value. Every
    # original use and literal must be checked even when it has no
    # separate physical bytes.
    src = bytearray(Path(inputs[-1]).read_bytes())
    row = section_row(src, "value3")
    pos, = struct.unpack_from("<Q", src, row+24)
    for offset, fmt, new in [(pos, "B", 43), (row+8, "Q", 2)]:
        bad = src.copy()
        struct.pack_into("<"+fmt, bad, offset, new)
        Path("changed-constant.o").write_bytes(bad)
        for mode in ["--audit", "--audit-stripped"]:
            run(ref, mode, path, *inputs[:-1], "changed-constant.o", failure="observed bytes")


def compiled_inputs(cc, *, split=True):
    # GCC qualifies the string section with the function name. The
    # two objects can reuse a temporary local name for the double.
    caller = """
        extern const char *left(void) __attribute__((visibility("hidden")));
        extern const char *right(void);
        extern double left_n(void), right_n(void);
        extern const unsigned char __ehdr_start[];
        __attribute__((noreturn,force_align_arg_pointer))
        void _start(void) {
            const char *a = left(), *b = right();
            long status = __ehdr_start[1] == 'E' && a[0] == 'L' && b[3] == 'n'
                          && left_n() == right_n() ? 42 : 1;
            __asm__ volatile ("syscall" : : "a"(60L), "D"(status) : "rcx", "r11", "memory");
            __builtin_unreachable();
        }
    """

    stem = f"{cc}-literal" if split else f"{cc}-ordinary"
    flags = ["-fno-asynchronous-unwind-tables", "-fno-stack-protector", "-ffunction-sections",
             "-fdata-sections"] if split else []

    def compile_c(name, source):
        obj = f"{stem}-{name}.o"
        run(cc, "-x", "c", "-c", "-O2", "-ffreestanding", "-fno-pie", *flags,
            "-o", obj, "-", source=source)
        return obj

    archive = f"{stem}.a"
    objects = [compile_c(name, f"""
        __attribute__((visibility("protected"))) const char *{name}(void) {{ return "Lean"; }}
        double {name}_n(void) {{ return 13.25; }}
    """) for name in ["left", "right"]]
    run("ar", "rcsT", archive, *objects)
    options = ["--gc-sections"] if split else []
    return [*options, compile_c("start", caller), archive]


def check_equal_bytes(ref, producers):
    """Bald stores a string and a constant once if their bytes agree, and pools
    sections of every name that share an output section."""
    main = assemble("equal-bytes", """
        .globl _start
        _start: lea .Lword(%rip),%rdx
                lea .Lvalue(%rip),%rsi
                lea .Llarge1(%rip),%r8
                lea .Llarge2(%rip),%r9
                mov (%rdx),%edi
                sub (%rsi),%edi
                add (%r8),%edi
                sub (%r9),%edi
                add $42,%edi
                mov $60,%eax; syscall
        .section .rodata.str1.1,"aMS",@progbits,1
        .Lword: .asciz "abc"
        .section .rodata.cst4,"aM",@progbits,4
        .Lvalue: .long 0x636261
        .section .lrodata.one,"aMSl",@progbits,1
        .Llarge1: .asciz "big"
        .section .lrodata.two,"aMSl",@progbits,1
        .Llarge2: .asciz "big"
    """)
    for tool, path in images(ref, producers, "equal-bytes", [main], 42):
        run("strip", "--strip-all", "-o", "equal-stripped", path)
        run(ref, "--audit-stripped", "equal-stripped", main)
        blob = path.read_bytes()
        if tool not in [ref, "ld.bfd"]:
            require(blob.count(b"abc\0") == 1, (tool, "a string and a constant"))
        if tool != ref:
            require(blob.count(b"big\0") == 1, (tool, "large constants"))
        broken = blob.replace(b"abc\0", b"abd\0")
        Path("unequal-bytes").write_bytes(broken)
        run(ref, "--audit", "unequal-bytes", main, failure="observed bytes")


def check_sharing(ref, producers):
    main = assemble("use-literals", """
        .globl _start
        _start: lea word1(%rip),%rdx
                lea word2(%rip),%rax
                lea word3(%rip),%rcx
                mov value1(%rip),%edi
                add value2(%rip),%edi
                sub value3(%rip),%edi
                mov $60,%eax; syscall
    """)
    files = [literal_input(i, text) for i, text in enumerate(["hello", "lo", "hello"], 1)]
    inputs = [main, *files]
    for i, tool in enumerate(producers):
        mode = [] if tool == "ld.bfd" else ["--no-incremental"]
        path = Path(f"pool-{i}")
        run(tool, *mode, "-static", "--build-id=none", "-O1", "-o", path, *inputs)
        execute(path, 42)
        names = symbols(path)
        require(names["value1"] == names["value2"] == names["value3"], (tool, "constants"))
        require(names["word1"] == names["word3"], (tool, "identical strings"))
        if tool == "ld.bfd":
            require(names["word1"][0]+3 == names["word2"][0], "expected GNU suffix merging")
        run(ref, "--audit", path, *inputs)
        run("strip", "--strip-all", "-o", "shared-stripped", path)
        run(ref, "--audit-stripped", "shared-stripped", *inputs)
        reject_damage(ref, path, inputs)
        if tool != "ld.bfd":
            run(tool, *mode, "-static", "--build-id=none", "-O0", "-o", "disjoint", *inputs)
            names = symbols("disjoint")
            require(names["value1"] != names["value2"], "expected separate copies at -O0")
            run(ref, "--audit", "disjoint", *inputs)
    check_equal_bytes(ref, producers)
    for cc in ["gcc", "clang"]:
        if cc == "clang" and not shutil.which(cc):
            continue
        inputs = compiled_inputs(cc)
        for tool, path in images(ref, producers, f"{cc}-literals", inputs, 42):
            run("strip", "--strip-all", "-o", "cc-stripped", path)
            run(ref, "--audit-stripped", "cc-stripped", *inputs)
            data = path.read_bytes()
            require(data[symbol_position(data, "left")+5] == 2, (tool, "left"))
            require(data[symbol_position(data, "right")+5] == 3, (tool, "right"))
    print("Lean static ELF: pooled constants, GCC and Clang literals and suffix audits passed")
