"""Real ELF64 escape numbering at reserved symbol indices and the 16-bit boundary."""

from pathlib import Path
import shutil
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, require, run, symbols


def word(data, pos):
    return struct.unpack_from("<I", data, pos)[0]


def quad(data, pos):
    return struct.unpack_from("<Q", data, pos)[0]


def controls(ref, obj, start):
    data = bytearray(Path(obj).read_bytes())
    directory = quad(data, 40)
    count = quad(data, directory+32)
    names = word(data, directory+40)
    require(struct.unpack_from("<2H", data, 60) == (0, 0xffff) and 0xff00 <= names < count,
            "expected extended counts")
    rows = range(directory, directory+count*64, 64)
    ext, = (p for p in rows if word(data, p+4) == 18)
    st = directory + word(data, ext+40)*64
    syms = quad(data, st+24)
    indices = quad(data, ext+24)
    targets = {}
    for i in range(quad(data, st+32)//24):
        pos = syms+24*i
        code, = struct.unpack_from("<H", data, pos+6)
        index = word(data, indices+4*i)
        if code == 0xffff:
            targets[index] = i
        else:
            require(index == 0, (code, index))
    require(set(targets) == {0xff02, 0xfff1, 0xfff2, 65537}, targets)
    slot = targets[65537]
    bad = Path("bad-index.o")
    for fmt, off, value in [
        ("Q", directory+32, 0xff00-1), ("Q", directory+32, 1 << 32),
        ("I", directory+40, 1), ("I", directory+40, count),
        ("H", 62, 1), ("H", 60, 4),
        ("I", ext+4, 1), ("I", ext+40, 0), ("I", ext+44, 1),
        ("Q", ext+32, quad(data, ext+32)-4), ("Q", ext+48, 8), ("Q", ext+56, 8),
        ("I", indices, 1), ("I", indices+4*slot, count), ("I", indices+4*slot, 0),
        ("I", indices+4*slot, 1), ("H", syms+24*slot+6, 1),
    ]:
        change = data.copy()
        struct.pack_into("<"+fmt, change, off, value)
        bad.write_bytes(change)
        run(ref, "-o", "bad-numbering", bad, start, failure="")
        require(not Path("bad-numbering").exists(), (fmt, off, value))


def check_extended(ref, producers):
    # An unused local row cannot hide an out-of-range ordinary index.
    small = assemble("bad-direct", """
        .globl _start
        _start: mov $60,%eax; xor %edi,%edi; syscall
        .local unreferenced
        unreferenced: ret
    """)
    data = bytearray(Path(small).read_bytes())
    pos = symbol_position(data, "unreferenced")
    data[pos+6:pos+8] = data[60:62]
    Path(small).write_bytes(data)
    run(ref, "-o", "bad-direct", small, failure="direct symbol section out of range")
    require(not Path("bad-direct").exists(), "accepted an out-of-range direct symbol")
    # GNU as starts with the null, .text, .data and .bss rows. Three
    # real sections then bear the same numbers as reserved symbols.
    # The code section would alias the next file's .text at stride 2^16.
    def padding(name, length):
        return "".join(f'.section .{name}{i},"",@progbits\n' for i in range(length))

    source = padding("pad", 0xff02-4)+"""
        .section .rodata.lcomm,"a",@progbits
        .globl physical_large
        physical_large: .long 1
    """+padding("middle", 0xfff1-0xff03)+"""
        .section .rodata.abs,"a",@progbits
        .globl physical_abs
        physical_abs: .long 20
        .section .rodata.common,"a",@progbits
        .globl physical_common
        physical_common: .long 21
    """+padding("more", 65537-0xfff3)+"""
        .section .text.answer,"ax",@progbits
        .global answer, fixed
        .type answer, @function
        answer: mov physical_abs(%rip),%eax; add physical_common(%rip),%eax
          add physical_large(%rip),%eax; ret
        fixed=13
        .comm tentative,4,4
    """
    obj = assemble("extended", source)
    start = assemble("extended-main", """
        .global _start
        _start: call answer; add tentative(%rip),%eax; add $fixed,%eax; sub $13,%eax
          mov %eax,%edi; mov $60,%eax; syscall
    """)
    run("ar", "rcs", "extended.a", obj)
    for case, inputs in [("direct", [obj, start]), ("gc", ["--gc-sections", obj, start]),
                         ("archive", [start, "extended.a"])]:
        for _, path in images(ref, producers, "extended-"+case, inputs, 42):
            table = symbols(path)
            require(table["fixed"] == (13, "A") and table["tentative"][1] == "B", table)
            require(all(table["physical_" + name][1] == "R"
                        for name in ["abs", "common", "large"]), table)
            if case == "gc":
                stripped(ref, path, inputs)
    # LLVM places the shared string table early, so the count escapes
    # while e_shstrndx remains a direct index.
    if shutil.which("clang"):
        other = "extended-clang.o"
        run("clang", "-target", "x86_64-linux-gnu", "-x", "assembler", "-c", "-o", other, "-",
            source=source+'\n.section .note.GNU-stack,"",@progbits\n')
        count, names = struct.unpack_from("<2H", Path(other).read_bytes(), 60)
        require(count == 0 and 0 < names < 0xff00, (count, names))
        images(ref, producers, "extended-clang", ["--gc-sections", other, start], 42)
    # When objcopy drops the symbol table it must keep both escapes
    # in section zero. The section range keeps anonymous data live.
    anonymous = "extended-anonymous.o"
    run("objcopy", "--strip-all", "--rename-section", ".rodata.abs=packets", obj, anonymous)
    data = Path(anonymous).read_bytes()
    require(word(data, 60) == 0xffff0000 and quad(data, quad(data, 40)+32) > 65536,
            "lost extended section count or name table")
    consumer = assemble("extended-consumer", """
        .globl _start
        _start: mov __start_packets(%rip),%edi
          add $22,%edi; mov $60,%eax; syscall
    """)
    inputs = ["--gc-sections", consumer, anonymous]
    for _, path in images(ref, producers, "extended-anonymous", inputs, 42):
        stripped(ref, path, inputs)
    controls(ref, obj, start)
    print("Extended ELF section counts, names, symbol indices and cross-file references passed")
