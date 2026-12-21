"""Exercise the x86-64 GOT planner on real objects, including alternate linkers."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_reference import named_sections
from link_reference_tools import assemble, at, execute, require, run, symbols


def section(data, name):
    [header] = named_sections(data, name)
    return struct.unpack_from("<QQQ", data, header + 16)


def damage(ref, args, data, *offsets):
    for pos in offsets:
        broken = bytearray(data)
        broken[pos] ^= 1
        Path("damaged").write_bytes(broken)
        run(ref, "--check", "damaged", *args, failure="does not satisfy")


def link(ref, name, args, expected, others=()):
    path = Path(name)
    run(ref, "-o", path, *args)
    run(ref, "--check", path, *args)
    execute(path, expected)
    run(ref, "-o", name + "-again", *args)
    data = path.read_bytes()
    require(data == Path(name + "-again").read_bytes(), "nondeterministic PIC image")
    for linker in others:
        other = Path(name + "-" + Path(linker).name)
        run(linker, "-static", "-o", other, *args)
        execute(other, expected)
    return data, symbols(path)


def rip(data, addr, opcode):
    pos = at(data, addr)
    require(data[pos:pos+len(opcode)] == opcode, (opcode, data[pos:pos+len(opcode)]))
    disp, = struct.unpack_from("<i", data, pos + len(opcode))
    return addr + len(opcode) + 4 + disp


def shared(ref, others):
    start = assemble("start", """
        .globl _start
        _start:
            mov value@GOTPCREL(%rip),%r10
            mov (%r10),%edi
            call relay
            cmp %eax,%edi
            jne failed
        .globl invoke
        invoke:
            call *fetch@GOTPCREL(%rip)
            add %eax,%edi
            mov $60,%eax
            syscall
        failed: ud2
        .globl relay
        relay: jmp *fetch@GOTPCREL(%rip)
    """)
    fetch = assemble("fetch", """
        .globl fetch
        fetch:
            mov value@GOTPCREL(%rip),%rax
            mov (%rax),%eax
            ret
        .section .text.unused,"ax"
        dead:
            mov unused@GOTPCREL(%rip),%rax
        .section .data.unused,"aw"
        .globl unused
        unused: .quad 1
    """)
    value = assemble("value", ".data; .globl value; value: .long 21")
    run("ar", "rcs", "library.a", fetch, value)
    args = ["--gc-sections", start, "library.a"]
    run(ref, "-o", "failed", "--relax-gp", *args, failure="gp relaxation requires RISC-V")
    indirect = ["--no-relax", *args]
    data, syms = link(ref, "shared", indirect, 42, others)
    require("unused" not in syms, "GC retained a dead GOT use")
    va, pos, size = section(data, ".got")
    require(size == 16 and va % 8 == 0 and at(data, va) == pos, "expected two slots")
    require(struct.unpack_from("<QQ", data, pos) == (syms["value"][0], syms["fetch"][0]),
            "wrong GOT contents")
    require(rip(data, syms["_start"][0], b"\x4c\x8b\x15") ==
            rip(data, syms["fetch"][0], b"\x48\x8b\x05") == va, "slots not shared")
    require(rip(data, syms["invoke"][0], b"\xff\x15") == va + 8, "call slot")
    require(rip(data, syms["relay"][0], b"\xff\x25") == va + 8, "shared jump slot")
    damage(ref, indirect, data, pos, pos+8, at(data, syms["_start"][0])+3,
           at(data, syms["fetch"][0])+3)
    data, syms = link(ref, "relaxed", args, 42, others)
    require(not list(named_sections(data, ".got")), "unused GOT after relaxation")
    require(rip(data, syms["_start"][0], b"\x4c\x8d\x15") ==
            rip(data, syms["fetch"][0], b"\x48\x8d\x05") == syms["value"][0], "LEA target")
    require(rip(data, syms["invoke"][0], b"\x67\xe8") == syms["fetch"][0], "direct call")
    require(rip(data, syms["relay"][0], b"\x67\xe9") == syms["fetch"][0], "direct jump")
    damage(ref, args, data, at(data, syms["_start"][0])+1, at(data, syms["invoke"][0]),
           at(data, syms["relay"][0])+1)
    run(ref, "--check", "relaxed", *indirect, failure="does not satisfy")
    run(ref, "--check", "shared", *args, failure="does not satisfy")

    # Plain GOTPCREL has no relaxation promise. Its two uses still share one slot.
    run("as", "--64", "-mrelax-relocations=no", "-o", "plain.o", source="""
        .globl _start,second
        _start: mov value@GOTPCREL(%rip),%rax
        second: mov value@GOTPCREL(%rip),%r10
        mov (%rax),%edi
        add (%r10),%edi
        mov $60,%eax
        syscall
        .section .note.GNU-stack,"",@progbits
    """)
    data, syms = link(ref, "plain", ["plain.o", value], 42, others)
    va, pos, size = section(data, ".got")
    require(size == 8 and struct.unpack_from("<Q", data, pos)[0] == syms["value"][0], "plain GOT")
    require(rip(data, syms["_start"][0], b"\x48\x8b\x05") ==
            rip(data, syms["second"][0], b"\x4c\x8b\x15") == va, "plain displacement")


def bindings(ref, others):
    # Normal, undefined weak, and absolute targets use different value rules.
    start = assemble("bindings", """
        .weak missing
        .globl _start
        _start:
            mov missing@GOTPCREL(%rip),%rax
            mov limit@GOTPCREL(%rip),%rdi
            add %eax,%edi
            mov $60,%eax
            syscall
    """)
    data, _ = link(ref, "bindings", ["--defsym=limit=42", start], 42, others)
    _, pos, size = section(data, ".got")
    require(size == 16 and struct.unpack_from("<QQ", data, pos) == (0, 42), "fixed values")
    # Local names must not be interned across input symbol tables.
    files = [assemble("local" + fn, f"""
        .globl {fn}
        {fn}: mov item@GOTPCREL(%rip),%rax; mov (%rax),%eax; ret
        .data
        item: .long {n}
    """) for fn, n in [("one", 10), ("two", 32)]]
    caller = assemble("local_start", """
        .globl _start
        _start: call one; mov %eax,%edi; call two; add %eax,%edi; mov $60,%eax; syscall
    """)
    data, _ = link(ref, "locals", ["--no-relax", caller, *files], 42, others)
    _, pos, size = section(data, ".got")
    targets = struct.unpack_from("<QQ", data, pos)
    require(size == 16 and [data[at(data, x)] for x in targets] == [10, 32], "aliased local keys")


def compiler(ref, others, cc):
    # Use compiler-selected operands and let a later thin archive supply
    # the GOT-bearing function (including its own archive demand).
    start = assemble("c-start", """
        .globl _start
        _start: call calculate; mov %eax,%edi; mov $60,%eax; syscall
    """)
    run(cc, "-O2", "-c", "-ffreestanding", "-fPIC", "-fno-plt", "-fcf-protection=none",
        "-fno-stack-protector", "-fno-asynchronous-unwind-tables", "-o", "calculate.o",
        "-x", "c", "-", source="""
        extern int value;
        extern int add(int);
        int calculate(void) { return add(value) + 1; }
    """)
    defs = assemble("defs", """
        .globl value,add
        .protected value
        add: lea 1(%rdi),%eax; ret
        .data
        value: .long 40
    """)
    archive = cc + "-thin.a"
    run("ar", "rcsT", archive, "calculate.o", defs)
    args = ["--gc-sections", start, archive]
    name = cc + "-static"
    link(ref, name, args, 42, others)
    require("PROTECTED" in run("readelf", "-sW", name), "lost visibility")


def scripted(ref, others):
    start = assemble("scripted", """
        .section .startup,"ax"
        .globl _start
        _start: mov value@GOTPCREL(%rip),%rax
                mov (%rax),%edi
                mov $60,%eax
                syscall
        .section .counter,"aw"
        .globl value
        value: .long 42
    """)
    script = Path("got.ld")
    script.write_text("""PHDRS { code PT_LOAD FLAGS(5); ram PT_LOAD FLAGS(6); }
    SECTIONS {
        .text 0x440000 : { *(.startup) } :code
        .got 0x441000 : { *(.got) } :ram
        .data : { *(.counter) } :ram
    }""")
    run(ref, "-o", "declared", "--no-relax", "-T", script, start,
        failure="explicit PHDRS are unsupported for PIC links")
    require(not Path("declared").exists(), "unsupported PHDRS left an image")

    script.write_text("""SECTIONS {
        . = 0x440000;
        .text : { *(.startup) }
        . = ALIGN(4096);
        .got : { *(.got) }
        .data : { *(.counter) }
    }""")
    args = ["--no-relax", "-T", script, start]
    data, syms = link(ref, "scripted", args, 42, others)
    got, _, size = section(data, ".got")
    require((syms["_start"][0], got, size, syms["value"][0]) == (0x440000, 0x441000, 8, 0x441008),
            "script ignored the synthetic table")
    require(rip(data, syms["_start"][0], b"\x48\x8b\x05") == got, "scripted GOT reference")


def prefixed(ref, others):
    # GNU as marks these FS-relative operations relaxable. Use a
    # nonzero FS base so dropping it changes the executed function.
    # The freestanding process exits without returning to a C runtime.
    obj = assemble("prefixed", """
        .globl _start,wrong,shadow,move,invoke,jump
        _start:
            lea shadow(%rip),%rsi
            lea wrong@GOTPCREL(%rip),%rcx
            sub %rcx,%rsi
            mov $0x1002,%edi
            mov $158,%eax
            syscall
            test %eax,%eax
            jne wrong
            xor %edi,%edi
        move:   mov %fs:wrong@GOTPCREL(%rip),%r8
            call *%r8
        invoke: call *%fs:wrong@GOTPCREL(%rip)
        jump:   jmp *%fs:wrong@GOTPCREL(%rip)
        right:
            add $14,%edi
            cmp $42,%edi
            je stop
            ret
        wrong:
            mov $7,%edi
        stop:
            mov $60,%eax
            syscall
        .data
        .balign 8
        shadow: .quad right
    """)
    link(ref, "segmented-control", ["--no-relax", obj], 42, others)
    data, syms = link(ref, "segmented", ["--relax", obj], 42)
    va, _, size = section(data, ".got")
    require(size == 8, "prefixed instructions should keep one shared slot")
    for label, op in [("move", b"\x64\x4c\x8b\x05"), ("invoke", b"\x64\xff\x15"),
                      ("jump", b"\x64\xff\x25")]:
        require(rip(data, syms[label][0], op) == va, "lost segment-relative addressing")


def boundaries(ref):
    # A remote BSS symbol is addressable through a nearby GOT entry
    # even though a direct LEA could not reach it.
    start = assemble("far-start", """
        .globl _start
        _start: mov far@GOTPCREL(%rip),%rdi; mov $60,%eax; syscall
    """)
    far = assemble("far", """
        .bss
        .skip 0x80000000
        .skip 0x80000000
        .globl far
        far: .zero 8
    """)
    run(ref, "-o", "far", start, far)
    run(ref, "--check", "far", start, far)
    data = Path("far").read_bytes()
    va, pos, size = section(data, ".got")
    syms = symbols("far")
    require(size == 8 and rip(data, syms["_start"][0], b"\x48\x8b\x3d") == va,
            "out-of-reach relaxation")
    require(struct.unpack_from("<Q", data, pos)[0] == syms["far"][0] >= 2**32, "truncated address")

    # Noncanonical addends and non-load instructions keep their indirection.
    obj = assemble("other-use", """
        .globl _start,read_high
        _start: mov $42,%edi; mov $60,%eax; syscall
        read_high: mov value@GOTPCREL+4(%rip),%eax
        .data
        .globl value
        value: .quad 42
    """)
    data, syms = link(ref, "offset", [obj], 42)
    va, _, size = section(data, ".got")
    require(size == 8 and rip(data, syms["read_high"][0], b"\x8b\x05") == va+4,
            "lost GOT addend")
    for idx, row in enumerate([
        ".reloc _start+3,R_X86_64_GOTPCREL,value-4",
        ".reloc _start,R_X86_64_GOTPCREL,value-4; .reloc _start+1,R_X86_64_PC32,value-4",
        ".reloc _start,R_X86_64_GOTPCREL,value+0x100000000",
    ]):
        obj = assemble("bad-got", f"""
            .globl _start,value
            _start: .byte 0,0,0,0,0
            {row}
            .data
            value: .long 42
        """)
        reason = "out-of-section" if idx == 0 else "unrepresentable"
        run(ref, "-o", "failed", obj, failure=reason)
        require(not Path("failed").exists(), "rejected GOT use left an image")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    others = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        shared(ref, others)
        bindings(ref, others)
        compiler(ref, others, "gcc")
        if shutil.which("clang"):
            compiler(ref, others, "clang")
        scripted(ref, others)
        prefixed(ref, others)
        boundaries(ref)
    print("x86-64 PIC links, GOT readback, relaxation and damage checks passed")


if __name__ == "__main__":
    main()
