"""A weak __start_/__stop_ pair may name a table absent from this build."""

from pathlib import Path
import shutil
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_positions
from link_reference_tools import assemble, at, require, run, symbols


def absent_bytes(ref, path, args):
    data = path.read_bytes()
    names = symbols(path)
    addr = names["entries"][0]
    offset = at(data, addr)
    require(not {"extra", "__start_hooks", "__stop_hooks"}.intersection(names), names)
    require(struct.unpack_from("<QQIiQ", data, offset) == (0, 0, 17, -addr-20, 13), path)
    for field in (0, 8, 16, 20, 24):
        wrong = bytearray(data)
        wrong[offset+field] ^= 1
        Path("wrong-weak").write_bytes(wrong)
        run(ref, "--audit", "wrong-weak", *args, failure="observed bytes")
        stripped(ref, "wrong-weak", args, failure="observed bytes")

    # LLD can retain WEAK UND rows. Neither a definition nor a different
    # value or size can be certified just because all references use zero.
    for pos in symbol_positions(data, "__start_hooks"):
        require(data[pos+4] == 32 and not any(data[pos+6:pos+24]), path)
        for field, value in ((4, 16), (6, 1), (8, 1), (16, 1)):
            wrong = bytearray(data)
            wrong[pos+field] = value
            Path("wrong-weak").write_bytes(wrong)
            run(ref, "--audit", "wrong-weak", *args, failure="unexpected definition")


def compiled(ref, producers, hooks):
    for cc in ("gcc", "clang"):
        if not shutil.which(cc):
            continue
        obj = f"no-table-{cc}.o"
        run(cc, "-O1", "-ffreestanding", "-fno-pie", "-fno-stack-protector",
            "-fno-asynchronous-unwind-tables", "-c", "-x", "c", "-o", obj, "-", source="""
            extern const int __start_hooks[] __attribute__((weak));
            extern const int __stop_hooks[] __attribute__((weak));
            void _start(void) {
                const int *p = __start_hooks;
                int result = 42;
                if (p != __stop_hooks)
                    result = *p;
                __asm__ volatile("syscall" : : "a"(60), "D"(result) : "rcx", "r11", "memory");
                __builtin_unreachable();
            }
        """)
        for args, code in [([obj], 42), ([obj, hooks], 37)]:
            for _, path in images(ref, producers, f"weak-{cc}-{code}", args, code):
                stripped(ref, path, args)


def check_absent(ref, producers):
    start = assemble("no-hooks", """
        .global _start,entries
        .weak __start_hooks, __stop_hooks, __start_records, __stop_records
        _start:
            lea entries(%rip), %rsi
            mov (%rsi), %rdx
            mov $42, %edi
            cmp 8(%rsi), %rdx
            je finish
            mov (%rdx), %edi
        finish: mov $60, %eax
            syscall
        .data
        entries: .quad __start_hooks, __stop_hooks
        .long __start_hooks+17
        .long __stop_hooks-.
        .quad __start_hooks@SIZE+13
        .quad __start_records, __stop_records
    """)
    hooks = assemble("with-hooks", """
        .section hooks,"a",@progbits
        .global extra
        extra: .long 37
    """)
    empty = assemble("empty-hooks", """
        .section hooks,"a",@progbits
        .global table
        table:
    """)
    provider = assemble("override-hooks", """
        .section .rodata,"a",@progbits
        .global __start_hooks, __stop_hooks
        __start_hooks: .long 39
        __stop_hooks:
    """)
    run("ar", "rcsT", "maybe.a", hooks, provider)
    previous = None
    for case, args, code in [
        ("missing", [start], 42),
        ("present", [start, hooks], 37),
        ("empty", [start, empty], 42),
        ("dormant", [start, "maybe.a"], 42),
        ("forced", [start, "-u", "__start_hooks", "maybe.a"], 39),
        ("gc", ["--gc-sections", start], 42),
        ("retained", ["--gc-sections", start, hooks], 37),
        ("override", [start, provider], 39),
        ("partial", [start, "--defsym=__start_hooks=0"], 42),
    ]:
        outputs = images(ref, producers, "weak-hooks-"+case, args, code)
        for _, path in outputs:
            stripped(ref, path, args)
            names = symbols(path)
            require(not {"__start_records", "__stop_records"}.intersection(names), names)
            if case == "missing":
                absent_bytes(ref, path, args)
            elif case == "empty":
                first, last = names["__start_hooks"][0], names["__stop_hooks"][0]
                require(first == last == names["table"][0] and first != 0, names)
        current = outputs[0][1]
        if previous is not None:
            fixed = Path("fixed-weak-"+case)
            run(ref, "--repair", previous, "-o", fixed, *args)
            require(fixed.read_bytes() == current.read_bytes(), case)
        previous = current

    # Even a discarded use cannot turn a strong declaration into a weak one.
    strong = assemble("require-hooks", """
        .section .data.unused,"aw",@progbits
        .quad __start_hooks
    """)
    for args in ([start, "-u", "__stop_hooks"], ["--gc-sections", start, strong]):
        run(ref, "-o", "bad-weak", *args, failure="unresolved symbol")
        require(not Path("bad-weak").exists(), args)
    compiled(ref, producers, hooks)
    print("Absent weak section endpoints, archive overrides, GC and repairs passed")
