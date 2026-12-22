"""Static x86-64 preinitialization, constructor and destructor arrays."""

from pathlib import Path
import shutil
import struct

from link_reference_sections import stripped
from link_reference_static import images, symbol_position
from link_reference_tools import named_sections, assemble, at, require, run, symbols


def header(data, kind):
    start, = struct.unpack_from("<Q", data, 40)
    count, = struct.unpack_from("<H", data, 60)
    rows = [start+64*i for i in range(1, count)]
    [row] = [p for p in rows if struct.unpack_from("<I", data, p+4)[0] == kind]
    return row


def hidden(data):
    """Info, visibility and section of a boundary symbol. The output stage makes
    hidden names local. It has work to do for compiled objects, with a .comment."""
    return (0 if any(named_sections(data, ".comment")) else 16), 2, 0xfff1


def contents(path, family, kind, functions, reference):
    data = path.read_bytes()
    names = symbols(path)
    row = header(data, kind)
    flags, addr, offset, size, _, _, alignment, stride = struct.unpack_from("<4Q2I2Q", data, row+8)
    require(flags & 7 == 3 and alignment == 8 and addr % 8 == 0 and stride == 8, (path, row))
    require(size == len(functions)*8 and offset == at(data, addr), (path, row, size))
    expected = tuple(names[name][0] for name in functions)
    require(struct.unpack_from(f"<{len(functions)}Q", data, offset) == expected, (path, functions))
    for suffix, value in [("start", addr), ("end", addr+size)]:
        name = f"__{family}_array_{suffix}"
        require(names[name][0] == value, (path, name))
        if reference:
            pos = symbol_position(data, name)
            require(struct.unpack_from("<BBH", data, pos+4) == hidden(data), name)


def damaged(ref, inputs, path):
    data = path.read_bytes()
    row = header(data, 14)
    ptr = at(data, symbols(path)["__init_array_start"][0])
    marker = symbol_position(data, "__init_array_end")
    # Changing a header or symbol must fail even when execution would
    # be unchanged. An exchanged pair of callbacks changes execution.
    for pos, reason in [
        (row+4, "invalid named section extent"), (row+32, "invalid named section extent"),
        (row+56, "function pointer array header"), (marker+5, "stale linker-defined symbol"),
        (marker+8, "stale linker-defined symbol"), (ptr, "observed bytes"),
    ]:
        bad = bytearray(data)
        if pos == ptr:
            bad[ptr:ptr+16] = data[ptr+8:ptr+16] + data[ptr:ptr+8]
        else:
            bad[pos] ^= 1
        Path("bad-array").write_bytes(bad)
        # The layout check or the comparison of the metadata sees the rest first.
        run(ref, "--check", "bad-array", *inputs, failure="does not satisfy" if pos == ptr else "the reference ")
        run(ref, "--audit", "bad-array", *inputs, failure=reason)
        if pos == ptr:
            run(ref, "--audit-stripped", "bad-array", *inputs, failure="observed bytes")


def compiled(ref, producers, cc):
    def compile_c(name, source):
        obj = f"arrays-{cc}-{name}.o"
        run(cc, "-x", "c", "-c", "-O2", "-ffreestanding", "-fno-pie", "-fno-stack-protector",
            "-fno-asynchronous-unwind-tables", "-ffunction-sections", "-fdata-sections",
            "-o", obj, "-", source=source)
        return obj

    startup = """
        typedef void (*Fn)(void);
        extern Fn __preinit_array_start[], __preinit_array_end[];
        extern Fn __init_array_start[], __init_array_end[];
        extern Fn __fini_array_start[], __fini_array_end[];
        extern volatile int result;
        #ifdef WITH_PREINIT
        static void first(void) { result = 1; }
        __attribute__((section(".preinit_array"),used)) static Fn pre = first;
        #endif
        __attribute__((force_align_arg_pointer,noreturn))
        void _start(void) {
            for (Fn *p = __preinit_array_start; p < __preinit_array_end; ++p) (*p)();
            for (Fn *p = __init_array_start; p < __init_array_end; ++p) (*p)();
            for (Fn *p = __fini_array_end; p > __fini_array_start; ) (*--p)();
            __asm__ volatile("syscall" : : "a"(60), "D"(result) : "rcx","r11","memory");
            __builtin_unreachable();
        }
    """
    start = compile_c("start", "#define WITH_PREINIT\n" + startup)
    # Clang writes .init_array.102 and GCC writes .init_array.00102.
    # Lexical order would put Clang's priority 1000 ahead of 102.
    callbacks = compile_c("callbacks", """
        volatile int result;
        __attribute__((constructor)) static void last(void) { result += 1; }
        __attribute__((constructor(1000))) static void scale(void) { result *= 5; }
        __attribute__((constructor(102))) static void early(void) { result += 6; }
        __attribute__((destructor(200))) static void finish(void) { result += 24; }
        __attribute__((destructor)) static void halve(void) { result /= 2; }
    """)
    unused = compile_c("unused", """
        extern volatile int result;
        void never_needed(void) {}
        __attribute__((constructor)) static void unused(void) { result = -1; }
    """)
    archive = f"arrays-{cc}.a"
    run("ar", "rcsT", archive, unused, callbacks)
    inputs = ["--gc-sections", start, archive]
    for tool, path in images(ref, producers, f"arrays-{cc}", inputs, 42):
        stripped(ref, path, inputs)
        contents(path, "preinit", 16, ["first"], tool == ref)
        contents(path, "init", 14, ["early", "scale", "last"], tool == ref)
        contents(path, "fini", 15, ["finish", "halve"], tool == ref)
        require("never_needed" not in symbols(path), (path, "extracted dormant member"))
        if tool == ref:
            damaged(ref, inputs, path)

    from link_reference_script_arrays import compiled_arrays
    compiled_arrays(ref, producers, cc, inputs)

    # The same startup loops must work when some or all families
    # are empty. Their declarations cannot pull a dormant callback.
    loops = compile_c("loops", startup)
    for present in [False, True]:
        case = f"arrays-{cc}-init-{int(present)}"
        body = "volatile int result = 42;"
        if present:
            body = """
                volatile int result = 41;
                __attribute__((constructor)) static void increment(void) { ++result; }
            """
        inputs = ["--gc-sections", loops, compile_c(f"init-{int(present)}", body), archive]
        for tool, path in images(ref, producers, case, inputs, 42):
            stripped(ref, path, inputs)
            names = symbols(path)
            require("never_needed" not in names and "last" not in names, path)
            for family in ["preinit", "init", "fini"]:
                if present and family == "init":
                    contents(path, family, 14, ["increment"], tool == ref)
                else:
                    empty_range(path, names, family, tool == ref)


def empty_range(path, names, family, reference):
    start = f"__{family}_array_start"
    end = f"__{family}_array_end"
    addr = names[start][0]
    require(addr and names[end][0] == addr, (path, family, names))
    if reference:
        data = path.read_bytes()
        for name in [start, end]:
            pos = symbol_position(data, name)
            require(struct.unpack_from("<BBH", data, pos+4) == hidden(data), name)
    return addr


def empty_arrays(ref, producers):
    # No writable load in GNU ld's output. Vary the end of read-only data.
    for length in [0, 3, 8]:
        case = f"empty-arrays-{length}"
        obj = assemble(case, """
            .global _start, endpoints
            .weak __init_array_end
            _start: lea endpoints(%rip),%rsi
                    mov $42,%edi
                    mov $60,%eax
                    syscall
            .balign 8
            endpoints:
                .quad __preinit_array_start, __preinit_array_end
                .quad __init_array_start, __init_array_end
                .quad __fini_array_start, __fini_array_end
        """ + (f"""
                .quad payload
            .section .rodata
            .global payload
            payload: .fill {length},1,1
        """ if length else ""))
        for tool, path in images(ref, producers, case, [obj], 42):
            stripped(ref, path, [obj])
            data = path.read_bytes()
            names = symbols(path)
            offset = at(data, names["endpoints"][0])
            for i, family in enumerate(["preinit", "init", "fini"]):
                addr = empty_range(path, names, family, tool == ref)
                require(struct.unpack_from("<QQ", data, offset+16*i) == (addr, addr), path)
            # Changing a single relocated endpoint must fail even if
            # symbol metadata still looks consistent.
            bad = bytearray(data)
            bad[offset+24] ^= 8
            Path("stale-empty").write_bytes(bad)
            reason = "stale linker-defined symbol" if tool == "ld.bfd" else "observed bytes"
            run(ref, "--audit", "stale-empty", obj, failure=reason)
            stripped(ref, "stale-empty", [obj], "observed bytes")
            if tool != ref:
                continue
            run(ref, "--check", "stale-empty", obj, failure="image does not satisfy")
            if not length:
                # Both words agree with the writable-data convention,
                # but other families still use the executable address.
                pos = symbol_position(data, "__init_array_start")
                end = symbol_position(data, "__init_array_end")
                mixed = bytearray(data)
                addr = names["__init_array_start"][0] + 4096
                for slot in [pos+8, end+8, offset+16, offset+24]:
                    struct.pack_into("<Q", mixed, slot, addr)
                Path("mixed-empty").write_bytes(mixed)
                run(ref, "--audit", "mixed-empty", obj, failure="stale linker-defined symbol")
                stripped(ref, "mixed-empty", [obj], "observed bytes")


def retained(ref, producers):
    plain = assemble("array-entry", """
        .globl _start
        _start: mov $60,%eax; mov $42,%edi; syscall
    """)
    parts = []
    # The arrays themselves are roots, without an incoming reference.
    for name, order in [("one", ".00200"), ("two", ".00200"), ("three", ".500")]:
        parts.append(assemble("array-"+name, f"""
            .section .text.{name},"ax",@progbits
            .global {name}
            {name}: ret
            .section .init_array{order},"aw",@init_array
            .balign 8
            .quad {name}
        """))
    inputs = ["--gc-sections", plain, *parts]
    for _, path in images(ref, producers, "array-root", inputs, 42):
        data = path.read_bytes()
        row = header(data, 14)
        offset, size = struct.unpack_from("<QQ", data, row+24)
        names = symbols(path)
        require(size == 24 and struct.unpack_from("<3Q", data, offset) ==
                tuple(names[n][0] for n in ["one", "two", "three"]), path)
        require("__init_array_start" not in names, path)
        stripped(ref, path, inputs, "cannot locate")
    original = Path(parts[0]).read_bytes()
    row = header(original, 14)
    for pos, value, reason in [(4, 15, "expected ordinary"), (8, 2, "expected ordinary"),
                               (32, 7, "unsupported allocated"), (48, 16, "unsupported allocated"),
                               (56, 4, "unsupported allocated")]:
        bad = bytearray(original)
        bad[row+pos] = value
        Path("bad-array.o").write_bytes(bad)
        run(ref, "-o", "rejected-array", plain, "bad-array.o", failure=reason)
    for suffix in ["65536", "abc", ""]:
        obj = assemble("array-invalid", f'.section .init_array.{suffix},"aw",@init_array; .quad _start')
        run(ref, "-o", "rejected-array", plain, obj, failure="expected ordinary")
    require(not Path("rejected-array").exists(), "invalid array left an executable")


def check_arrays(ref, producers):
    for cc in ["gcc", "clang"]:
        if cc == "gcc" or shutil.which(cc):
            compiled(ref, producers, cc)
    empty_arrays(ref, producers)
    retained(ref, producers)
    from link_reference_script_arrays import priorities
    priorities(ref, producers)
    from link_reference_legacy import check_legacy
    check_legacy(ref, producers)
    print("Static ELF function pointer arrays, priority order, GC and boundary checks passed")
