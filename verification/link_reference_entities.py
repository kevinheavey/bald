"""ELF merge entries with independent addresses inside one contribution."""

from pathlib import Path
import shutil
import struct

from link_reference_pooling import pooled
from link_reference_static import symbol_position
from link_reference_tools import assemble, at, execute, require, run, symbols


def implementations(ref, producers, name, args):
    yield ref, pooled(ref, "entries-"+name, args)
    for i, tool in enumerate(producers):
        path = Path(f"entries-{name}-{i}")
        mode = [] if tool == "ld.bfd" else ["--no-incremental"]
        run(tool, *mode, "-O1", "-static", "--build-id=none", "-o", path, *args)
        execute(path, 42)
        run(ref, "--audit", path, *args)
        run("strip", "--strip-all", "-o", "stripped-entries", path)
        run(ref, "--audit-stripped", "stripped-entries", *args)
        yield tool, path


def compiled(ref, producers, flag):
    # Absolute addresses can use section symbols with addends. In
    # position-independent code, RIP-relative fields use local labels.
    # Both files put the shared literal between different neighbours.
    for cc in ["gcc", "clang"]:
        if not shutil.which(cc):
            continue

        case = cc + flag

        def build(name, source):
            obj = f"entries-{case}-{name}.o"
            run(cc, "-O2", "-ffreestanding", flag, "-fno-asynchronous-unwind-tables",
                "-fno-stack-protector", "-c", "-x", "c", "-o", obj, "-", source=source)
            return obj

        start = build("start", """
            extern int first(void), second(void);
            int take(const char *x, const char *y, const char *z) {
                return (*x=='a'||*x=='c') && (*y=='b'||*y=='s') && (*z=='s'||*z=='d') ? 21 : 0;
            }
            void _start(void) {
                int code = first() + second();
                __asm__ volatile("syscall" : : "a"(60), "D"(code) : "rcx", "r11", "memory");
                __builtin_unreachable();
            }
        """)
        decl = "extern int take(const char*, const char*, const char*);"
        left = build("first", decl+'int first(void) { return take("a", "b", "shared"); }')
        right = build("second", decl+'int second(void) { return take("c", "shared", "d"); }')
        archive = f"entries-{case}.a"
        run("ar", "rcsT", archive, right)
        args = ["--gc-sections", start, left, archive]
        for _, path in implementations(ref, producers, case, args):
            require(path.read_bytes().count(b"shared\0") == 1, (path, "repeated literal"))


def typed_strings(ref):
    # Stripping temporary object names still leaves an anchor through
    # the PC-relative load. A regular local name must remain present.
    for label in [".Litem", "item"]:
        obj = assemble("typed-"+label, f"""
            .global _start
            _start: movzbl {label}(%rip),%edi; mov $60,%eax; syscall
            .section .rodata.str1.1,"aMS",@progbits,1
            .type {label},@object
            {label}: .asciz "*"
            .size {label},.-{label}
        """)
        path = pooled(ref, "typed-"+label, [obj])
        run("strip", "--discard-all", "-o", "no-locals", path)
        problem = None if label == ".Litem" else "ambiguous or missing item"
        run(ref, "--audit", "no-locals", obj, failure=problem)
        if label == ".Litem":
            blob = path.read_bytes()
            pos = symbol_position(blob, label)
            for field, message in [(4, "misplaced mergeable local"), (16, "binding, size or address")]:
                bad = bytearray(blob)
                bad[pos+field] ^= 1
                Path("bad-typed").write_bytes(bad)
                run(ref, "--audit", "bad-typed", obj, failure=message)
            # Without a row the actual bytes still have to match.
            bad = bytearray(Path("no-locals").read_bytes())
            bad[at(bad, symbols(path)[label][0])] ^= 1
            Path("bad-typed").write_bytes(bad)
            run(ref, "--audit", "bad-typed", obj, failure="observed bytes")


def words(ref, producers):
    # The low byte of 0x1700 is zero. Only a whole empty code unit can
    # terminate the string. Both labels with addends move onto aliases.
    obj = assemble("entry-words", """
        .globl _start, refs
        _start: lea refs(%rip),%rcx
                mov (%rcx),%rdx; mov (%rdx),%edi
                mov 16(%rcx),%rdx; add (%rdx),%edi
                mov .Lc3(%rip),%r10d; sub $0x11223344,%r10d; add %r10d,%edi
                mov $60,%eax; syscall
        .balign 8
        refs: .quad .Lc0, .Lc1, .Lc2, .Lc3, .Lc3+2
              .quad .Ls0, .Ls1, .Ls2, .Ls3, .Ls1+2
              .quad __ehdr_start
        .section .rodata.cst4,"aM",@progbits,4
        .balign 4
        .Lc0: .long 40
        .Lc1: .long 0x11223344
        .Lc2: .long 2
        .Lc3: .long 0x11223344
        .section .rodata.str2.2,"aMS",@progbits,2
        .balign 2
        .Ls0: .short 0x1700,0x2a,0
        .Ls1: .short 0x1700,0x2a,0
        .Ls2: .short 0
        .Ls3: .short 0x2a,0
    """)
    args = ["--gc-sections", obj]
    for tool, path in implementations(ref, producers, "words", args):
        blob = bytearray(path.read_bytes())
        names = symbols(path)
        pos = at(blob, names["refs"][0])
        a, b, c, d, interior, x, y, empty, tail, letter = struct.unpack_from("<10Q", blob, pos)
        header, = struct.unpack_from("<Q", blob, pos+80)
        require(header == names["__ehdr_start"][0] and at(blob, header) == 0, names)
        require(b == d and b+2 == interior and x == y and y+2 == letter, (tool, path))
        for addr, value in [(a, 40), (b, 0x11223344), (c, 2)]:
            require(struct.unpack_from("<I", blob, at(blob, addr))[0] == value, (path, addr))
        for addr, units in [(x, (0x1700, 0x2a, 0)), (empty, (0,)), (tail, (0x2a, 0))]:
            require(struct.unpack_from(f"<{len(units)}H", blob, at(blob, addr)) == units, (path, addr))
        if tool == ref:
            require(empty == x+4 and tail == x+2 and names[".Lc3"][0] == b and names[".Ls1"][0] == x,
                    (path, "shifted local labels"))
            damaged = blob.copy()
            damaged[symbol_position(blob, ".Ls1")+8] ^= 2
            Path("bad-entry").write_bytes(damaged)
            run(ref, "--check", "bad-entry", *args, failure="image does not satisfy")
            run(ref, "--audit", "bad-entry", *args, failure="merge entries")
        # Alter the second pointer, a constant, the high byte of a
        # character and a terminator. All have independent obligations.
        for index in [pos+8, pos+9*8, at(blob, b), at(blob, x)+1, at(blob, x)+4]:
            changed = blob.copy()
            changed[index] ^= 1
            Path("bad-entry").write_bytes(changed)
            for mode in ["--audit", "--audit-stripped"]:
                run(ref, mode, "bad-entry", *args, failure="merge entries")
            if tool == ref:
                run(ref, "--check", "bad-entry", *args, failure="image does not satisfy")


def zero_entries(ref, producers):
    # A fixed-width zero and an empty string can have the same bytes.
    # Bald interns them across the SHF_STRINGS boundary. The Lean
    # producer keeps the two classes separate.
    for width, op in [(1, "byte"), (2, "short"), (4, "long"), (8, "quad")]:
        obj = assemble(f"zero-entries-{width}", f"""
            .globl _start, refs
            _start: lea refs(%rip),%rdx
                    mov 16(%rdx),%rax; movzbl (%rax),%edi
                    mov (%rdx),%rax; add (%rax),%dil
                    mov 8(%rdx),%rax; add (%rax),%dil
                    mov $60,%eax; syscall
            .balign 8
            refs: .quad .Lzero,.Lempty,.Lanswer,.Lword
            .section .rodata.cst{width},"aM",@progbits,{width}
            .balign {width}
            .Lanswer: .{op} 42
            .Lzero: .{op} 0
            .section .rodata.str{width}.{width},"aMS",@progbits,{width}
            .balign {width}
            .Lword: .{op} 65,0
            .Lempty: .{op} 0
        """)
        for tool, path in implementations(ref, producers, f"zeros-{width}", [obj]):
            blob = bytearray(path.read_bytes())
            pos = at(blob, symbols(path)["refs"][0])
            zero, empty, answer, word = struct.unpack_from("<4Q", blob, pos)
            if tool != "ld.bfd":
                require((zero == empty) == (tool != ref), (path, zero, empty))
            for addr, value in [(zero, 0), (empty, 0), (answer, 42), (word, 65)]:
                off = at(blob, addr)
                require(int.from_bytes(blob[off:off+width], "little") == value, (path, addr))
            blob[at(blob, empty)+width-1] ^= 1
            Path("wrong-zero").write_bytes(blob)
            for mode in ["--audit", "--audit-stripped"]:
                run(ref, mode, "wrong-zero", obj, failure="merge entries")


def zero_limits(ref):
    # Force the overlap even without Bald. Keep the bytes, both names
    # and both pointers consistent. Changing SHF_STRINGS alone decides
    # whether all-zero subranges and nonzero prefixes are acceptable.
    for case, value, units, delta in [("whole", 0, "0", 0), ("tail", 0, "0,0", 4),
                                       ("prefix", 42, "42,0", 0)]:
        asm = f"""
            .globl _start, refs, value, units
            _start: lea refs(%rip),%rax; mov (%rax),%rcx; mov (%rcx),%edi
                    add ${42-value},%edi; mov $60,%eax; syscall
            .balign 8
            refs: .quad value, units
            .section .rodata.cst4,"aM",@progbits,4
            .balign 4
            value: .long {value}
            .section .rodata.str4.4,"aMS",@progbits,4
            .balign 4
            units: .long {units}
        """
        strings = assemble("limits", asm)
        fixed = assemble("fixed", asm.replace('"aMS"', '"aM"'))
        path = pooled(ref, "limits-"+case, [strings])
        names = symbols(path)
        blob = bytearray(path.read_bytes())
        base = names["units"][0]+delta
        pos = symbol_position(blob, "value")
        owner = symbol_position(blob, "units")
        blob[pos+6:pos+8] = blob[owner+6:owner+8]
        struct.pack_into("<Q", blob, pos+8, base)
        struct.pack_into("<Q", blob, at(blob, names["refs"][0]), base)
        Path("overlap").write_bytes(blob)
        reason = None if case == "whole" else "observed bytes"
        for mode in ["--audit", "--audit-stripped"]:
            run(ref, mode, "overlap", fixed)
            run(ref, mode, "overlap", strings, failure=reason)
        if case == "whole":
            # Both input sections still consist entirely of zeros.
            narrow = assemble("narrow", asm.replace('"aM",@progbits,4', '"aM",@progbits,2'))
            for mode in ["--audit", "--audit-stripped"]:
                run(ref, mode, "overlap", narrow, failure="observed bytes")


def relative(ref, producers):
    # The raw addend picks the entry, even though the CPU adds the four
    # bytes of the field. The code takes them off again.
    objects = [assemble(f"relative-{name}", f"""
        .global {name}
        {name}: .byte 0x48,0x8d,0x05
                .reloc .,R_X86_64_PC32,.rodata.str1.1+{pos}
                .long 0
                movzbl -4(%rax),%ecx
                {after}
                .byte 0x48,0x8d,0x05
                .reloc .,R_X86_64_PC32,.rodata.str1.1+{other}
                .long 0
                movzbl -4(%rax),%ecx
                {last}
        .section .rodata.str1.1,"aMS",@progbits,1
        .string {strings}
    """) for name, pos, other, strings, after, last in [
        ("_start", 0, 4, '"\\012ab", "shared"', "mov %ecx,%edi",
         "lea -83(%rdi,%rcx),%edi; call next; mov $60,%eax; syscall"),
        ("next", 1, 7, '"shared", " x"', "lea -104(%rdi,%rcx),%edi", "lea -32(%rdi,%rcx),%edi; ret"),
    ]]
    for _, path in implementations(ref, producers, "relative", objects):
        require(path.read_bytes().count(b"shared\0") == 1, (path, "repeated literal"))


def preserve(ref):
    # A public array and a local object spanning two units both need
    # stable relative offsets. A missing use leaves the last unit unanchored.
    for case, decl, refs in [
        ("global", ".global array", ".Lstart,.Lmiddle,.Llast"),
        ("spanning", ".type array,@object; .size array,8", ".Lstart,.Lmiddle,.Llast"),
        ("unreferenced", "", ".Lstart, .Lmiddle, .Lstart"),
    ]:
        obj = assemble("kept-"+case, f"""
            .global _start, ptrs
            _start: lea ptrs(%rip),%rax; mov (%rax),%rcx
                    mov (%rcx),%edi; add 4(%rcx),%edi
                    mov $60,%eax; syscall
            ptrs: .quad {refs}
            .section .rodata.cst4,"aM",@progbits,4
            .balign 4
            {decl}
            array:
            .Lstart: .long 40
            .Lmiddle: .long 2
            .Llast: .long 40
        """)
        path = pooled(ref, "kept-"+case, [obj])
        data = path.read_bytes()
        base = symbols(path)["array"][0]
        require(struct.unpack_from("<3I", data, at(data, base)) == (40, 2, 40), case)
        ptrs = at(data, symbols(path)["ptrs"][0])
        last = base if case == "unreferenced" else base+8
        require(struct.unpack_from("<3Q", data, ptrs) == (base, base+4, last), case)


def check_entities(ref, producers):
    for flag in ["-fno-pie", "-fPIE"]:
        compiled(ref, producers, flag)
    typed_strings(ref)
    words(ref, producers)
    zero_entries(ref, producers)
    zero_limits(ref)
    relative(ref, producers)
    preserve(ref)
    print("Independent merge entries, section offsets, shifted labels and wide strings passed")
