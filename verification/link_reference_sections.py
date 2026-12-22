"""Static x86-64 C section ranges, GC edges and producer-specific placement."""

from pathlib import Path
import shutil
import struct

from link_reference_pooling import pooled
from link_reference_sharing import section_row
from link_reference_static import images, symbol_position
from link_reference_tools import assemble, at, require, run, symbols


def stripped(ref, path, inputs, failure=None):
    run("strip", "--strip-all", "-o", "without-ranges", path)
    run(ref, "--audit-stripped", "without-ranges", *inputs, failure=failure)


def bounds(path, hidden=False):
    name = symbols(path)
    base = name["first"][0]
    require(name["second"][0] == base+8, (path, name))
    data = path.read_bytes()
    for symbol, address, visibility in [
        ("__start_hooks", base, 2 if hidden else 3),
        ("__stop_hooks", base+12, 3),
    ]:
        pos = symbol_position(data, symbol)
        require(data[pos+5] == visibility and name[symbol][0] == address, (path, symbol, name))


def damage(ref, path, inputs):
    data = bytearray(path.read_bytes())
    name = symbols(path)
    boundary = symbol_position(data, "__stop_hooks")
    row = section_row(data, "first")
    body = at(data, name["second"][0])
    pointer = at(data, name["pointers"][0])
    # Deliberately give the boundary an existing but unrelated section.
    text = symbol_position(data, "_start")
    wrong = data.copy()
    wrong[boundary+6:boundary+8] = data[text+6:text+8]
    Path("bad-range").write_bytes(wrong)
    run(ref, "--audit", "bad-range", *inputs, failure="wrong section for boundary")
    for pos, reason in [
        (boundary+8, "stale linker-defined symbol"),
        (boundary+5, "stale linker-defined symbol"),
        (row+32, "invalid named section extent"),
        (row+24, "invalid named section extent"),
        (body, "observed bytes"),
        (pointer, "observed bytes"),
    ]:
        wrong = data.copy()
        wrong[pos] ^= 1
        Path("bad-range").write_bytes(wrong)
        run(ref, "--audit", "bad-range", *inputs, failure=reason)
        if pos in (body, pointer):
            run(ref, "--audit-stripped", "bad-range", *inputs, failure="observed bytes")
        if name["__stop_hooks"][1] == "A":
            run(ref, "--check", "bad-range", *inputs, failure="image does not satisfy")


def tables(ref, producers, a, b):
    use = """
        .global _start, pointers
        _start: lea __start_hooks(%rip),%r8
                lea __stop_hooks(%rip),%r9
                mov (%r8),%edi; add -4(%r9),%edi
                mov $60,%eax; syscall
        pointers: .quad __start_hooks, __stop_hooks
    """
    for case, decl in [
        ("plain", ""),
        ("hidden", ".hidden __start_hooks"),
        ("weak", ".weak __start_hooks, __stop_hooks"),
    ]:
        entry = assemble("range-"+case, decl+"\n"+use)
        args = ["--gc-sections", entry, a, b]
        for tool, path in images(ref, producers, "range-"+case, args, 42):
            bounds(path, hidden=case == "hidden")
            stripped(ref, path, args)
            if case == "plain":
                damage(ref, path, args)
            if tool == ref:
                pos = symbol_position(path.read_bytes(), "__start_hooks")
                require(struct.unpack_from("<H", path.read_bytes(), pos+6)[0] == 0xfff1, path)

    # A lone live reference reaches an anonymous pointer table, which
    # in turn reaches every input in the second group.
    chain = assemble("range-chain", """
        .global _start
        _start: lea __start_routes(%rip),%rax
                mov (%rax),%rcx; mov 8(%rax),%rdx
                mov (%rcx),%edi; add -4(%rdx),%edi
                mov $60,%eax; syscall
        .section routes,"a",@progbits
        .balign 8
        .quad __start_hooks, __stop_hooks
    """)
    unused = assemble("range-unused", """
        .section hooks,"a",@progbits
        .global spare_hook
        spare_hook: .long 777
    """)
    run("ar", "rcsT", "range-extra.a", unused)
    inputs = ["--gc-sections", chain, a, b, "range-extra.a"]
    for _, path in images(ref, producers, "range-chain", inputs, 42):
        bounds(path)
        stripped(ref, path, inputs)
        require("spare_hook" not in symbols(path) and "__stop_routes" not in symbols(path), path)

    # A command-line demand is itself a GC root. With no live pointer
    # the stripped audit has no basis for guessing the group's location.
    dead = assemble("range-dead", """
        .global _start
        _start: mov $60,%eax; mov $42,%edi; syscall
        .section .text.dead,"ax",@progbits
        .quad __start_hooks, __stop_hooks
    """)
    inputs = ["--gc-sections", dead, a, b]
    for _, path in images(ref, producers, "range-dead", inputs, 42):
        require({"__start_hooks", "__stop_hooks", "first", "second"}.isdisjoint(symbols(path)), path)
        stripped(ref, path, inputs)
    args = ["-u", "__start_hooks", *inputs]
    [(_, path)] = images(ref, [], "range-forced", args, 42)
    names = symbols(path)
    require("__stop_hooks" not in names and names["__start_hooks"][0] == names["first"][0]
            and names["second"][0] == names["first"][0]+8, names)
    stripped(ref, path, args, failure="no reachable section boundary")
    return assemble("range-script", use)


def reachability(ref, producers, a, b):
    mixed = assemble("range-permissions", """
        .global _start
        _start: lea __start_zeroes(%rip),%rsi
                lea __stop_zeroes(%rip),%rdx
                mov (%rsi),%edi; add -4(%rdx),%edi
                lea __start_numbers(%rip),%rcx
                add (%rcx),%edi
                call __start_addtwo
                mov $60,%eax; syscall
        .section zeroes,"aw",@nobits
        .balign 8
        .skip 16
        .section numbers,"aw",@progbits
        .long 40
        .section addtwo,"ax",@progbits
        add $2,%edi; ret
    """)
    cycle = assemble("range-cycle", """
        .global _start
        _start: lea __start_first(%rip),%rax
                mov (%rax),%rsi; mov 8(%rsi),%edi
                mov $60,%eax; syscall
        .section first,"a",@progbits
        .quad __start_second
        .section second,"a",@progbits
        .quad __start_first
        .long 42
        .section orphan,"a",@progbits
        .quad __start_other
        .section other,"a",@progbits
        .quad __start_orphan
    """)
    sizes = assemble("range-sizes", """
        .global _start
        _start: lea __stop_hooks(%rip),%rax
                mov -4(%rax),%edi; add $40,%edi
                mov $60,%eax; syscall
                .long __start_hooks@SIZE
                .quad __stop_hooks@SIZE
    """)
    none = assemble("range-none", """
        .global _start
        _start: mov $42,%edi; mov $60,%eax; syscall
        .reloc _start, R_X86_64_NONE, __start_hooks
    """)
    for kind, objects in [
        ("mixed", [mixed]), ("cycle", [cycle]), ("sizes", [sizes, a, b]), ("none", [none, a, b]),
    ]:
        args = ["--gc-sections", *objects]
        for _, path in images(ref, producers, "range-"+kind, args, 42):
            names = symbols(path)
            if kind == "mixed":
                require(names["__stop_zeroes"][0]-names["__start_zeroes"][0] == 16, names)
            if kind == "cycle":
                require({"__start_orphan", "__start_other"}.isdisjoint(names), names)
            if kind == "sizes":
                bounds(path)
            # A NONE use retains the group but gives no address hint.
            if kind == "none":
                require(names["__start_hooks"][0]+8 == names["second"][0], names)
            stripped(ref, path, args, failure="no reachable section boundary" if kind == "none" else None)


def precedence(ref, producers, use, a, b):
    entry = assemble("range-user", """
        .global _start
        _start: mov $__start_hooks,%edi
                lea __stop_hooks(%rip),%rax
                mov $60,%eax; syscall
    """)
    supplied = assemble("range-override", ".global __start_hooks; __start_hooks=123")
    run("ar", "rcsT", "range-override.a", supplied)
    for case, provider in [
        ("regular", supplied),
        ("archive", "range-override.a"),
        ("assigned", "--defsym=__start_hooks=123"),
    ]:
        args = ["--gc-sections", entry, a, b, provider]
        for _, path in images(ref, producers, "range-"+case, args, 123):
            names = symbols(path)
            require(names["__start_hooks"] == (123, "A") and
                    names["__stop_hooks"][0] == names["second"][0]+4, names)
            stripped(ref, path, args)
    # An archive entry with the right section name but no matching
    # definition cannot satisfy the request or cause extraction.
    run("ar", "rcsT", "range-lazy.a", a, b)
    run(ref, "-o", "rejected", entry, "range-lazy.a", failure="unresolved symbol")
    args = [use, "--whole-archive", "range-lazy.a"]
    [(_, path)] = images(ref, [], "range-whole", args, 42)
    bounds(path)


def scripts(ref, use, a, b):
    script = """SECTIONS {
        . = 0x420000;
        .text : { *(.text) }
        . = 0x530000;
        hooks : { *(hooks) }
    }"""
    Path("range.ld").write_text(script)
    args = ["-T", "range.ld", "--gc-sections", use, a, b]
    [(_, path)] = images(ref, [], "range-script", args, 42)
    bounds(path)
    stripped(ref, path, args)
    require(symbols(path)["__start_hooks"][0] == 0x530000, path)
    Path("range.ld").write_text(script.replace("hooks :", "renamed :"))
    run(ref, "-o", "rejected", *args, failure="require one matching output section")
    punctuated = assemble("range-not-id", """
        .global _start
        _start: .quad __start_7hooks
        .section 7hooks,"a",@progbits
        .long 7
    """)
    # This section can be linked, but its name is not a C identifier.
    run(ref, "-o", "rejected", punctuated, failure="unresolved symbol")
    require(not Path("rejected").exists(), "a failed range left an image")


def pooled_tables(ref, a, b):
    entry = assemble("range-pool", """
        .global _start
        _start: lea __ehdr_start(%rip),%rax
                lea __start_hooks(%rip),%rcx
                lea __stop_hooks(%rip),%rdx
                mov (%rcx),%edi; add -4(%rdx),%edi
                mov one(%rip),%esi; sub two(%rip),%esi; add %esi,%edi
                mov $60,%eax; syscall
    """)
    copies = [assemble("range-"+label, f"""
        .section .rodata.cst4,"aM",@progbits,4
        .balign 4
        .global {label}
        {label}: .long 8
    """) for label in ["one", "two"]]
    args = ["--gc-sections", entry, *copies, a, b]
    path = pooled(ref, "range", args)
    bounds(path)
    names = symbols(path)
    require(names["one"] == names["two"] and "__ehdr_start" in names, names)


def compiled(ref, producers):
    for cc in ["gcc", "clang"]:
        if not shutil.which(cc):
            continue
        def compile_source(name, text):
            obj = f"range-{cc}-{name}.o"
            run(cc, "-O1", "-ffreestanding", "-fno-pie", "-fno-stack-protector",
                "-fno-asynchronous-unwind-tables", "-c", "-x", "c", "-o", obj, "-", source=text)
            return obj

        start = compile_source("start", """
            extern const unsigned __start_Table_1[], __stop_Table_1[];
            void _start(void) {
                unsigned sum = 0;
                for (const unsigned *p = __start_Table_1; p != __stop_Table_1; ++p)
                    sum += *p;
                __asm__ volatile("syscall" : : "a"(60), "D"(sum) : "rcx", "r11", "memory");
                __builtin_unreachable();
            }
        """)
        entries = [compile_source(name, f"""
            __attribute__((section("Table_1"), used)) const unsigned {name} = {number};
        """) for name, number in [("left", 40), ("right", 2), ("spare", 99)]]
        archive = f"range-{cc}.a"
        run("ar", "rcsT", archive, *entries[1:])
        inputs = ["--gc-sections", "-u", "right", start, entries[0], archive]
        for _, path in images(ref, producers, "range-"+cc, inputs, 42):
            names = symbols(path)
            require(names["__stop_Table_1"][0]-names["__start_Table_1"][0] == 8 and
                    "spare" not in names, names)
            stripped(ref, path, inputs)


def check_sections(ref, producers):
    a, b = [assemble("range-"+name, f"""
        .section hooks,"a",@progbits
        .balign {align}
        .global {name}
        {name}: .long {number}
    """) for name, number, align in [("first", 40, 4), ("second", 2, 8)]]
    use = tables(ref, producers, a, b)
    reachability(ref, producers, a, b)
    precedence(ref, producers, use, a, b)
    scripts(ref, use, a, b)
    pooled_tables(ref, a, b)
    compiled(ref, producers)
    print("Static ELF section ranges: checked GC, archives, scripts, pooling and C tables")
