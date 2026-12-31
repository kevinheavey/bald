"""Link random inputs with each linker and check every file against `Meaning.Means`.

Objects, archive members and shared libraries define and use a few names: strong, weak, common, in COMDAT groups, hidden,
protected or thread-local. GNU ld, Bald and our linker get the same command. Each file must mean what the command says,
and Bald must link what our linker links. Differences in what the linkers accept are counted.
"""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile

from link_reference_tools import require
from system_link_meaning import parts

def gnu_fault(args, row, script=""):
    """GNU ld 2.42 is wrong in these cases."""
    # It leaves thread offsets for the loader in a static PIE that exports the variables. No loader runs, and the startup code
    # of glibc computes them before it knows the thread block, so such a program crashes.
    if "--no-dynamic-linker" in args and any(a.startswith(("--export-dynamic", "--dynamic-list")) for a in args) and row == "differs gnu: dynamic symbols":
        return True
    # With --gc-sections it drops a tentative definition that nothing in the link uses if a library has the name, too, even
    # one that other modules should find.
    if "--gc-sections" in args and row.startswith("unknown gnu: missing or ambiguous export"):
        return True
    # An alias with an offset has SHN_ABS, so the loader does not add the load address, and a word that names it has no
    # relocation (Bald's test `exports_of_moving_and_static_programs`). An alias of a hidden name can be a local symbol there.
    if any(a.startswith("moved=") for a in args) and re.match(
            "differs gnu: exports$|unknown gnu: (.*missing relocation for `moved'|invalid symbol hash table$)", row):
        return True
    # An indirect function that a library before the object also defines becomes an ordinary one, with the address of its resolver.
    # One that a version script hides can be a local row between the dynamic symbols.
    if re.match("unknown gnu: (different type or size of `n|(.*: )?invalid PLT entry$|invalid symbol hash table$)", row):
        return True
    # A call of a wrapped name that a version script lists goes to address zero.
    if {"--wrap", "--version-script"} <= set(args) and re.match("unknown gnu: (two addresses for .*0x0$|.* has to be kept, but is not in the file$)", row):
        return True
    # It keeps a PLT entry for `__tls_get_addr` that nothing uses. With `-z now`, the program does not start if no library has the name.
    if any((a, b) == ("-z", "now") for a, b in zip(args, args[1:])) and row == "differs gnu: dynamic symbols":
        return True
    # With `-u n --wrap n`, a shared object uses address zero for a missing `__wrap_n` in place of an import.
    if {"--wrap", "-u", "-shared"} <= set(args) and re.match("unknown gnu: .*reference to `__wrap_.*' differs$", row):
        return True
    # For a name that an option lets it leave undefined, it can compute an address that moves with the image.
    if "--unresolved-symbols=ignore-all" in args and re.match("(differs|unknown) gnu:", row):
        return True
    # With late binding, it can leave empty relocations in the table for the PLT. glibc does not start such a program:
    # "unexpected PLT reloc type 0x00".
    if "now" not in args and row == "differs gnu: written words":
        return True
    # A program at a fixed address exports an indirect function at its PLT entry, but reads the function's own address from its GOT.
    if row == "differs gnu: sections" and not {"-shared", "-pie"} & set(args) and ("-static" not in args or "--export-dynamic" in args):
        return True
    # Two names of one indirect function get different addresses there.
    if row == "differs gnu: exports" and not {"-shared", "-pie", "-static"} & set(args):
        return True
    # Bald keeps an --as-needed library for a name of `-u` on purpose, and the Lean linker, too.
    if {"--as-needed", "-u"} <= set(args) and row == "unknown gnu: different libraries":
        return True
    # It leaves the loader a distance of 64 bits to a name of a library. glibc does not start such a program: "unexpected reloc type 0x18".
    if "-shared" not in args and re.search(r"\(\.data\.far\) has to be kept", row):
        return True
    # It forgets the relocation of a word with `__ehdr_start` in a file that moves.
    if "pack-relative-relocs" in args and {"-shared", "-pie"} & set(args) and (
            re.search(r"\(\.data\.limit\) has to be kept", row) or "-T" in args and row == "differs gnu: sections"):
        return True
    # With --gc-sections it drops some sections of a name although a library wants the limits of all of them.
    if "--gc-sections" in args and row == "differs gnu: section ranges":
        return True
    # It leaves an empty `.eh_frame` in a segment without contents.
    if row == "unknown gnu: unmapped .eh_frame":
        return True
    if "-T" in args:
        # With a script of the command, it leaves the tables for stack traces one after another, without a program header. It can leave out `.eh_frame_hdr`, and
        # relocations of type 0, which do nothing, stay in its tables. A hidden name of the script becomes a local dynamic symbol. It asks for `__tls_get_addr`
        # although nothing calls it any more, and exports an indirect function as an ordinary one. If the script puts something between its tables of
        # relocations, DT_RELA and its relatives can lead to the wrong place.
        # In a program at a fixed address, an indirect function has two addresses, as without a script.
        if row in ("differs gnu: sections", "differs gnu: sections, startup relocations") and not {"-shared", "-pie"} & set(args):
            return True
        # That is so with `.rela.plt` in front.
        places = [script.find(name) for name in (".rela.plt :", ".rela.dyn :")]
        if (row == "differs gnu: sections" or re.search(r"^differs gnu: .*script \(section \.rela\.dyn ", row)) and 0 <= places[0] < places[1]:
            return True
        # If a script leaves nothing to load, its file has no program headers.
        if row == "unknown gnu: invalid ELF header":
            return True
        # With --gc-sections it keeps a tentative definition that nothing uses.
        if "--gc-sections" in args and re.search(r"script \(section \.bss at", row):
            return True
        kinds = {"stack traces", "unwinding", "written words", "hash tables", "dynamic symbols", "exports"}
        if row.startswith("differs gnu: ") and kinds & set(row.removeprefix("differs gnu: ").split(", ")) or re.match(
                "unknown gnu: (overlapping relocations|unmapped dynamic table|a relocation for a symbol that the file does not have)$", row):
            return True
    # It keeps a PLT entry that nothing uses, whose name nothing in the link defines.
    return row.startswith("unknown gnu: nothing provides `__tls_get_addr'")


KINDS = ["function", "data", "common", "comdat", "thread", "bss"]


def module(rng, unit, names):
    """Assembly for one file: definitions of some names and uses of others."""
    out = []
    defined = rng.sample(sorted(names), rng.randint(0, 2))
    for name in defined:
        kind = names[name]
        binding = ".weak" if rng.random() < 0.4 else ".globl"
        look = rng.choice(["", "", "", ".hidden", ".protected"])
        out.append(f"{binding} {name}")
        if look:
            out.append(f"{look} {name}")
        mark = rng.randrange(1, 100)
        if kind == "function":
            out.append(f".section .text.{name},\"ax\",@progbits\n.type {name},@function\n{name}: endbr64\nmov ${mark},%eax\nret\n.size {name},.-{name}")
        elif kind == "comdat":
            out.append(f".section .text.{name},\"axG\",@progbits,{name},comdat\n.type {name},@function\n{name}: endbr64\nmov ${mark},%eax\nret\n.size {name},.-{name}")
        elif kind == "indirect":
            # Two names, which have to compare equal.
            twin = name+"b"
            out.append(f"{binding} {twin}\n" + (f"{look} {twin}\n" if look else "") + f""".section .text.{name},"ax",@progbits
                .type {name},@gnu_indirect_function\n.type {twin},@gnu_indirect_function
                .Lown{name}: mov ${mark},%eax\nret
                {name}: {twin}: endbr64\nlea .Lown{name}(%rip),%rax\nret\n.size {name},.-{name}\n.size {twin},.-{twin}""")
        elif kind == "data":
            out.append(f".data\n.balign 8\n.type {name},@object\n.size {name},8\n{name}: .quad {mark}")
        elif kind == "bss":
            out.append(f".bss\n.balign 16\n.type {name},@object\n.size {name},16\n{name}: .zero 16")
        elif kind == "common":
            if binding == ".weak" or rng.random() < 0.3:
                out.append(f".data\n.balign 8\n.type {name},@object\n.size {name},8\n{name}: .quad {mark}")
            else:
                out.append(f".comm {name},{rng.choice([4, 8, 24])},{rng.choice([4, 8])}")
        else:
            out.append(f".section .tdata,\"awT\",@progbits\n.balign 4\n.type {name},@object\n.size {name},4\n{name}: .long {mark}")
    out.append(f".text\n.globl run{unit}\n.type run{unit},@function\nrun{unit}: endbr64\nsubq $8,%rsp")
    for name in rng.sample(sorted(names), rng.randint(0, min(3, len(names)))):
        kind = names[name]
        if name not in defined and rng.random() < 0.3:
            out.append(f".weak {name}")
        if kind == "indirect" and rng.random() < 0.5:
            name += "b"
        if kind == "thread":
            out.append(rng.choice([
                f"movq {name}@gottpoff(%rip),%rax\nmovl %fs:(%rax),%eax",
                f".byte 0x66\nleaq {name}@tlsgd(%rip),%rdi\n.value 0x6666\nrex64\ncall __tls_get_addr@PLT"]))
        elif kind in ("function", "comdat", "indirect"):
            out.append(rng.choice([f"call {name}@PLT", f"movq {name}@GOTPCREL(%rip),%rax", f"call *{name}@GOTPCREL(%rip)"]))
        else:
            out.append(f"movq {name}@GOTPCREL(%rip),%rax")
        if kind != "thread" and rng.random() < 0.4:
            out.append(f".section .data.rel,\"aw\"\n.balign 8\n.quad {name}+{0 if kind == "indirect" else rng.choice([0, 0, 4])}\n.text")
    if rng.random() < 0.1:
        out.append(".weak moved\n.section .data.rel,\"aw\"\n.balign 8\n.quad moved\n.text")
    out.append(f"addq $8,%rsp\nret\n.size run{unit},.-run{unit}\n.section .rodata.str1.1,\"aMS\",@progbits,1\n.string \"{rng.choice(['one', 'two', 'three'])}\"")
    out.append(".section .note.GNU-stack,\"\",@progbits")
    return "\n".join(out)+"\n"


# From this seed on, writable data also has distances to the names. The scenarios of smaller seeds stay as they were.
FAR = 1000000


# From this seed on, functions have unwind records instead.
UNWOUND = 2000000


def unwinding(seed, unit, text):
    """Give functions unwind records. Some name a personality routine, through a word that several files have, and an exception table."""
    rng = random.Random(f"{seed} {unit} unwinding")
    if seed < UNWOUND:
        return text
    extra = []

    def begin(match):
        if rng.random() < 0.2:
            return match[0]
        name = match[1]
        out = [f"{name}:", ".cfi_startproc"+rng.choice(["", "", " simple\n.cfi_def_cfa 7,8\n.cfi_offset 16,-8"])]
        if rng.random() < 0.4:
            which = rng.randint(0, 1)
            out.append(f".cfi_personality 0x9b,DW.ref.routine{which}")
            extra.append(f".hidden DW.ref.routine{which}\n.weak DW.ref.routine{which}\n.section .data.rel.local.DW.ref.routine{which},\"awG\",@progbits,"
                         f"DW.ref.routine{which},comdat\n.balign 8\n.type DW.ref.routine{which},@object\n.size DW.ref.routine{which},8\n"
                         f"DW.ref.routine{which}: .quad routine{which}\n.weak routine{which}\n.hidden routine{which}\n"
                         f".section .text.routine{which},\"axG\",@progbits,routine{which},comdat\n.type routine{which},@function\nroutine{which}: ret")
            if rng.random() < 0.7:
                out.append(f".cfi_lsda 0x1b,.Ltable{len(extra)}")
                extra.append(f".section .gcc_except_table,\"a\",@progbits\n.balign 4\n.Ltable{len(extra)}: .long {rng.getrandbits(31)}")
        if rng.random() < 0.2:
            out.append(".cfi_signal_frame")
        out.append("endbr64")
        if rng.random() < 0.5:
            out.append(f".cfi_def_cfa_offset {rng.choice([16, 24, 4096])}")
        ends.add(name)
        return "\n".join(out)

    ends = set()
    text = re.sub(r"^(\w+): endbr64$", begin, text, flags=re.M)
    text = re.sub(r"^\.size (\w+),\.-\1$", lambda m: ".cfi_endproc\n"*(m[1] in ends)+m[0], text, flags=re.M)
    return text+"\n".join(dict.fromkeys(extra))+"\n"


def distances(seed, unit, names):
    """Words with the distance from themselves to a variable or function, perhaps of a library or replaceable. The section has to
    be kept, so that the check looks at it, and the number at the start tells where it is."""
    rng = random.Random(f"{seed} {unit}")
    near = [name for name in sorted(names) if names[name] != "thread"]
    if not FAR <= seed < UNWOUND or not near or rng.random() < 0.4:
        return ""
    words = "".join(f"{rng.choice(['.long', '.quad'])} {rng.choice(near)}-.\n" for _ in range(rng.randint(1, 2)))
    return f".section .data.far,\"awR\"\n.balign 8\n.quad {rng.getrandbits(62)}\n{words}"


# From this seed on, files also have the kinds of sections that linkers treat in a special way.
VARIED = 3000000


def varied(seed, unit, names):
    """Tables between names of the linker, initializers with priorities, sections that describe others, constants to merge, words with
    the limits of the image, and notes outside memory."""
    rng = random.Random(f"{seed} {unit} varied")
    if seed < VARIED:
        return ""
    functions = [name for name in sorted(names) if names[name] in ("function", "comdat")]
    # Tells the checker where a section is.
    mark = lambda: f".quad {rng.getrandbits(62)}\n"
    out = []
    if rng.random() < 0.5:
        table = rng.choice(["probes", "hooks"])
        out.append(f".section {table},\"aw{rng.choice(['', '', 'R'])}\",@progbits\n.balign 8\n{mark()}" + f".quad run{unit}\n"*rng.randint(0, 2))
    if rng.random() < 0.5:
        table, look = rng.choice(["probes", "hooks"]), rng.choice([".weak", ".hidden", ".weak"])
        out.append(f"{look} __start_{table}, __stop_{table}\n.section .data.ends,\"awR\"\n.balign 8\n{mark()}.quad __start_{table}, __stop_{table}")
    for _ in range(rng.choice([0, 0, 1, 2])):
        kind, order = rng.choice(["init_array", "fini_array"]), rng.choice(["", ".5", ".00100", ".65535"])
        # The checker can only tell entries apart that differ.
        name = f"at{unit}_{len(out)}"
        out.append(f".text\n{name}: ret\n.section .{kind}{order},\"aw\",@{kind}\n.balign 8\n.quad {name}")
    if rng.random() < 0.3:
        out.append(f".section .text.own{unit},\"ax\",@progbits\nown{unit}: ret\n.section __patchable,\"awo\",@progbits,.text.own{unit}\n.balign 8\n"
                   f".quad own{unit}\n.section .data.rel,\"aw\"\n.balign 8\n" + f".quad own{unit}\n"*rng.randint(0, 1))
    if rng.random() < 0.4:
        out.append(f".section .rodata.cst8,\"aM\",@progbits,8\n.balign 8\n.Lc{unit}: .quad {rng.randint(1, 3)}, {rng.randint(1, 3)}\n"
                   f".section .data.rel,\"aw\"\n.balign 8\n.quad .Lc{unit}+{rng.choice([0, 8])}")
    if rng.random() < 0.4:
        word = rng.choice(["one", "tone", "stone", "two"])
        out.append(f".section .rodata.str1.1,\"aMS\",@progbits,1\n.Ls{unit}: .string \"{word}\"\n.section .data.rel,\"aw\"\n.balign 8\n"
                   f".quad .Ls{unit}+{rng.randint(0, 2)}")
    if rng.random() < 0.4:
        limit = rng.choice(["_end", "end", "_edata", "edata", "__bss_start", "etext", "_etext", "__ehdr_start", "__executable_start", "__etext",
                            "__init_array_start", "__init_array_end", "__fini_array_end", "_GLOBAL_OFFSET_TABLE_", "_DYNAMIC", "__dso_handle"])
        out.append(f".{rng.choice(['weak', 'weak', 'hidden'])} {limit}\n.section .data.limit,\"awR\"\n.balign 8\n{mark()}.quad {limit}")
    if functions and rng.random() < 0.3:
        out.append(f".section .note.stapsdt,\"\",@note\n.long 8,8,3\n.asciz \"stapsdt\"\n.quad {rng.choice(functions)}")
    rng.shuffle(out)
    return "\n".join(out)+"\n"


# From this seed on, a linker script places the sections.
PLACED = 5000000
# From this one on, it also has bytes of its own.
STORED = 6000000


def placed(seed, names, mode):
    """A linker script: the order of some sections, what joins them, names and gaps between them. The linker has to place the others itself."""
    rng = random.Random(f"{seed} script")
    maybe = lambda text, chance=0.5: text if rng.random() < chance else ""
    first = lambda *texts: rng.choice(texts)
    count = iter(range(100))
    mark = lambda chance=0.25: maybe(first(f"mark{next(count)} = .;", f"PROVIDE(mark{next(count)} = .);", f"HIDDEN(mark{next(count)} = .);", ". = ALIGN(16);", ". = . + 24;"), chance)
    some = sorted(names)
    # GNU ld fixes a PIE at such an address. A library can have one, too, and still move.
    moves = "-pie" in mode or "-shared" in mode
    base = rng.choice([0, 0, 0, 0x10000, 0x400000] if moves else [0x400000, 0x400000, 0x10000, 0x8000000])
    head = [f".hash : {{ *(.hash) }} .gnu.hash : {{ *(.gnu.hash) }}", ".dynsym : { *(.dynsym) }", ".dynstr : { *(.dynstr) }",
            ".rela.dyn : { *(.rela.init .rela.text .rela.data .rela.got .rela.bss .rela.dyn .rela.ifunc) }",
            ".rela.plt : { *(.rela.plt) PROVIDE_HIDDEN(__rela_iplt_start = .); *(.rela.iplt) PROVIDE_HIDDEN(__rela_iplt_end = .); }"]
    if rng.random() < 0.3:
        rng.shuffle(head)
    ends = "PROVIDE(__etext = .); PROVIDE(_etext = .); PROVIDE(etext = .);"
    code = [maybe(".plt : { *(.plt) *(.iplt) }"), maybe(".plt.got : { *(.plt.got) }"), maybe(".plt.sec : { *(.plt.sec) }")]
    pick = rng.choice(some)
    code.append(f".text {maybe(': ALIGN(64)', 0.2) or ':'} {{ {mark()} {maybe(f'*(.text.{pick})')} {first('*(.text .text.*)', '*(.text*)', '*(.text) *(SORT(.text.*))', '*(.text.*) *(.text)', '*(.text)')} {mark()} }} {maybe('=0x90909090', 0.3)} {maybe(ends)}")
    constants = [maybe(".rodata : { %s *(.rodata .rodata.*) %s }" % (mark(), mark())), maybe(".rodata.str : { *(.rodata.str*) }"),
                 maybe(".eh_frame_hdr : { *(.eh_frame_hdr) }"), maybe(".eh_frame : { KEEP(*(.eh_frame)) }", 0.7), maybe(".sframe : { *(.sframe) }"),
                 maybe(".gcc_except_table : { *(.gcc_except_table*) }")]
    if rng.random() < 0.3:
        rng.shuffle(constants)
    thread = [".tdata : { %s *(.tdata .tdata.*) }" % maybe("PROVIDE_HIDDEN(tls_start = .);", 0.3), ".tbss : { *(.tbss .tbss.*) *(.tcommon) }"]
    arrays = [".init_array : { %s KEEP(*(SORT_BY_INIT_PRIORITY(.init_array.*))) KEEP(*(.init_array)) %s }" % (maybe("PROVIDE_HIDDEN(__init_array_start = .);"), maybe("PROVIDE_HIDDEN(__init_array_end = .);")),
              ".fini_array : { KEEP(*(SORT(.fini_array.*))) KEEP(*(.fini_array)) }"]
    data = [maybe(".data.rel.ro : { *(.data.rel.ro .data.rel.ro.*) }"), ".dynamic : { *(.dynamic) }",
            first(".got : { *(.got) *(.igot) } .got.plt : { *(.got.plt) *(.igot.plt) }", ".got : { *(.got.plt) *(.igot.plt) *(.got) *(.igot) }"),
            f".data : {{ {mark()} {first('*(.data .data.*)', '*(.data) *(.data.*)', 'KEEP(*(.data.limit)) *(.data .data.*)', '*(.data)')} {mark()} }}"]
    kept = maybe(first("probes : { KEEP(*(probes)) }", "hooks : { __start_hooks = .; *(hooks) __stop_hooks = .; }", ".tables : { *(probes) *(hooks) }"), 0.3)
    end = f"{maybe('_edata = .; PROVIDE(edata = .);')} {maybe('__bss_start = .;')} .bss : {{ {mark()} *(.bss .bss.*) *(COMMON) {mark()} }} {maybe('_end = .; PROVIDE(end = .);')}"
    drop = maybe("/DISCARD/ : { *(.comment) *(.note.GNU-stack) %s }" % maybe("*(.note.stapsdt)"), 0.4)
    page = ". = ALIGN(CONSTANT(MAXPAGESIZE));"
    start = front = page
    if seed >= STORED:
        # Bytes from the script itself, other places for the data, and constants behind it.
        extra = random.Random(f"{seed} stored")
        for group in (constants, data):
            for i, line in enumerate(group):
                if line.startswith((".rodata :", ".data :")) and extra.random() < 0.5:
                    bytes_ = extra.choice(["BYTE(5);", "SHORT(0x1234);", "LONG(7);", "QUAD(9);", "QUAD(SIZEOF(.text));"])
                    group[i] = line.replace("{", "{ "+bytes_, 1) if extra.random() < 0.5 else line[:-1]+bytes_+" }"
        start = extra.choice([page, page, ". = DATA_SEGMENT_ALIGN(CONSTANT(MAXPAGESIZE), CONSTANT(COMMONPAGESIZE));", ""])
        front = extra.choice([page, page, ""])
        if extra.random() < 0.2:
            data += constants
            constants = []
    interp = "" if "-shared" in mode or "-static" in mode else ".interp : { *(.interp) }"
    return "\n".join(line for line in [
        maybe("ENTRY(_start)", 0.7), "SECTIONS {", f". = {base:#x} + SIZEOF_HEADERS;", interp, *head, front, *code, page, *constants, start,
        *thread, *arrays, *data, kept, end, drop, "}"] if line)+"\n"


def scenario(seed, folder, indirect=False):
    """The arguments for one random link, perhaps with indirect functions."""
    rng = random.Random(seed)
    names = {f"n{i}": rng.choice([*KINDS, "indirect"] if indirect else KINDS) for i in range(rng.randint(2, 5))}
    start = ".globl _start\n_start: endbr64\n"
    # Startup code finds the relocations of a static program at a fixed address by these names.
    ends = ".weak __rela_iplt_start,__rela_iplt_end\nmov $__rela_iplt_start,%edi\nmov $__rela_iplt_end,%esi\n"
    units = []

    def compile_(text):
        unit = len(units)
        (folder/f"u{unit}.s").write_text(text)
        # From this seed on, some files have a table for stack traces.
        traces = ["--gsframe"] if seed >= 4000000 and random.Random(f"{seed} {unit} traces").random() < 0.6 else []
        subprocess.run(["as", *traces, f"u{unit}.s", "-o", f"u{unit}.o"], cwd=folder, check=True)
        units.append(unit)
        return f"u{unit}.o"

    def made():
        return compile_(unwinding(seed, len(units), module(rng, len(units), names))+distances(seed, len(units), names)+varied(seed, len(units), names))

    inputs = [made() for _ in range(rng.randint(1, 2))]
    for i in range(rng.randint(0, 2)):
        members = [made() for _ in range(rng.randint(1, 3))]
        subprocess.run(["ar", "rcs", f"lib{i}.a", *members], cwd=folder, check=True)
        inputs.insert(rng.randint(0, len(inputs)), f"lib{i}.a")
    for i in range(rng.randint(0, 2)):
        parts = [made() for _ in range(rng.randint(1, 2))]
        p = subprocess.run(["ld.bfd", "-shared", "-soname", f"s{i}.so", *parts, "-o", f"s{i}.so"], cwd=folder, capture_output=True)
        if p.returncode == 0:
            inputs.insert(rng.randint(0, len(inputs)), f"s{i}.so")
    used = [f"run{u}" for u in units if rng.random() < 0.5]
    mode = rng.choice([["-shared"], ["-pie", "--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"], ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2"],
                       ["-static"], ["-static", "-pie", "--no-dynamic-linker"]])
    if mode[0] != "-shared":
        inputs.insert(0, compile_(start+(ends if mode == ["-static"] else "")+"".join(f".weak {name}\ncall {name}@PLT\n" if rng.random() < 0.3 else f"call {name}@PLT\n" for name in used)
                                  + "ret\n.section .note.GNU-stack,\"\",@progbits\n"))
    if "-static" in mode:
        inputs = [i for i in inputs if not i.endswith(".so")]
    if len(inputs) > 1 and rng.random() < 0.3:
        inputs = ["--start-group", *inputs, "--end-group"]
    more = [o for o in ("--gc-sections", "--eh-frame-hdr", "--as-needed", "--export-dynamic", "-Bsymbolic", "--build-id", "--hash-style=gnu")
            if rng.random() < 0.25]
    more += rng.choice([[], ["-z", "now"], ["-z", "norelro"], ["-z", "relro"]])
    if seed >= PLACED:
        (folder/"layout.ld").write_text(placed(seed, names, mode))
        more += ["-T", "layout.ld"]
    if rng.random() < 0.5:
        return [*mode, *more, *inputs]
    return [*mode, *more, *unusual(rng, names, folder, mode), *grouped(rng, inputs, folder)]


def unusual(rng, names, folder, mode):
    """Options that fewer commands use, some with one of the names."""
    name = rng.choice(sorted(names))
    (folder/"versions").write_text(rng.choice(["{ global: %s; run*; local: *; };\n", "V1 { global: %s; };\n", "{ local: %s; };\n"]) % name)
    (folder/"list").write_text("{ %s; };\n" % name)
    every = [["-z", "defs"], ["--allow-multiple-definition"], ["--unresolved-symbols=ignore-all"], ["-Bsymbolic-functions"], ["-u", name],
             ["--defsym", f"extra={name}"], ["--defsym", "n9=0x1234"], ["--defsym", "n8=0" if names[name] == "indirect" else f"moved={name}+4"], ["--exclude-libs", "ALL"], ["--version-script", "versions"],
             ["--dynamic-list", "list"], [f"--export-dynamic-symbol={name}"], ["-z", "nocopyreloc"], ["-rpath", "/a:/b"], ["--hash-style=both"],
             ["-e", "run0"], ["-z", "pack-relative-relocs"], ["--wrap", name], ["-z", "noexecstack"], ["-init", "run0"], ["-z", "nodelete"],
             ["--no-allow-shlib-undefined"], ["-z", "origin"], ["--gc-sections", "--gc-keep-exported"], ["-z", "separate-code"], ["-z", "unique"]]
    if mode[0] == "-shared":
        every += [["-soname", "own.so"], ["--no-undefined"], ["-z", "nodlopen"]]
    return [word for option in rng.sample(every, rng.randint(1, 3)) for word in option]


def grouped(rng, inputs, folder):
    """Some archives in full, or some files behind a script like libc.so."""
    if "--start-group" not in inputs and rng.random() < 0.3 and len(inputs) > 2:
        first = rng.randint(1, len(inputs)-1)
        last = rng.randint(first+1, len(inputs))
        (folder/"libscript.so").write_text(f"{rng.choice(['GROUP', 'INPUT'])} ( {' '.join(inputs[first:last])} )\n")
        inputs = [*inputs[:first], "libscript.so", *inputs[last:]]
        if rng.random() < 0.3:
            inputs = ["--start-group", *inputs, "--end-group"]
    if rng.random() < 0.2:
        inputs = [word for i in inputs for word in (["--whole-archive", i, "--no-whole-archive"] if i.endswith(".a") else [i])]
    return inputs


def altered(text):
    """Scripts that ask for something else: another address, order, gap, or value of a name."""
    lines = text.splitlines()
    out = {"address": re.sub(r"^\. = (0x[0-9a-f]+) ", lambda m: f". = {int(m[1], 16)+0x1000:#x} ", text, flags=re.M)}
    at = {name: next((i for i, line in enumerate(lines) if line.startswith(name+" :")), None) for name in (".dynamic", ".data", ".text")}
    if at[".dynamic"] is not None:
        swapped = list(lines)
        swapped[at[".dynamic"]], swapped[at[".data"]] = lines[at[".data"]], lines[at[".dynamic"]]
        out["order"] = "\n".join(swapped)+"\n"
    out["gap"] = text.replace(".text : {", ".text : { . = . + 64;").replace(".text : ALIGN(64) {", ".text : ALIGN(64) { . = . + 64;")
    return out


def filled(name, headers):
    """Whether `readelf -S` shows a section of this name with contents."""
    return re.search(rf"\] {re.escape(name)} +\S+ +[0-9a-f]+ [0-9a-f]+ 0*[1-9a-f]", headers)


def damaged(folder, link):
    """Files that do not fit `layout.ld`: links with another script, and changed copies of Bald's file."""
    text = (folder/"layout.ld").read_text()
    rows = [line.split("\t") for line in (folder/"bald.parts").read_text().splitlines()]
    size = lambda name: sum(int(r[3]) for r in rows if r[1] == name)
    others = {}
    if size(".data") and any(r[1].startswith(".data.") and int(r[3]) for r in rows):
        others["hole"] = text.replace("*(.data .data.*)", "*(.data) . = . + 4096; *(.data.*)")
    sections = subprocess.run(["readelf", "-lSW", "bald"], cwd=folder, text=True, capture_output=True).stdout
    # A section that the script does not name could also stand behind the start of the page.
    before = text[:text.find("\n.tdata :")]
    named = lambda text, names: any(f"\n{name} :" in text and filled(name, sections) for name in names)
    if named(text, (".tdata", ".init_array", ".fini_array", ".dynamic", ".got", ".data")) and named(before, (".rodata", ".rodata.str", ".eh_frame", ".eh_frame_hdr", ".sframe", ".gcc_except_table")):
        others["page"] = re.sub(r"^\. = (ALIGN\(CONSTANT\(MAXPAGESIZE\)\)|DATA_SEGMENT_ALIGN\(.*\));(?=\n\.tdata)", ". = ALIGN(16);", text, flags=re.M)
    for what, other in others.items():
        if other != text:
            (folder/"other.ld").write_text(other)
            if link(what).returncode == 0 and (folder/what).read_bytes() != (folder/"bald").read_bytes():
                yield what
    good = bytearray((folder/"bald").read_bytes())
    # Every segment can be written.
    out, first = bytearray(good), int.from_bytes(good[32:40], "little")
    for at in range(first, first+56*int.from_bytes(good[56:58], "little"), 56):
        if int.from_bytes(good[at:at+4], "little") == 1:
            out[at+4] |= 2
    pages = "ALIGN(CONSTANT(MAXPAGESIZE));\n.tdata" in text and size(".data.rel") and re.search(r"^   \d\d .* \.rodata\S* ", sections, re.M) and " .data " in sections
    if pages and not re.search(r"^   \d\d .* (\.data|\.dynamic) .*\.rodata", sections, re.M):
        (folder/"writable").write_bytes(out)
        yield "writable"
    # A segment on the page of the one before comes from another place in the file.
    heads = [(at, *(int.from_bytes(good[at+k:at+k+8], "little") for k in (8, 16, 40))) for at in range(first, first+56*int.from_bytes(good[56:58], "little"), 56)
             if int.from_bytes(good[at:at+4], "little") == 1]
    for (_, _, start, size), (at, offset, place, _) in zip(heads, heads[1:]):
        if (start+size-1)//4096 == place//4096 and offset >= 4096 or (start+size-1)//4096 == place//4096 and len(good) > offset+4096+size:
            out = bytearray(good)
            out[at+8:at+16] = (offset-4096 if offset >= 4096 else offset+4096).to_bytes(8, "little")
            (folder/"offset").write_bytes(out)
            yield "offset"
            break
    # Another number in front of the first section of the data.
    row = re.search(r"\] \.data +PROGBITS +(\S+) (\S+) (\S+)", sections)
    if row and re.search(r"^\.data : \{ (BYTE|SHORT|LONG|QUAD)", text, re.M) and "SIZEOF(" not in text:
        out = bytearray(good)
        out[int(row[2], 16)] ^= 1
        (folder/"bytes").write_bytes(out)
        yield "bytes"


def check(job):
    seed, tools, root = job
    folder = root/str(seed)
    folder.mkdir()
    args = scenario(seed, folder, indirect=True)
    accepted, errors = [], {}
    commands = {"gnu": [tools["gnu"]], "bald": [tools["bald"], "--flavor", "ld.bfd"], "own": [tools["own"]]}
    for label, command in commands.items():
        # With a script, the search for sections needs the linker's map.
        mapped = seed >= PLACED and label != "own"
        p = subprocess.run([*command, *args, "-o", label, *(["-Map", f"{label}.map"] if mapped else [])], cwd=folder, text=True, capture_output=True, timeout=60)
        if p.returncode == 0 and mapped:
            (folder/f"{label}.parts").write_text(parts((folder/f"{label}.map").read_text()))
        if p.returncode == 0:
            accepted.append(label)
        else:
            errors[label] = (p.stderr.strip() or "?").splitlines()[-1][:200]
    problems = []
    if "own" in accepted:
        files = [a for a in accepted]
        judge = lambda: subprocess.run([tools["checker"], *files, "--", *args], cwd=folder, text=True, capture_output=True, timeout=60)
        p = judge()
        # The checker does not search for a section that nothing uses, but a file can export its limits. The map has its place.
        unplaced = [label for label in files if label != "own" and seed < PLACED and f"differs {label}: exported limits" in p.stdout.splitlines()]
        for label in unplaced:
            subprocess.run([*commands[label], *args, "-o", label, "-Map", f"{label}.map"], cwd=folder, capture_output=True, check=True, timeout=60)
            (folder/f"{label}.parts").write_text(parts((folder/f"{label}.map").read_text()))
        p = judge() if unplaced else p
        rows = [] if p.returncode == 3 else p.stdout.splitlines()
        if p.returncode == 3:
            accepted, files = ["outside"], []
        # With another entry point, nobody applies the relocations of a static program.
        if "-e" in args:
            rows = [re.sub("^(unknown (\\w+): the program does not apply its relocations|differs (\\w+): startup relocations$)", lambda m: f"means {m[2] or m[3]}", row) for row in rows]
        # Without a script, our linker refuses a program whose relocations nothing applies. GNU ld and Bald collect the startup code if the script has no ENTRY.
        if "-T" in args and ("differs own: startup relocations" in rows or "--gc-sections" in args and "ENTRY" not in (folder/"layout.ld").read_text()):
            rows = [re.sub("^differs (\\w+): startup relocations$", r"means \1", row) for row in rows]
        # `--defsym extra=n` keeps an --as-needed library that defines `n` only in our linker.
        if "--as-needed" in args and any(a.startswith(("extra=", "moved=")) for a in args) and "own" in files:
            libraries = {label: subprocess.run(["readelf", "-dW", label], cwd=folder, text=True, capture_output=True).stdout.count("(NEEDED)") for label in files}
            for label in [label for label in files if libraries[label] != libraries["own"]]:
                rows = [row for row in rows if f" {label}: " not in row and not row.endswith(f" {label}")]
                files.remove(label)
        # Such a file is right, but the proof about the short description does not cover it.
        rows = [re.sub("^differs (\\w+): unusual .*", r"means \1", row) for row in rows]
        script = (folder/"layout.ld").read_text() if "-T" in args else ""
        # GNU ld chooses the addresses before its own tables have their last size, and some even vanish. That leaves a few bytes in front of the next section or name.
        gap = next((m for row in rows if (m := re.match(
            r"differs gnu: .*script \((?:section \S+ at \D*(\d+)\D*, from|\S+ is \(some (\d+)\), not \(some) (\d+)\)", row))), None)
        shrunk = "gnu" in files and gap and any(name in (".sframe", ".eh_frame") and int(at, 16)+int(size, 16) in range(int(gap[3]), int(gap[3])+8) for name, at, size in re.findall(
            r"\] (\S+) +\S+ +(\S+) \S+ (\S+)", subprocess.run(["readelf", "-SW", folder/"gnu"], text=True, capture_output=True).stdout))
        gone = next((m for row in rows if (m := re.match(r"differs gnu: .*script \(section \S+ at none, from \d+\)", row))), None)
        if "gnu" in files and (shrunk or gone or gap and 0 < abs(int(gap[1] or gap[2])-int(gap[3])) <= 64):
            rows = [row for row in rows if not row.startswith("differs gnu: ")]
            files.remove("gnu")
        if any(gnu_fault(args, row, script) for row in rows):
            rows = [row for row in rows if not gnu_fault(args, row, script)]
            files.remove("gnu")
            accepted.append("(gnu wrong)")
        problems += [row for row in rows if not row.startswith("means")] if len(rows) == len(files) else [p.stderr.strip()[:200]]
        if "bald" in errors and accepted != ["outside"]:
            problems.append(f"Bald refuses: {errors['bald']}")
        # The same file is no run of another script.
        if "-T" in args and "bald" in accepted and not problems and seed % 4 == 0:
            loaded = subprocess.run(["readelf", "-lSW", "bald"], cwd=folder, text=True, capture_output=True).stdout
            for what, text in altered((folder/"layout.ld").read_text()).items():
                needed = {"address": [], "order": [".dynamic", ".data"], "gap": [".text"]}[what]
                if "  LOAD  " in loaded and all(filled(name, loaded) for name in needed):
                    (folder/"other.ld").write_text(text)
                    p = subprocess.run([tools["checker"], "bald", "--", *[{"layout.ld": "other.ld"}.get(a, a) for a in args]], cwd=folder, text=True, capture_output=True, timeout=60)
                    if not re.search("^(differs bald: .*script|unknown bald: )", p.stdout):
                        problems.append(f"accepted with another {what}: {(p.stdout+p.stderr).strip()[:200]}")
        if seed >= STORED and "bald" in accepted and not problems:
            for name in damaged(folder, lambda out: subprocess.run([tools["bald"], "--flavor", "ld.bfd", *[{"layout.ld": "other.ld"}.get(a, a) for a in args], "-o", out, "-Map", f"{out}.map"],
                                                                   cwd=folder, text=True, capture_output=True, timeout=60)):
                (folder/f"{name}.parts").write_text(parts((folder/f"{name}.map").read_text()) if (folder/f"{name}.map").exists() else (folder/"bald.parts").read_text())
                p = subprocess.run([tools["checker"], name, "--", *args], cwd=folder, text=True, capture_output=True, timeout=60)
                accepted.append(name) if re.search(f"^(differs|unknown) {name}: ", p.stdout) else problems.append(f"accepts {name}: {(p.stdout+p.stderr).strip()[:200]}")
    elif errors["own"].endswith(": startup relocations") and not {"-shared", "-pie"} & set(args):
        pass  # Nothing calls the resolvers, neither a loader nor the program.
    elif "does not mean" in errors["own"] or "internal error" in errors["own"]:
        problems.append(errors["own"])
    shutil.rmtree(folder)
    return seed, args, "+".join(accepted) or "none", problems, errors


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("checker", type=Path, help="the compiled SystemLinkMeaningMain")
    parser.add_argument("--linker", type=Path, required=True, help="the compiled LinkReferenceLinker")
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--count", type=int, default=200)
    parser.add_argument("--verbose", action="store_true", help="also print why a linker refuses what another one links")
    args = parser.parse_args()
    tools = {"checker": args.checker.resolve(), "own": args.linker.resolve(), "bald": args.bald.resolve(), "gnu": shutil.which("ld.bfd")}
    totals, damage, bad = Counter(), Counter(), 0
    with tempfile.TemporaryDirectory() as root, ThreadPoolExecutor(os.cpu_count()) as pool:
        for seed, command, accepted, problems, errors in pool.map(check, [(s, tools, Path(root)) for s in range(args.seed, args.seed+args.count)]):
            for name in accepted.split("+"):
                damage[name] += name in ("hole", "page", "writable", "offset", "bytes")
            totals["+".join(name for name in accepted.split("+") if name not in damage or not damage[name])] += 1
            if problems or args.verbose and errors and accepted != "none":
                print(seed, " ".join(command), *problems, *(f"[{k}: {v}]" for k, v in errors.items()), sep="\n    ", flush=True)
            bad += bool(problems)
    print(dict(totals), "refused:", dict(+damage))
    require(not bad, f"{bad} problems")


if __name__ == "__main__":
    main()
