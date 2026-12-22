"""Follow constructor calls and writes through the raw PIE entry and exit."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_chain import PIE, check
from link_dynamic_code import build
from link_dynamic_objects import compile_c
from link_dynamic_scope import execute
from link_reference_tools import assemble, rela_entries, require, run


START = """
.text
.globl _start
_start:
    call answer@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
"""

# A raw PIE has no __libc_start_main. Only pre runs in this executable,
# and a direct exit syscall does not invoke the finalizers.
ROOT = START + """
pre:
    sub $8,%rsp
    call seed@PLT
    add $8,%rsp
    ret
unused:
    ud2
.section .preinit_array,"aw",@preinit_array
    .quad pre
.section .init_array,"aw",@init_array
    .quad unused
.section .fini_array,"aw",@fini_array
    .quad unused
"""

STATE = """
.data
.balign 8
.globl state
.type state,@object
state: .quad 29
.size state,8
"""

CALLBACK = """
.text
early:
    mov state@GOTPCREL(%rip),%rcx
    BODY
    ret
.section .init_array,"aw",@init_array
    .balign 8
    .quad early
"""

CLIENT = """
extern long state;
extern void twice(void), bump(void), first_noop(void), second_noop(void);
__attribute__((constructor(150))) static void first(void){ state+=1; }
__attribute__((section(".init_array.300"),used)) static void (*const middle)(void)=bump;
__attribute__((section(".init_array.401"),used)) static void (*const a)(void)=first_noop;
__attribute__((section(".init_array.402"),used)) static void (*const b)(void)=second_noop;
__attribute__((section(".init_array"),used)) static void (*const last)(void)=twice;
__attribute__((destructor)) static void unused(void){__builtin_trap();}
"""

TWICE = "mov (%rcx),%rdx; add %rdx,(%rcx)"
SEED = "movq $1,(%rcx)"
EARLY = "addq $2,(%rcx)"


def function(name, body):
    return f"""
.text
.globl {name}
.type {name},@function
{name}:
    mov state@GOTPCREL(%rip),%rcx
    {body}
    ret
.size {name},.-{name}
"""


def init(tool, ref):
    # Lean synthesizes the entry and return around .init fragments.
    body = "    call twice@PLT\n"
    if tool != ref:
        body = """
.globl _init
.hidden _init
_init:
    sub $8,%rsp
""" + body + """
    add $8,%rsp
    ret
"""
    return assemble("init", '.section .init,"ax",@progbits\n'+body)


def group(tool, ref, directory, cc, *, seed=SEED, early=EARLY, source=CLIENT, packed=False,
          expected=42):
    directory.mkdir()
    options = ["-z", "now" if packed else "lazy", "-rpath", "$ORIGIN"]
    if packed:
        options += ["-z", "pack-relative-relocs"]
    common, client = directory/"leaf.so", directory/"client.so"
    functions = [("seed", seed), ("twice", TWICE), ("bump", "addq $14,(%rcx)"),
                 ("first_noop", ""), ("second_noop", "nop"), ("answer", "mov (%rcx),%rax")]
    padding = ".text\n.fill 27,1,0x90\n" if packed else ""
    leaf = assemble("leaf", STATE + padding + CALLBACK.replace("BODY", early)
                    + "".join(function(*f) for f in functions))
    build(tool, ref, common, [*options, "-shared", "-soname", common.name, "--version-script=leaf.map", leaf])
    compile_c(cc, "client.o", source)
    build(tool, ref, client, [*options, "-shared", "-soname", client.name, "client.o", init(tool, ref), common])
    args = [*PIE, "start.o", client, common]
    build(tool, ref, directory/"app", args)
    if expected is not None:
        execute(directory/"app", expected)
    if packed:
        require(".relr.dyn" in sections(common.read_bytes()), (tool, "unpacked constructor"))
    return args, [common, client]


def depth_first(ref, tools):
    # B,A,C,S in BFS order. C needs B. Walking backwards and descending
    # into B yields S,B,C,A and (0+5)*2+32 = 42. Picking the first ready
    # object each time would give S,A,B,C and (0+32+5)*2 = 74.
    root = assemble("plain", START)
    data = assemble("data", STATE.replace(".quad 29", ".quad 0") + function("answer", "mov (%rcx),%rax"))
    knobs = [("b", "addq $5,(%rcx)"), ("a", "addq $32,(%rcx)"), ("c", TWICE)]
    for name, code in knobs:
        assemble(name, CALLBACK.replace("BODY", code))

    def graph(tool, d):
        d.mkdir()
        opts = ["-shared", "-rpath", "$ORIGIN", "-soname"]
        s = d/"store.so"
        build(tool, ref, s, [*opts, s.name, data])
        files = []
        for name, _ in knobs:
            obj = d/(name+".so")
            extra = [d/"b.so"] if name == "c" else []
            build(tool, ref, obj, [*opts, obj.name, name+".o", *extra, s])
            files.append(obj)
        args = [*PIE, root, *files, s]
        build(tool, ref, d/"app", args)
        execute(d/"app")
        return args, [s, *reversed(files)]

    args, _ = graph(ref, Path("order"))
    for name, tool in tools:
        d = Path("order-"+name)
        _, files = graph(tool, d)
        check(ref, args, d, files)


def invalid_tables(ref, args, original):
    # Do not execute damaged files. The scope still agrees, so only a
    # check of the tables and actual callback destinations can catch them.
    def damage(index, edit, failure):
        alt = list(original)
        image = bytearray(alt[index].read_bytes())
        sec = sections(image)
        off, size = sec[".dynamic"]
        tags = {struct.unpack_from("<Q", image, p)[0]: p for p in range(off, off+size, 16)}
        edit(image, sec, tags)
        alt[index] = Path("damaged.so")
        alt[index].write_bytes(image)
        check(ref, args, Path("original"), alt, failure)

    def invalid_size(b, _, tags):
        struct.pack_into("<Q", b, tags[27]+8, 7)

    def empty_slot(b, sec, tags):
        struct.pack_into("<Q", b, tags[25]+8, sec[".data"][0])

    def wrong_address(b, sec, tags):
        slot, = struct.unpack_from("<Q", b, tags[25]+8)
        (p, kind), = [(p, kind) for p, site, kind, _, _ in rela_entries(b, sec, ".rela.dyn") if site == slot]
        require(kind == 8, "expected R_X86_64_RELATIVE")
        struct.pack_into("<Q", b, p+16, sec[".data"][0])

    def wrong_init(b, sec, tags):
        struct.pack_into("<Q", b, tags[12]+8, sec[".init_array"][0])

    def preinit(b, _, tags):
        struct.pack_into("<Q", b, tags[25], 32)
        struct.pack_into("<Q", b, tags[27], 33)

    damage(0, invalid_size, "invalid lifecycle array")
    damage(0, empty_slot, "unrelocated or lazy startup pointer")
    damage(0, wrong_address, "missing or ambiguous executable startup target")
    damage(1, wrong_init, "missing or ambiguous executable startup target")
    damage(0, preinit, "preinit outside executable")


def traces(ref, args):
    # All these programs exit 42, including the one with the dead write
    # and the one swapping two no-op public targets in the same library.
    alt = Path("dead-store")
    _, files = group(ref, ref, alt, "gcc", seed="movq $99,(%rcx); "+SEED)
    check(ref, args, alt, files, "event 3 (store values 1 and 99)")
    alt = Path("order-change")
    swapped = CLIENT.replace("401", "403")
    _, files = group(ref, ref, alt, "gcc", source=swapped)
    check(ref, args, alt, files, "startup callback names")

    for label, code, reason in [
            ("unbalanced", "sub $8,%rsp", "unbalanced stack at startup return"),
            ("argument", "mov %rdi,(%rcx)", "unknown store operand"),
            ("bounds", "movq $1,4(%rcx)", "write outside writable object"),
            ("early-exit", "mov $42,%edi; mov $60,%eax; syscall", "exit during startup callback"),
            ("unknown", "ud2", "unsupported or incomplete execution")]:
        alt = Path(label)
        _, files = group(ref, ref, alt, "gcc", early=code, expected=None)
        check(ref, args, alt, files, reason)

    # Multiple budget attempts must restart the constructors with the
    # initial object contents. The extra 768 increments preserve status.
    loop = "mov $768,%edx; 1: incq (%rcx); sub $1,%edx; jne 1b; "+EARLY
    first, _ = group(ref, ref, Path("loop"), "gcc", early=loop)
    alt = Path("loop-alt")
    _, files = group("ld.lld", ref, alt, "gcc", early=loop, packed=True)
    check(ref, first, alt, files, "instruction budget exhausted")
    cmd = [ref, "--compare-exit", alt/"app", "42"]
    for flags in (["--until-exit"], ["--max-steps", "3000"]):
        run(*cmd, *flags, *first, "--against", *files)
    run(*cmd, "--until-exit", *first, "--against", "unknown/leaf.so", "unknown/client.so",
        failure="unsupported or incomplete execution")


def cycles(ref):
    # A cycle with nothing to initialize needs no ordering. Reject the
    # same cycle with constructors instead of assigning an arbitrary order.
    seed = assemble("base", STATE + function("answer", "mov $42,%eax"))
    before = assemble("with-init", CALLBACK.replace("BODY", EARLY))
    peer = assemble("other", ".text\n.globl peer\npeer: ret\n")
    for hooks in [False, True]:
        d = Path("cycle-"+str(hooks))
        d.mkdir()
        a, b = d/"a.so", d/"b.so"
        opts = ["-shared", "-rpath", "$ORIGIN", "-soname"]
        temp = d/"base.so"
        build(ref, ref, temp, [*opts, a.name, seed])
        build(ref, ref, b, [*opts, b.name, peer, temp])
        build("ld.bfd", ref, a, [*opts, a.name, seed, *([before] if hooks else []), b])
        args = [*PIE, "plain.o", a, b]
        build(ref, ref, d/"app", args)
        execute(d/"app")
        check(ref, args, d, [b, a], "cyclic startup dependencies" if hooks else None)


def test(ref, tools, clang):
    assemble("start", ROOT)
    Path("leaf.map").write_text("LEAF { global: state; answer; twice; seed; bump; first_noop; second_noop; };")
    # Preinit sets 1, the dependency adds 2, DT_INIT doubles it, then
    # ordered array callbacks add 1, add 14 and double for a final 42.
    args, original = group(ref, ref, Path("original"), "gcc")
    for label, tool in tools:
        alt = Path(label)
        _, files = group(tool, ref, alt, clang, packed=True)
        check(ref, args, alt, files)
    depth_first(ref, tools)
    cycles(ref)
    invalid_tables(ref, args, original)
    traces(ref, args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("lean", ref), ("gnu", "ld.bfd"), ("lld", "ld.lld")]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        test(ref, tools, args.clang)
    print("Checked loaded startup targets, dependency order, constructor writes and raw PIE exit")


if __name__ == "__main__":
    main()
