"""Run static Lean repair across layout, script, ABI and backend changes."""
from contextlib import chdir
import os
from pathlib import Path
import shutil
import struct
import sys
import tempfile

from link_arch import cross_clang
import link_arch_tools as arch
from link_reference import named_sections
from link_reference_phdr import SOURCE as PHDRS
from link_reference_properties import program_rows
from link_reference_tls import START, compile_c, tls_header
from link_reference_tools import assemble, check_link, execute, require, run, static_link, symbols
from link_reference_unwind import index
from link_repair_cli import History


def selection(h, system=False):
    caller = assemble("start", """
        .global _start
        _start: call answer
        mov %eax,%edi
        mov $60,%eax
        syscall
    """)
    weak = assemble("weak", ".weak answer\nanswer: mov $7,%eax; ret")
    strong = assemble("strong", ".global answer\nanswer: mov $42,%eax; ret")
    dead = assemble("dead", '.section .text.dead,"ax"\n.global dead\ndead: .zero 8192')
    execute(h.edit([caller, weak]), 7)
    live = ["--gc-sections", caller, weak, strong, dead]
    execute(h.edit(live), 42)
    require("dead" not in symbols(h.prior), "uncollected section")
    h.reject([caller], "undefined reference" if system else "unresolved symbol")
    h.reject([*live, strong], "multiple definition" if system else "duplicate definition")
    execute(h.edit(live, same=True), 42)
    execute(h.edit(live[1:]), 42)
    require("dead" in symbols(h.prior), "missing dead section")
    if system:
        # Drop both the large section and the winning definition.
        size = h.prior.stat().st_size
        execute(h.edit([caller, weak]), 7)
        require("dead" not in symbols(h.prior) and h.prior.stat().st_size < size, "stale removed input")
    run("ar", "rcsT", "choices.a", strong)
    archive = Path("choices.a").read_bytes()
    inputs = [caller, "choices.a"]
    execute(h.edit(inputs), 42)
    assemble("strong", ".global answer\nanswer: mov $23,%eax; ret")
    require(Path("choices.a").read_bytes() == archive, "archive unexpectedly changed")
    execute(h.edit(inputs), 23)
    # Nonzero old padding, damage to the ELF header and a truncated file.
    good = h.prior.read_bytes()
    for bad in (good[:512]+b"x"+good[513:], b"?"+good[1:], good[:7], b""):
        h.prior.write_bytes(bad)
        execute(h.edit(inputs), 23)
    execute(h.edit(inputs, same=True), 23)
    h.prior.write_bytes(good + b"obsolete bytes")
    if system:
        # Finishing counts the changed metadata once.
        execute(h.edit(inputs, stores=1), 23)
        # Remove the selected member without changing the command.
        run("ar", "dT", "choices.a", strong)
        h.reject(inputs, "undefined reference")
        run("ar", "rcsT", "choices.a", weak)
        execute(h.edit(inputs), 7)
        require(symbols(h.prior)["answer"][1] == "W", "stale archive definition")
    else:
        # Report zero stores when resizing alone removes the stale tail.
        execute(h.edit(inputs, same=True), 23)


def layout(h, system=False):
    caller = assemble("ranges", """
        .global _start
        _start: lea __start_hooks(%rip),%r8
                lea __stop_hooks(%rip),%r9
                mov (%r8),%edi
                add -4(%r9),%edi
                mov $60,%eax
                syscall
    """)
    left = assemble("left", '.section hooks,"a",@progbits\n.globl first\nfirst: .long 40')
    for padding in (8, 32):
        right = assemble("right", f"""
            .section hooks,"a",@progbits
            .balign {padding}
            .globl second
            second: .long 2
        """)
        args = ["--gc-sections", caller, left, right]
        execute(h.edit(args), 42)
        syms = symbols(h.prior)
        require(syms["__stop_hooks"][0] - syms["__start_hooks"][0] == padding+4,
                "stale section range")
    execute(h.edit(args, same=True), 42)

    entry = assemble("literals", """
        .global _start
        _start: mov one(%rip),%edi
        add two(%rip),%edi
        mov $60,%eax
        syscall
    """)
    section = '.section .rodata.cst4,"aM",@progbits,4\n.balign 4\n'
    first = assemble("a", section+".global one\none: .long 21")
    for n in (21, 22, 21):
        second = assemble("b", section+f".global two\ntwo: .long {n}")
        execute(h.edit([entry, first, second]), 21+n)
        syms = symbols(h.prior)
        # System.plan keeps even equal constants separate. StaticLink pools them.
        require((syms["one"][0] == syms["two"][0]) == (not system and n == 21), "wrong literal layout")


def declared(h):
    entry = assemble("declared", """
        .global _start
        _start: call cold
            add value(%rip),%edi
            add spare(%rip),%edi
            mov $60,%eax
            syscall
        .section .text.cold,"ax"
        cold: mov $2,%edi
            ret
        .section .data.input,"aw"
        value: .long 40
        .section .bss.input,"aw",@nobits
        spare: .zero 32
    """)
    script = Path("declared.ld")
    args = ["-T", script, entry]
    combined = PHDRS.replace("  cold PT_LOAD FLAGS(5);", "").replace(" :cold", "")
    wide = combined.replace("0x402000", "0x410000").replace("0x403000", "0x411000")
    # Move the first instruction onto the header page, then drop a
    # program header. The entry follows the new end of the table.
    packed = PHDRS.replace("0x401000", "0x400000 + SIZEOF_HEADERS")
    fewer = combined.replace("0x401000", "0x400000 + SIZEOF_HEADERS")
    for source in (PHDRS, wide, packed, fewer, PHDRS):
        script.write_text(source)
        execute(h.edit(args), 42)
        run(h.ref, "--audit", h.prior, *args)
        table = symbols(h.prior)
        size = 64 + 56 * source.count(" PT_")
        require(table["table_size"][0] == size, "stale program header count")
        address = 0x400000 + size if source in (packed, fewer) else 0x401000
        require(table["_start"][0] == address, "stale FILEHDR entry")
    script.write_text(PHDRS.replace("cold PT_LOAD FLAGS(5)", "cold PT_LOAD FLAGS(6)"))
    h.reject(args, "invalid PHDRS assignment")
    script.write_text(PHDRS)
    execute(h.edit(args, same=True), 42)


def frames(h):
    entry = assemble("tls", START)
    use = compile_c("use", "extern __thread int x,y; int test(void) { return x+y++; }")
    for n, align in [(42, 32), (17, 32), (17, 256)]:
        data = compile_c("initial", f"__thread int x={n}; __thread int y __attribute__((aligned({align})));")
        args = ["--eh-frame-hdr", entry, data, use]
        execute(h.edit(args), n)
        require(tls_header(h.prior.read_bytes())[-1] == align, "stale TLS alignment")
        index(h.prior, ["test"])
    execute(h.edit(args, same=True), n)


def blocks(h):
    # LinkDelta.System.repair compares 64-byte fields. Change two bytes
    # together within a field, then across its boundary, without moving it.
    entry = assemble("read", """
        .global _start
        _start: movzbl values+62(%rip),%edi
            movzbl values+63(%rip),%eax
            add %eax,%edi
            movzbl values+64(%rip),%eax
            add %eax,%edi
            mov $60,%eax
            syscall
    """)
    for a, b, c, stores in [(1, 2, 3, None), (4, 5, 3, 1), (4, 6, 7, 2)]:
        data = assemble("values", f"""
            .data
            .balign 64
            .global values
            values: .zero 62
            .byte {a},{b},{c}
        """)
        if stores is not None:
            # The last publication must fail comparison with the new input.
            check_link(h.ref, h.prior, *h.options, entry, data, failure="changed contents")
        out = h.edit([entry, data], stores=stores)
        execute(out, a+b+c)
        image = out.read_bytes()
        require(struct.unpack_from("<HH", image, 16) == (2, 62) and
                not program_rows(image, 2) and not program_rows(image, 3),
                "expected a static x86-64 executable without PT_DYNAMIC or PT_INTERP")


def malformed_tls(h):
    entry = assemble("start", START)
    use = compile_c("first", "extern __thread int x; int test(void) { return x++; }")
    data = compile_c("init", "__thread int x = 42;")
    args = [entry, use, data]
    execute(h.edit(args), 42)
    # As in link_reference_tls.reject, put TLSGD on a local-exec instruction.
    original = Path(use).read_bytes()
    [rela] = named_sections(original, ".rela.text")
    pos, = struct.unpack_from("<Q", original, rela+24)
    bad = bytearray(original)
    struct.pack_into("<I", bad, pos+8, 19)
    Path(use).write_bytes(bad)
    h.reject(args, "does not mean what the command says")
    Path(use).write_bytes(original)
    execute(h.edit(args, same=True), 42)


def cross(h):
    clang = os.getenv("CLANG") or shutil.which("clang-22") or cross_clang()
    for target, flags, call, mov in [
        ("aarch64", [], "bl answer\nmov x8,#93\nsvc #0", "mov w0,#"),
        ("riscv64", ["-march=rv64i", "-mabi=lp64"], "call answer\nli a7,93\necall", "li a0,"),
    ]:
        qemu = shutil.which("qemu-"+target)
        entry = arch.assemble(clang, target, "call", ".global _start\n_start: "+call, *flags)
        last = None
        for n, order in [(42, False), (23, False), (23, True), (23, True)]:
            provider = arch.assemble(clang, target, "answer", f".global answer\nanswer: {mov}{n}\nret",
                                     *flags)
            args = [provider, entry] if order else [entry, provider]
            current = n, args
            out = h.edit(args, same=current == last)
            run(h.ref, "--audit", out, *args)
            if qemu:
                arch.execute(qemu, out, n)
            last = current
        if target == "riscv64":
            out = h.edit(["--no-relax", *args])
            if qemu:
                arch.execute(qemu, out, n)


if __name__ == "__main__":
    ref = Path(sys.argv[1]).resolve(strict=True)
    with tempfile.TemporaryDirectory() as root, chdir(root):
        history = History(ref)
        for test in (selection, layout, declared, frames, cross):
            test(history)
        history.report("static images across three architectures")

    with tempfile.TemporaryDirectory() as root, chdir(root):
        linker, *options = static_link(ref)
        history = History(linker, options=options)
        selection(history, system=True)
        layout(history, system=True)
        frames(history)
        blocks(history)
        malformed_tls(history)
        history.report("static x86-64 images through System.plan")
