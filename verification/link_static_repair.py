"""Run static Lean repair across layout, script, ABI and backend changes."""
from contextlib import chdir
import os
from pathlib import Path
import shutil
import sys
import tempfile

from link_arch import cross_clang
import link_arch_tools as arch
from link_reference_phdr import SOURCE as PHDRS
from link_reference_tls import START, compile_c, tls_header
from link_reference_tools import assemble, execute, require, run, static_link, symbols
from link_reference_unwind import index
from link_repair_cli import History


def selection(h):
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
    h.reject([caller], "unresolved symbol")
    h.reject([*live, strong], "duplicate definition")
    execute(h.edit(live, same=True), 42)
    execute(h.edit(live[1:]), 42)
    require("dead" in symbols(h.prior), "missing dead section")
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
    # Report zero stores when resizing alone removes the stale tail.
    h.prior.write_bytes(good + b"obsolete bytes")
    execute(h.edit(inputs, same=True), 23)


def layout(h):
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
        require((syms["one"][0] == syms["two"][0]) == (n == 21), "stale pooled literal")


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
        history = History(ref, link=static_link(ref))
        for test in (selection, layout, declared, frames, cross):
            test(history)
        history.report("static images across three architectures")
