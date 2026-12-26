"""Check the list of links that Bald may refuse (`Excused` in LinkReferenceSystemEquivalence.lean): one example for each case, and links that are close to it
but not excused. Bald has to link the latter, and it refuses the former, except for `large`
and `narrow`: there it depends on the layout.
Damaged objects have link_reference_malformed.py."""

import argparse
from pathlib import Path
import subprocess
import tempfile

from link_reference_tools import require

START = ".globl _start\n_start: ret\nnop\nb: ret\n"
CONSTANTS = '.section .rodata.c,"aM",@progbits,8\n.quad 5\n.globl g\ng: .quad 1\n'
DEBUG = '.section .debug_foo,"",@progbits\n'
STRINGS = '.section .debug_str,"MS",@progbits,1\n.asciz "abc"\n'
PACKED = '.section .debug_str,"MS",@progbits,1\n.rept 40\n.asciz "same"\n.endr\n'


def records(*rows):
    """Unwind records for these places and sizes."""
    text = ('.section .eh_frame,"a",@unwind\nc: .long 1f-0f\n0: .long 0\n.byte 1\n.asciz "zR"\n.uleb128 1\n.sleb128 -8\n.uleb128 16\n.uleb128 1\n.byte 0x1b\n'
            ".byte 12\n.uleb128 7\n.uleb128 8\n.byte 0x90\n.uleb128 1\n.balign 8\n1:\n")
    for place, size in rows:
        text += f".long 3f-2f\n2: .long 2b-c\n.long {place}-.\n.long {size}\n.uleb128 0\n.balign 8\n3:\n"
    return START + text + ".long 0\n"


INDEX = ["--eh-frame-hdr"]
LLD = ["--flavor", "ld.lld"]
# The reason (or none), the source, the options. With LLD's mode, LLD's rules count for the merging of sections.
CASES = {
    "distance-16": ("narrow", START + '.section .a,"aw"\n.word y-.\n.section .b,"aw"\ny: .byte 1\n', []),
    "distance-own": ("", START + ".data\n.word y-.\n.weak y\ny: .byte 1\n", []),
    "distance-32": ("", START + '.section .a,"aw"\n.long y-.\n.section .b,"aw"\ny: .byte 1\n', []),
    "distance-fixed": ("narrow", START + ".data\n.word x-.\n", ["--defsym=x=0x402000"]),
    "value-fixed": ("", START + ".data\n.byte x\n.word x\n", ["--defsym=x=5"]),
    "value-missing": ("", START + ".data\n.weak x\n.word x\n", []),
    "large": ("large", START + ".bss\n.zero 0x40000000\n", []),
    "large-near": ("", START + ".bss\n.zero 0x3ff00000\n", []),
    "writable-lld": ("mergeable", START + '.section .m,"awM",@progbits,8\n.quad 1\n', LLD),
    "writable-gnu": ("", START + '.section .m,"awM",@progbits,8\n.quad 1\n', []),
    "open-lld": ("mergeable", START + '.section .rodata.s,"aMS",@progbits,1\n.asciz "ab"\n.ascii "c"\n', LLD),
    "open-gnu": ("", START + '.section .rodata.s,"aMS",@progbits,1\n.asciz "ab"\n.ascii "c"\n', []),
    "closed-lld": ("", START + '.section .rodata.s,"aMS",@progbits,1\n.asciz "ab"\n.ascii "c\\0"\n', LLD),
    "empty-lld": ("", START + '.section .rodata.s,"aMS",@progbits,1\n', LLD),
    "behind": ("outside", START + ".data\n.quad .rodata.c+17\n" + CONSTANTS, []),
    "end": ("", START + ".data\n.quad .rodata.c+16\n" + CONSTANTS, []),
    "before": ("outside", START + ".data\n.quad .rodata.c-1\n" + CONSTANTS, []),
    # With the -4 of an instruction, this is before the section. GNU ld 2.42 says so and uses its end.
    "before-code": ("outside", ".globl _start\n_start: mov .rodata.c(%rip),%eax\nret\n" + CONSTANTS, []),
    # The instruction reads from offset 17 of 16. Its addend is 13, so linkers do not notice. The Lean linker does.
    "behind-code": ("", ".globl _start\n_start: mov .rodata.c+17(%rip),%eax\nret\n" + CONSTANTS, []),
    # The last byte and the end itself are not behind the section.
    "last": ("", START + ".data\n.quad .rodata.c+15\n" + CONSTANTS, []),
    "last-code": ("", ".globl _start\n_start: mov .rodata.c+15(%rip),%eax\nret\n" + CONSTANTS, []),
    "end-code": ("", ".globl _start\n_start: mov .rodata.c+16(%rip),%eax\nret\n" + CONSTANTS, []),
    "start-code": ("", ".globl _start\n_start: mov .rodata.c+4(%rip),%eax\nret\n" + CONSTANTS, []),
    "behind-name": ("", START + ".data\n.quad g+100\n" + CONSTANTS, []),
    "before-name": ("", START + ".data\n.quad g-100\n" + CONSTANTS, []),
    "behind-plain": ("", START + '.data\n.quad .rodata.d+100\n.section .rodata.d,"a"\n.quad 1\n', []),
    "debug-behind": ("stray", START + DEBUG + ".long .debug_str+5\n" + STRINGS, []),
    "debug-before": ("stray", START + DEBUG + ".quad .debug_str-1\n" + STRINGS, []),
    "debug-end": ("", START + DEBUG + ".long .debug_str+4\n" + STRINGS, []),
    "debug-name": ("", START + DEBUG + ".long d+100\n" + STRINGS + ".globl d\nd: .asciz \"d\"\n", []),
    "debug-packed": ("", START + DEBUG + ".long .debug_str+195\n" + PACKED, []),
    "debug-packed-behind": ("stray", START + DEBUG + ".long .debug_str+201\n" + PACKED, []),
    "records-touch": ("", records(("_start", 2), ("b", 1)), INDEX),
    "records-empty": ("", records(("_start", 0), ("_start", 1)), INDEX),
    "records-twice-plain": ("", records(("_start", 1), ("_start", 1)), []),
    "records-twice": ("twice", records(("_start", 1), ("_start", 1)), INDEX),
    "records-inside": ("twice", records(("_start", 3), ("b", 1)), INDEX),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checker", type=Path, help="the compiled ExcusedMain")
    parser.add_argument("reference", type=Path, help="the Lean linker")
    parser.add_argument("--bald", type=Path, required=True)
    args = parser.parse_args()
    bald, checker, reference = (p.resolve() for p in (args.bald, args.checker, args.reference))
    require("bald" in subprocess.run([bald, "--version"], capture_output=True, text=True).stdout, "--bald is not Bald")
    require("Lean reference linker" in subprocess.run([reference, "--version"], capture_output=True, text=True).stdout, "the second argument is not the Lean linker")
    wrong = []
    behind = {"behind": ".data", "behind-code": ".text"}
    with tempfile.TemporaryDirectory() as folder:
        folder = Path(folder)
        for name, (reason, source, options) in CASES.items():
            (folder/"a.s").write_text(source)
            packed = ["--compress-debug-sections=zlib"] if "packed" in name else ["--nocompress-debug-sections"]
            subprocess.run(["as", *packed, "-o", "a.o", "a.s"], cwd=folder, check=True)
            words = [*(options if options == LLD else ["--flavor", "ld.bfd", *options]), "-z", "noexecstack", "-o", "out", "a.o"]
            run = lambda tool: subprocess.run([tool, *words], cwd=folder, capture_output=True, text=True, timeout=600)
            seen = run(checker)
            if seen.returncode or seen.stdout.strip() != reason:
                wrong.append(f"{name}: the claim gives {seen.stdout.strip() or seen.stderr.strip() or 'no reason'}, not {reason or 'none'}")
            refused = run(bald).returncode != 0
            if refused != bool(reason) and reason not in ("large", "narrow"):
                wrong.append(f"{name}: Bald {'refuses' if refused else 'links'} it")
            # The Lean linker refuses two records for one code and loaded fields that point behind a mergeable section, so the claim says nothing about
            # them. It writes no file of 1 GiB here.
            if not name.startswith("large"):
                p = run(reference)
                if (p.returncode != 0) != (reason == "twice" or name in behind):
                    wrong.append(f"{name}: unexpected answer of the Lean linker")
                if name in behind and f"a.o: {behind[name]} refers to offset 17 of mergeable section .rodata.c, which has only 16 bytes" not in p.stderr:
                    wrong.append(f"{name}: the Lean linker does not say why: {p.stderr}")
    require(not wrong, "\n".join(wrong))
    print(f"{sum(bool(c[0]) for c in CASES.values())} links that Bald may refuse, {sum(not c[0] for c in CASES.values())} near ones that it links")


if __name__ == "__main__":
    main()
