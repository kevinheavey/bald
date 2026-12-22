"""Compare loaded PIC global addresses, initial bytes and private function tables."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_dynamic import sections
from link_dynamic_objects import link
from link_libc import ARGS, exercise
from link_reference_tools import assemble, at, rela_entries, require, run, symbol_name


GLOBALS = """
.section .rodata,"a",@progbits
.globl value
.type value,@object
value: .long 2
.size value,.-value
.bss
.globl counter
.type counter,@object
counter: .zero 4
.size counter,.-counter
.section .data.rel.ro,"aw",@progbits
.p2align 3
.Ltable: .quad first, second
.data
.p2align 3
.globl direct
.type direct,@object
direct: .quad first
.size direct,.-direct
.globl indirect
.type indirect,@object
indirect: .quad .Ltable
.size indirect,.-indirect
.globl marker
.type marker,@object
marker: .long 1
.size marker,.-marker
.text
.type first,@function
first:
.cfi_startproc
    mov $17,%eax
    ret
.cfi_endproc
.size first,.-first
.type second,@function
second:
.cfi_startproc
    mov $22,%eax
    ret
.cfi_endproc
.size second,.-second
.globl main
.type main,@function
main:
.cfi_startproc
    push %rbx
.cfi_adjust_cfa_offset 8
.cfi_offset 3,-16
    mov counter@GOTPCREL(%rip),%rax
    mov (%rax),%ebx
    mov value@GOTPCREL(%rip),%rax
    add (%rax),%ebx
    mov marker@GOTPCREL(%rip),%rax
    add (%rax),%ebx
    mov direct@GOTPCREL(%rip),%rax
    call *(%rax)
    add %eax,%ebx
    mov indirect@GOTPCREL(%rip),%rax
    mov (%rax),%rax
    call *8(%rax)
    add %ebx,%eax
    pop %rbx
.cfi_adjust_cfa_offset -8
.cfi_restore 3
    ret
.cfi_endproc
.size main,.-main
"""


def corrupt(ref, path, args):
    image = path.read_bytes()
    names = {name: int(value, 16) for value, _, name in (
        line.split() for line in run("nm", "--defined-only", path).splitlines())}
    rows = {site: (p+16, addend) for p, site, kind, _, addend in
            rela_entries(image, sections(image), ".rela.dyn") if kind == 8}

    def reject(p, data, *edits):
        bad = bytearray(image)
        for q, payload in [(p, data), *edits]:
            bad[q:q+len(payload)] = payload
        Path("changed").write_bytes(bad)
        run(ref, "--compare-unwind", "changed", *args, failure="different frame or caller main")

    # Keep every function and frame intact. Change only the initializer.
    reject(at(image, names["value"]), b"\x04")
    reject(at(image, names["marker"]), b"\x00")
    ptr, table = rows[names["indirect"]]
    reject(ptr, struct.pack("<Q", table+8))
    for slot, expected, other in [(names["direct"], "first", "second"),
                                  (table, "first", "second"), (table+8, "second", "first")]:
        p, target = rows[slot]
        require(target == names[expected], "unexpected function initializer")
        reject(p, struct.pack("<Q", names[other]))

    # Redirect the relaxed LEA of the zero-initialized counter.
    start = names["main"]+1
    op = at(image, start)
    require(image[op:op+3] == b"\x48\x8d\x05", "missing GOTPCRELX relaxation")
    require(start+7+struct.unpack_from("<i", image, op+3)[0] == names["counter"], "wrong LEA")
    reject(op+3, struct.pack("<i", names["value"]-start-7))

    # Change the static symbol as well. The new target is writable
    # and correctly sized, but its initial contents are nonzero.
    sec = sections(image)
    sym, size = sec[".symtab"]
    [i] = [i for i in range(size//24) if symbol_name(image, sec, i, False) == b"counter"]
    reject(op+3, struct.pack("<i", names["marker"]-start-7),
           (sym+24*i+8, struct.pack("<Q", names["marker"])))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        drivers = ["-fuse-ld=bfd"]
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
            drivers.append("-B./bin/")
        obj = assemble("globals", GLOBALS)
        opts = ["--gc-sections", *ARGS, obj]
        link(ref, "lean", opts)
        exercise(Path("lean"), b"")
        run(ref, "--compare-unwind", "lean", *opts)
        path = Path("other")
        for driver in drivers:
            for packed in (False, True):
                flags = ["-Wl,-z,pack-relative-relocs"] if packed else []
                run("gcc", driver, "-pie", "-Wl,--gc-sections", *flags, obj, "-o", path)
                exercise(path, b"")
                run(ref, "--compare-unwind", path, *opts)
                if not packed:
                    corrupt(ref, path, opts)
    print("PIC globals, zero-fill, function pointer and private table checks passed")


if __name__ == "__main__":
    main()
