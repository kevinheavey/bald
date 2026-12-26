"""Check x86-64 DTPOFF against two real thread blocks and both Lean checks."""

from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from link_reference_tls import START
from link_reference_tools import assemble, at, execute, named_sections, refuse_copies, require, run, symbols


TLS = """
.section .tdata,"awT",@progbits
.balign 32
.globl x,y
.quad 0
x: .long 42,13
y: .quad 7
"""

# x is at 8, y at 16. Both instructions must find x, even though the
# first addend makes the displacement negative with either base.
USE = """
.globl test
.type x,@tls_object
.type y,@tls_object
test:
    {base}
narrow:
    lea x@dtpoff-12(%rax),%rcx
wide:
    movabs $y@dtpoff+2,%rdx
    add %rax,%rdx
    lea 12(%rcx),%rcx
    sub $10,%rdx
    cmp %rcx,%rdx
    jne wrong
    cmpq $3,offset(%rip)
    jne wrong
    mov (%rcx),%eax
    incl (%rdx)
    ret
wrong:
    ud2
.data
offset: .quad x@dtpoff-5
"""


def check(checker, bald, gnu, anchored):
    gap = 32 if gnu else 0
    base = f"mov %fs:0,%rax\n    sub ${32-gap},%rax"
    if anchored:
        base = "lea x@tlsld(%rip),%rdi\n    call __tls_get_addr@PLT"
    obj = assemble("use", USE.format(base=base))
    args = ["-static", "start.o", obj, "tls.o"]
    path = Path("app")
    run(bald, "--flavor", "ld.bfd" if gnu else "ld.lld", "-o", path, *args)
    execute(path, 42)
    good = path.read_bytes()
    names = symbols(path)

    def pos(label):
        return at(good, names[label][0])

    small, large, data = pos("narrow")+3, pos("wide")+2, pos("offset")
    fields = [(small, "i", -4-gap), (large, "q", 18-gap), (data, "q", 3)]
    for p, fmt, expected in fields:
        require(struct.unpack_from("<"+fmt, good, p) == (expected,), (gnu, anchored, p, expected))

    def damage(*edits):
        copy = bytearray(good)
        for p, fmt, value in edits:
            struct.pack_into("<"+fmt, copy, p, value)
        return copy

    other = 32-gap
    copies = [damage((p, fmt, value+1)) for p, fmt, value in fields]
    copies += [
        damage((large, "q", 10-gap)),  # x instead of y
        damage((small, "i", -4-other)),  # mixed origins
        damage((data, "q", 3-32)),  # data always counts from the block
    ]
    if anchored:
        # Even a consistent switch of both offsets must match the module step.
        copies.append(damage((small, "i", -4-other), (large, "q", 18-other)))
    validate(checker, path, args, copies)


def validate(checker, path, args, copies):
    good = path.read_bytes()
    refuse_copies(checker.with_name("LinkReferenceCompare"), path, good, copies, args)
    run(checker, path, "--", *args)
    paths = [Path(f"copy-{i}") for i in range(len(copies))]
    for name, copy in zip(paths, copies, strict=True):
        name.write_bytes(copy)
    p = subprocess.run([checker, "--copies", path, *paths, "--", *args], text=True, capture_output=True)
    rows = p.stdout.splitlines()
    require(p.returncode == 1 and len(rows) == len(paths) and all(row.startswith("differs ") for row in rows), p)


def pie(checker, bald):
    # A single standalone DTPOFF64 also occurs in the reference linker's PIE.
    obj = assemble("single", """
        .globl _start
        .type x,@tls_object
        _start: ret
        .quad x@dtpoff+3
    """)
    path = Path("pie")
    args = ["-pie", obj, "tls.o"]
    run(bald, "-o", path, *args)
    run(checker, "own", "--", *args)
    bad = bytearray(path.read_bytes())
    field = at(bad, symbols(path)["_start"][0])+1
    require(struct.unpack_from("<q", bad, field) == (11,), "standalone DTPOFF64")
    bad[field] ^= 1
    validate(checker, path, args, [bad])


def shared(checker):
    obj = assemble("module", """
        .globl test
        .hidden x
        .type x,@tls_object
        test:
            lea x@tlsld(%rip),%rdi
            call __tls_get_addr@PLT
            mov x@dtpoff(%rax),%eax
            ret
    """)
    path = Path("module.so")
    args = ["-shared", "-z", "now", obj, "tls.o"]
    run("ld.bfd", *args, "-o", path)
    data = path.read_bytes()
    rela, = named_sections(data, ".rela.dyn")
    row, = struct.unpack_from("<Q", data, rela+24)
    site, kind, symbol = struct.unpack_from("<QII", data, row)
    require((kind, symbol) == (16, 0), "expected a local DTPMOD64")
    foreign, shifted = bytearray(data), bytearray(data)
    struct.pack_into("<I", foreign, row+12, 1)  # the loader now looks up a symbol
    struct.pack_into("<Q", shifted, at(data, site+8), 8)  # not the module start
    validate(checker, path, args, [foreign, shifted])


def main(checker, bald):
    with tempfile.TemporaryDirectory() as root, chdir(root):
        assemble("start", START)
        assemble("tls", TLS)
        pie(checker, bald)
        shared(checker)
        for gnu in (False, True):
            for anchored in (False, True):
                check(checker, bald, gnu, anchored)
    print("DTPOFF32 and DTPOFF64 passed with and without TLSLD in both Bald modes")


if __name__ == "__main__":
    main(*(Path(arg).resolve() for arg in sys.argv[1:]))
