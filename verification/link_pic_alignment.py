"""Keep section alignment across Linux static PIE load biases."""

from contextlib import chdir
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from link_pic import at_bias, damage, decode_relr, section
from link_reference_notes import CET
from link_reference_tools import assemble, at, execute, named_sections, require, run, symbols
from link_repair_cli import History


def first_load(data, width):
    start, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    first = None
    for pos in range(start, start + 56*count, 56):
        kind, _, off, addr, _, _, _, align = struct.unpack_from("<II6Q", data, pos)
        if kind != 1:
            continue
        require(align >= 4096 and addr % align == off % align, ("incongruent load", pos))
        if first is None:
            require(align == width and addr % width == off == 0, ("first load", align, addr))
            first = pos
    require(first is not None, "missing header load")
    return first


def property_views(data, first):
    base, = struct.unpack_from("<Q", data, first+16)
    addr, off, size = section(data, ".note.gnu.property")
    require(addr == base+off and at(data, addr) == off, "stale property section address")
    start, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    views = []
    for pos in range(start, start + 56*count, 56):
        kind, flags, p, va, pa, length, mem, align = struct.unpack_from("<II6Q", data, pos)
        if kind in (4, 0x6474e553):
            require((flags, p, va, pa, length, mem, align) == (4, off, addr, addr, size, size, 8),
                    "stale property program address")
            views.append(kind)
    require(sorted(views) == [4, 0x6474e553], "expected both property views")


def kernel_alignment():
    # Probe a GNU image separately. Linux added over-alignment for ET_DYN
    # without PT_INTERP in 6.11 and some earlier kernels backported it.
    # A version comparison alone would misclassify those hosts.
    probe = assemble("probe", """
        .globl _start
        _start:
            lea __ehdr_start(%rip),%rax
            test $0x7fffff,%eax
            mov $0,%edi
            mov $77,%ecx
            cmovne %ecx,%edi
            mov $60,%eax
            syscall
    """)
    run("ld.bfd", "-pie", "--no-dynamic-linker", "-z", "max-page-size=4096",
        "-o", "probe", probe)
    path = Path("probe")
    image = bytearray(path.read_bytes())
    first = first_load(image, 4096)
    struct.pack_into("<Q", image, first+48, 8 << 20)
    path.write_bytes(image)
    for _ in range(8):
        status = subprocess.run([path.absolute()], timeout=5).returncode
        require(status in (0, 77), ("kernel alignment probe failed", status))
        if status == 77:
            print("Kernel ignores static PIE over-alignment, using forced mappings")
            return False
    return True


def exercise(ref):
    native = kernel_alignment()
    h = History(ref)
    for width in (8192, 32768, 8 << 20):
        entry = assemble("entry", f"""
            .globl _start
            _start:
                mov wide@GOTPCREL(%rip),%rax
                mov wide@GOTPCREL(%rip),%rcx
                cmp %rax,%rcx
                jne .Lbad
                cmp %rax,ptr(%rip)
                jne .Lbad
                test ${width-1},%eax
                jne .Lbad
                cmpq $0,(%rax)
                jne .Lbad
                movq $42,(%rax)
                mov (%rcx),%edi
                mov $60,%eax
                syscall
            .Lbad: ud2
            .data
            .balign 8192
            .globl ptr
            ptr: .quad wide
        """ + CET)
        obj = assemble("buffer", f".bss; .balign {width}; .globl wide; wide: .zero 8" + CET)
        for mode in ("--no-relax", "--relax"):
            args = ["-static-pie", mode, entry, obj]
            out = h.edit(args)
            data = out.read_bytes()
            first = first_load(data, width)
            property_views(data, first)
            syms = symbols(out)
            require(syms["wide"][0] % width == syms["ptr"][0] % 8192 == 0, "input placement")
            require(len(data) < 65536, "aligned BSS gap became file data")
            sites = [syms["ptr"][0]]
            if mode == "--no-relax":
                got, _, size = section(data, ".got")
                require(size == 8, "unshared GOT slot")
                sites.append(got)
            else:
                require(not list(named_sections(data, ".got")), "unrelaxed GOT")
            require(decode_relr(data) == sorted(sites), "unexpected moving words")
            if native:
                for _ in range(5):
                    execute(out, 42)
            for bias in (0x40000000, 0x2000000000):
                at_bias(data, bias)
            if width <= 32768:
                at_bias(data, -0x200000)
            damage(ref, args, data, first+48)
            broken = bytearray(data)
            struct.pack_into("<Q", broken, first+48, 4096)
            out.write_bytes(broken)
            at_bias(h.edit(args).read_bytes(), 0x40000000)
            h.edit(args, same=True)

    # With no moving words, the external audit can examine the original
    # entry. An aligned link-time address alone is insufficient.
    simple = assemble("simple", """
        .globl _start,answer
        _start: mov answer(%rip),%edi; mov $60,%eax; syscall
        .data
        .balign 8192
        answer: .long 42
    """)
    args = ["-static-pie", simple]
    path = h.edit(args)
    run(ref, "--audit", path, *args)
    image = bytearray(path.read_bytes())
    pos = first_load(image, 8192)
    struct.pack_into("<Q", image, pos+48, 4096)
    path.write_bytes(image)
    run(ref, "--audit", path, *args, failure="invalid static PIE program map")


if __name__ == "__main__":
    linker = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        exercise(linker)
    print("static PIE over-alignment, zero-fill, GOT and repair checks passed")
