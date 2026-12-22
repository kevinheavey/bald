"""Exercise a C++ virtual call across two object files without a C++ runtime."""

from pathlib import Path
import struct

from link_arch_audit import audit_damage, stripped
from link_arch_cross import program
from link_reference_tools import at, named_sections, rela_entries, require, run, symbols


HEADER = """
struct Adder { virtual int apply(int) const; };
int dispatch(const Adder*, int);
"""
VTABLE = HEADER + """
int Adder::apply(int x) const { return x+2; }
extern "C" int worker() { Adder value; return dispatch(&value, 39)+1; }
"""
DISPATCH = HEADER + """
int dispatch(const Adder* a, int x) { return a->apply(x); }
"""


def virtual_objects(clang, arch, pic, hidden):
    common = ["--target=" + arch + "-linux-gnu", "-O2", "-ffreestanding", "-fno-unwind-tables",
              "-fno-asynchronous-unwind-tables", "-fno-exceptions", "-fno-rtti",
              "-ffunction-sections", "-fdata-sections", "-fPIC" if pic else "-fno-pic",
              "-fvisibility=hidden" if hidden else "-fvisibility=default"]
    for name, body in [("vtable.o", VTABLE), ("dispatch.o", DISPATCH)]:
        run(clang, *common, "-c", "-x", "c++", "-", "-o", name, source=body)
    return ["vtable.o", "dispatch.o"]


def section(image, name):
    [header] = named_sections(image, name)
    return struct.unpack_from("<QQ", image, header+24)


def power_virtual(args, ld, start):
    # A public vtable can be addressed either directly or through a TOC
    # slot. GNU ld can delete the last pointer and the reserved GOT word.
    for pic in [False, True]:
        opts = ["--gc-sections", start, *virtual_objects(args.clang, "powerpc64le", pic, False)]
        name = "ppc-virtual-" + str(pic)
        program(args, "ppc64le", 21, name, opts, gnu=ld)
        path = name + ".gnu"
        image = Path(path).read_bytes()
        syms = symbols(path)
        pc = syms["worker"][0]
        obj = Path("vtable.o").read_bytes()
        reloc = ".rela.text.worker"
        rows = list(rela_entries(obj, {reloc: section(obj, reloc)}, reloc))
        [high] = [off for _, off, kind, _, _ in rows if kind == 50]
        [low] = [off for _, off, kind, _, _ in rows if kind in (48, 64)]
        first, last = at(image, pc+high), at(image, pc+low)
        bad = [at(image, syms["_start"][0]), first, first+3, last, last+2, last+3,
               at(image, syms["_ZTV5Adder"][0]+16)]
        base = syms[".TOC."][0] - 32768
        phoff, = struct.unpack_from("<Q", image, 32)
        count, = struct.unpack_from("<H", image, 56)
        for h in range(phoff, phoff+56*count, 56):
            kind, = struct.unpack_from("<I", image, h)
            addr, = struct.unpack_from("<Q", image, h+16)
            size, = struct.unpack_from("<Q", image, h+32)
            if kind == 0x6474e552 and (base < addr < base+256 or base == addr+size):
                bad.extend([h+4, h+8, h+16, h+32, h+40])
        audit_damage(args.ref, opts, image, bad)

        if low <= high+4 or image[first:first+4] != struct.pack("<I", 0x60000000):
            continue
        # Change *both* the input and the image. A store consuming the
        # ADDIS result cannot be kept across its conversion to a NOP.
        text, _ = section(obj, ".text.worker")
        rd = struct.unpack_from("<I", obj, text+high)[0] >> 21 & 31
        store = struct.pack("<I", 0xf8010040 | rd << 21)
        changed = bytearray(obj)
        changed[text+high+4:text+high+8] = store
        Path("vtable.o").write_bytes(changed)
        data = bytearray(image)
        data[first+4:first+8] = store
        for flag, result in [("--audit", data), ("--audit-stripped", stripped(data))]:
            Path("consumer").write_bytes(result)
            run(args.ref, flag, "consumer", *opts, failure="uncaught exception")
    print("PowerPC64 C++ virtual dispatch, TOC addressing and scheduled uses passed")
