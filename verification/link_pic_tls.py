"""Relax dynamic and initial-exec TLS in fixed images and static PIEs."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import chdir
from pathlib import Path
import re
import shutil
import struct
import tempfile

from link_pic import at_bias, damage, rip, section
from link_pic_codes import patch
from link_pic_runtime import REBASED
from link_reference_tls import START, rows, tls_header
from link_reference_tools import (assemble, at, execute, named_sections, require, run,
                                  static_producers, symbols)
from link_repair_cli import History

DEFINITIONS = "__thread int counter = 40; __thread long zero[3];"

ACCESSES = """
    extern __thread int counter;
    extern __thread long zero[3];
    static __thread int priv = 3;
    static __thread long big[4] __attribute__((aligned(16)));
    int bump(int n) {
        counter += n;
        zero[1]++;
        priv++;
        big[2] += priv;
        return counter + zero[1] + big[2] - priv;
    }
    int *addr(void) { return &priv; }
"""

# The first thread's second call returns 43, see START.
CALLER = """
    int bump(int);
    int *addr(void);
    int test(void) {
        int r = bump(1), p = *addr();
        if (r == 42 && p == 4) return 42;
        if (r == 48 && p == 5) return 43;
        return 1;
    }
"""

VARIANTS = {
    "initial-exec": (["-ftls-model=initial-exec"], {"GOTTPOFF"}),
    "dynamic": (["-fPIC"], {"TLSGD", "TLSLD", "DTPOFF32"}),
    "no-plt": (["-fPIC", "-fno-plt"], {"TLSGD", "TLSLD"}),
}
GCC = {
    "descriptor": (["-fPIC", "-mtls-dialect=gnu2"], {"GOTPC32_TLSDESC", "TLSDESC_CALL"}),
    "large": (["-fPIC", "-mcmodel=large"], {"TLSGD", "TLSLD", "PLTOFF64"}),
}


def compile_c(cc, name, source, *flags):
    path = name + ".o"
    run(cc, "-O2", "-ffreestanding", "-fno-asynchronous-unwind-tables", "-fcf-protection=none",
        "-fno-stack-protector", *flags, "-c", "-x", "c", "-o", path, "-", source=source)
    return path


def function(path, name):
    """The bytes of one sized function, without the distance to the GOT base
    that GCC loads into R11 for the large code model."""
    [row] = [line.split() for line in run("nm", "-S", path).splitlines() if line.endswith(" " + name)]
    data = Path(path).read_bytes()
    pos = at(data, int(row[0], 16))
    return re.sub(rb"\x49\xbb.{8}", b"\x49\xbb", data[pos:pos+int(row[1], 16)], flags=re.S)


def variants(ref, producers, job):
    cc, name, (flags, kinds), fixed, pie, rest = job
    stem = cc + "-" + name
    obj = compile_c(cc, stem, ACCESSES, *flags)
    found = {line.split()[2].removeprefix("R_X86_64_") for line in
             run("readelf", "-rW", obj).splitlines() if " R_X86_64_" in line}
    require(kinds <= found, (stem, "missing relocations", kinds - found))
    inputs = [obj, *rest]
    images = {}
    for mode, start in (([], fixed), (["-static-pie"], pie)):
        args = [*mode, start, *inputs]
        out = Path(stem + ("-pie" if mode else "-fixed"))
        run(ref, "-o", out, *args)
        run(ref, "--check", out, *args)
        execute(out, 42)
        data = out.read_bytes()
        # The large model also computes the GOT base, which needs a table.
        require(name == "large" or not list(named_sections(data, ".got")),
                (stem, "relaxed TLS kept a slot"))
        require("__tls_get_addr" not in symbols(out), "kept the resolver")
        images[bool(mode)] = data
    require(function(stem + "-fixed", "bump") == function(stem + "-pie", "bump"),
            stem + ": local-exec code depends on the image type")
    for label, linker in producers.items():
        if name == "large" and label == "lld":
            continue  # LLD has no large-model relaxation.
        other = Path(stem + "-" + label)
        run(*linker, "-static", "-o", other, fixed, *inputs)
        execute(other, 42)
        if label == "gnu":
            require(function(other, "bump") == function(stem + "-fixed", "bump"),
                    (stem, "differs from GNU ld"))
    return obj, images[True]


def compiled(ref, producers):
    fixed, pie = assemble("fixed", START), assemble("pie", REBASED)
    rest = [compile_c("gcc", "caller", CALLER), compile_c("gcc", "definitions", DEFINITIONS)]
    jobs = []
    for cc in ("gcc", "clang"):
        if shutil.which(cc):
            cases = VARIANTS | (GCC if cc == "gcc" else {})
            jobs.extend((cc, name, case, fixed, pie, rest) for name, case in cases.items())
    with ThreadPoolExecutor(2) as pool:
        results = list(pool.map(lambda job: variants(ref, producers, job), jobs))
    for _, image in results:
        for bias in (-0x200000, 0x2000000000):
            at_bias(image, bias)
    # Replace one access model with another over the same previous file.
    h = History(ref)
    for obj, image in results[:4]:
        path = h.edit(["-static-pie", pie, obj, *rest])
        require(path.read_bytes() == image, "repair changed the model")
    args = ["-static-pie", pie, results[-1][0], *rest]
    data = results[-1][1]
    syms = symbols(jobs[-1][0] + "-" + jobs[-1][1] + "-pie")
    bump = at(data, syms["bump"][0])
    offset = data.index(b"\x64\x48\x8b\x04\x25", bump)
    damage(ref, args, data, offset, tls_header(data)[1], tls_header(data)[0] + 40)


def registers(ref, producers):
    """Relax every register of the initial-exec and descriptor forms."""
    names = ["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", *(f"r{i}" for i in range(8, 16))]
    body = "\n".join(f"mov value@gottpoff(%rip),%{r}\nadd value@gottpoff(%rip),%{r}\n"
                     f"lea value@tlsdesc(%rip),%{r}" for r in names)
    obj = assemble("registers", f"""
        .globl test,forms
        test:
            mov value@gottpoff(%rip),%rcx
            mov %fs:(%rcx),%eax
            incl %fs:(%rcx)
            xor %edx,%edx
            add value@gottpoff(%rip),%rdx
            incl %fs:(%rdx)
            decl %fs:(%rdx)
            ret
        .type forms,@function
        forms:
            {body}
            call *value@tlscall(%rax)
            ret
        .size forms,.-forms
        .section .tdata,"awT",@progbits
        .skip 24
        .globl value
        .type value,@tls_object
        value: .long 42, 0
    """)
    args = [assemble("fixed", START), obj]
    run(ref, "-o", "registers", *args)
    run(ref, "--check", "registers", *args)
    execute(Path("registers"), 42)
    for label, linker in producers.items():
        run(*linker, "-static", "-o", "registers-" + label, *args)
        require(function("registers", "forms") == function("registers-" + label, "forms"),
                (label, "register encodings"))


def slots(ref, producers):
    """Other initial-exec instructions still read an offset from the GOT.
    GNU ld and LLD reject these, so only Bald provides a comparison."""
    obj = assemble("slots", """
        .globl test
        test:
            mov $value@tpoff,%rcx
            sub value@gottpoff(%rip),%rcx
            jne bad
        compare:
            mov $value@tpoff,%rcx
            cmp value@gottpoff(%rip),%rcx
            jne bad
            mov data@GOTPCREL(%rip),%rdx
            cmpl $7,(%rdx)
            jne bad
            mov %fs:value@tpoff,%eax
            incl %fs:value@tpoff
            ret
        bad: ud2
        .data
        .globl data,offsets
        data: .long 7
        .balign 8
        offsets: .quad value@dtpoff, value@tpoff
                 .long value@dtpoff
        .section .tdata,"awT",@progbits
        .balign 16
        .skip 24
        .globl value
        .type value,@tls_object
        value: .long 42
    """)
    fixed, pie = assemble("fixed", START), assemble("pie", REBASED)
    h = History(ref)
    for mode, start in (([], fixed), (["-static-pie"], pie)):
        for relax in ("--relax", "--no-relax"):
            args = [*mode, relax, start, obj]
            path = h.edit(args)
            execute(path, 42)
            data = path.read_bytes()
            syms = symbols(path)
            va, pos, size = section(data, ".got")
            slot = rip(data, syms["test"][0] + 7, b"\x48\x2b\x0d")
            require(slot == rip(data, syms["compare"][0] + 7, b"\x48\x3b\x0d"), "separate TLS slots")
            require(va <= slot < va+size and size == (8 if relax == "--relax" else 16), "slot range")
            # The value is an offset from the thread pointer. It must not move with the image.
            offset, = struct.unpack_from("<q", data, at(data, slot))
            require(offset == -8, ("wrong thread-pointer offset", offset))
            words = struct.unpack_from("<qqi", data, at(data, syms["offsets"][0]))
            require(words == (24, -8, 24), ("wrong TLS data", words))
            damage(ref, args, data, at(data, slot), at(data, syms["offsets"][0]))
            if mode:
                at_bias(data, -0x200000)
                at_bias(data, 0x2000000000)
    for label, linker in producers.items():
        if label in ("gnu", "lld"):
            continue
        out = "slots-" + label
        run(*linker, "-static", "-o", out, fixed, obj)
        execute(Path(out), 42)
        data = Path(out).read_bytes()
        words = struct.unpack_from("<qqi", data, at(data, symbols(out)["offsets"][0]))
        require(words == (24, -8, 24), (label, "TLS data", words))


def apx(ref, producers):
    """Encode the REX2 and EVEX forms by hand. The assembler and GNU ld may
    not know them, and few machines can run them, so compare the bytes."""
    forms = []  # code, instruction, expected prefix or None for a kept slot
    for high in range(4):
        r3, r4 = high & 1, high >> 1
        source, target = 8 | r3 << 2 | r4 << 6, 8 | r3 | r4 << 4
        for reg in range(8):
            modrm = 5 | reg << 3
            forms.append((44, [0xd5, source, 0x8b, modrm], [0xd5, target, 0xc7, 0xc0 | reg]))
            forms.append((45, [0xd5, source, 0x8d, modrm], [0xd5, target, 0xc7, 0xc0 | reg]))
            # add %reg,value@gottpoff(%rip),%rax and its mirror image. R3 and R4 are inverted.
            p0 = 0x64 | (1-r3) << 7 | (1-r4) << 4
            q0 = 0xd4 | (1-r3) << 5 | r4 << 3
            for op in (1, 3):
                forms.append((50, [0x62, p0, 0xfc, 0x18, op, modrm],
                              [0x62, q0, 0xfc, 0x18, 0x81, 0xc0 | reg]))
    forms.append((47, [0xd5, 0x48, 0x2b, 0x05], None))
    body = "\n".join(f".byte {','.join(map(str, code))}\n.reloc ., R_X86_64_NONE, value-4\n.zero 4"
                     for _, code, _ in forms)
    obj = patch(assemble("apx", f"""
        .globl _start,value
        _start: ret
        .section .text.forms,"ax"
        {body}
        .section .tdata,"awT",@progbits
        .type value,@tls_object
        value: .long 42, 0
    """), [code for code, *_ in forms], ".rela.text.forms")
    script = Path("apx.ld")
    script.write_text("SECTIONS { .text 0x440000 : { *(.text) } .forms : { *(.text.forms) } "
                      ".tdata 0x450000 : { *(.tdata) } .got 0x460000 : { *(.got) } }")
    linkers = {"reference": [ref]} | {k: v for k, v in producers.items() if k not in ("gnu", "lld")}
    for label, linker in linkers.items():
        out = Path("apx-" + label)
        run(linker[0], *(linker[1:] and [*linker[1:], "-static"]), "-o", out, "-T", script, obj)
        data = out.read_bytes()
        address, pos, _ = section(data, ".forms")
        for code, source, expected in forms:
            size = len(source) + 4
            if expected is None:
                disp, = struct.unpack_from("<i", data, pos + len(source))
                slot = at(data, address + size + disp)
                require(struct.unpack_from("<q", data, slot)[0] == -8, (label, "kept APX slot"))
                expected = [*source, *struct.pack("<i", disp)]
            else:
                expected = [*expected, *struct.pack("<i", -8)]
            require(list(data[pos:pos+size]) == expected,
                    (label, code, bytes(source).hex(), data[pos:pos+size].hex()))
            address, pos = address + size, pos + size


def rejected(ref):
    fixed = assemble("fixed", START)
    tls = '.section .tdata,"awT",@progbits; .globl value; .type value,@tls_object; value: .long 42'
    call = "data16 lea value@tlsgd(%rip),%rdi; .word 0x6666; rex64; call __tls_get_addr@PLT"
    for body, reason in [
        # Each program lacks one part of the general-dynamic sequence.
        ("lea value@tlsgd(%rip),%rdi; call __tls_get_addr@PLT", "unrecognized TLS instruction"),
        ("data16 lea value@tlsgd(%rip),%rdi; .word 0x6666; rex64; call other@PLT; other:",
         "unrecognized TLS instruction"),
        ("data16 lea value@tlsgd(%rip),%rsi; .word 0x6666; rex64; call __tls_get_addr@PLT",
         "unrecognized TLS instruction"),
        ("lea value@tlsld(%rip),%rsi; call __tls_get_addr@PLT", "unrecognized TLS instruction"),
        ("mov value@tlsdesc(%rip),%rax", "unrecognized TLS instruction"),
        (call.replace("value", "missing"), "unresolved symbol"),
    ]:
        obj = assemble("rejected", f".globl test; test: {body}; ret; {tls}")
        run(ref, "-o", "none", fixed, obj, failure=reason)
        require(not Path("none").exists(), "published a rejected TLS sequence")


def exercise(ref, producers):
    registers(ref, producers)
    slots(ref, producers)
    apx(ref, producers)
    rejected(ref)
    compiled(ref, producers)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference")
    parser.add_argument("--bald")
    args = parser.parse_args()
    ref = Path(args.reference).absolute()
    producers = static_producers(args.bald and Path(args.bald).absolute())
    if shutil.which("ld.lld"):
        producers["lld"] = ["ld.lld"]
    with tempfile.TemporaryDirectory() as directory, chdir(directory):
        exercise(ref, producers)
    print("PASS: TLS relaxation, kept offsets and rejected sequences")


if __name__ == "__main__":
    main()
