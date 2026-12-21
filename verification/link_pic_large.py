"""Check large-model x86-64 GOT addressing, both direct and indirect."""

import argparse
from contextlib import chdir
from pathlib import Path
import shutil
import struct
import tempfile

from link_pic import at_bias, damage, decode_relr, link, named_sections, section
from link_reference_tools import assemble, at, require, run, symbols


def audit_compiled(ref, linker, name, args, keys):
    fixed = name + "-" + Path(linker).name
    run(ref, "--audit", fixed, *args)
    path = Path(fixed + "-pie")
    run(linker, "-static", "-pie", "--no-dynamic-linker", "-z", "pack-relative-relocs",
        "-o", path, *args)
    run(ref, "--audit", path, "-static-pie", *args)
    data = path.read_bytes()
    syms = symbols(path)
    sites = decode_relr(data)
    targets = [struct.unpack_from("<Q", data, at(data, site))[0] for site in sites]
    require(sorted(targets) == sorted(syms[k][0] for k in keys), "external GOT pointers")
    # Apply the producer's records before entering the freestanding
    # program. Its ELF entry goes straight to the user function.
    bias = 0x2000000000
    loaded = bytearray(data)
    for site, target in zip(sites, targets):
        struct.pack_into("<Q", loaded, at(data, site), target + bias)
    at_bias(loaded, bias)
    bad = bytearray(data)
    bad[at(data, sites[0])] ^= 1
    Path("bad-slot").write_bytes(bad)
    run(ref, "--audit", "bad-slot", "-static-pie", *args, failure="invalid static PIE program map")


def audit_signed(ref, others, args):
    # A GOT below .got.plt makes the offset negative even before
    # adding -4. Different linkers place it at different distances.
    offsets = []
    for name in ["adjusted", *("adjusted-" + Path(tool).name for tool in others)]:
        path = Path(name)
        run(ref, "--audit", path, *args)
        run(ref, "--audit-stripped", path, *args, failure="stripped GOT audit requires")
        data = path.read_bytes()
        syms = symbols(path)
        base = syms["_GLOBAL_OFFSET_TABLE_"][0]
        field = at(data, syms["here"][0])
        disp, = struct.unpack_from("<i", data, field)
        offsets.append(disp + 4)
        slot = at(data, base + disp + 4)
        require(struct.unpack_from("<Q", data, slot)[0] == syms["value"][0], name)
        for pos in (at(data, syms["_start"][0])+3, field, slot):
            bad = bytearray(data)
            bad[pos] ^= 1
            Path("bad-offset").write_bytes(bad)
            run(ref, "--audit", "bad-offset", *args, failure="do not implement GOT references")
    require(offsets[0] == 0 and any(d < 0 for d in offsets), "expected distinct GOT bases")


def large_model(ref, others, cc):
    start = assemble("start", """
        .globl _start,add,value
        _start:
            call get_local
            movl $1,(%rax)
            call calculate
            mov %eax,%edi
            mov $60,%eax
            syscall
        add: lea 1(%rdi),%eax; ret
        .data
        value: .long 40
    """)
    for plt in (False, True):
        name = cc + ("-plt" if plt else "-indirect")
        obj = name + ".o"
        run(cc, "-c", "-O2", "-ffreestanding", "-fPIC", "-mcmodel=large",
            "-fplt" if plt else "-fno-plt", "-fno-asynchronous-unwind-tables",
            "-fno-stack-protector", "-fcf-protection=none", "-x", "c", "-o", obj, "-",
            source="""
            extern int value;
            extern int add(int);
            static int local = 99;
            int *get_local(void) { return &local; }
            int calculate(void) { return add(value) + local; }
        """)
        args = ["--no-relax", start, obj]
        link(ref, name, args, 42, others)
        run(ref, "--audit", name, *args)
        data, syms = link(ref, name + "-pie", ["-static-pie", *args], 42)
        # Clang can mark both code and data as SHF_X86_64_LARGE.
        source = Path(obj).read_bytes()
        for label, access in [(".ltext", 6), (".ldata", 3)]:
            for h in named_sections(source, label):
                if struct.unpack_from("<Q", source, h+8)[0] & 0x10000000:
                    [out] = named_sections(data, label)
                    flags, = struct.unpack_from("<Q", data, out+8)
                    require(flags == 0x10000000 | access, (label, flags))
        va, pos, size = section(data, ".got")
        # GCC can use PLTOFF64 with -fplt. Clang can still choose GOT64.
        relocs = run("readelf", "-rW", obj)
        require(all("R_X86_64_" + op in relocs for op in ["GOTPC64", "GOT64", "GOTOFF64"]),
                "missing large-model input")
        keys = ["value"] if "R_X86_64_PLTOFF64" in relocs else ["value", "add"]
        require(syms["_GLOBAL_OFFSET_TABLE_"][0] == va, "incorrect GOT base symbol")
        require(size == 8*len(keys), "GOT base or direct reference allocated a slot")
        words = [x for x, in struct.iter_unpack("<Q", data[pos:pos+size])]
        require(sorted(words) == sorted(syms[k][0] for k in keys), "large-model GOT values")
        require(decode_relr(data) == list(range(va, va+size, 8)), "unexpected large-model fixup")
        at_bias(data, 0x2000000000)
        for linker in others:
            audit_compiled(ref, linker, name, args, keys)


def fields(ref):
    # Make the mixed-width slot offset nonzero, and make GOTOFF64
    # negative by pointing back to code. Only the two actual pointers
    # should receive a load-time bias.
    obj = assemble("fields", """
        .globl _start,here,value
        _start:
            mov _start@GOTPCREL(%rip),%rax
            mov value@GOTPCREL(%rip),%rax
            mov (%rax),%edi
            mov $60,%eax
            syscall
        .data
        .balign 8
        here:
            .long _GLOBAL_OFFSET_TABLE_-.
            .long value@GOT
            .quad value@GOTPCREL
            .quad _start@GOTOFF
            .quad value@GOT
            .quad _start@GOTPLT+3
        value: .long 42
    """)
    link(ref, "mixed", ["--no-relax", obj], 42)
    run(ref, "--audit", "mixed", "--no-relax", obj)
    opts = ["-static-pie", "--no-relax", obj]
    data, syms = link(ref, "fields", opts, 42)
    got, _, size = section(data, ".got")
    here = syms["here"][0]
    pos = at(data, here)
    require(size == 16 and decode_relr(data) == [got, got+8], "expected two GOT fixups")
    require(struct.unpack_from("<iIqqQQ", data, pos) ==
            (got-here, 8, got+8-(here+8), syms["_start"][0]-got, 8, 3), "incorrect offsets")
    damage(ref, opts, data, pos, pos+4, pos+8, pos+16, pos+24, pos+32)
    at_bias(data, 0x2000000000)

    anchor = assemble("anchor", """
        .globl _start
        _start: lea _GLOBAL_OFFSET_TABLE_(%rip),%rax
                movabs $value@GOTOFF,%rcx
                mov (%rax,%rcx),%edi
                mov $60,%eax
                syscall
        .data
        value: .long 42
    """)
    data, _ = link(ref, "anchor", ["-static-pie", anchor], 42)
    _, pos, size = section(data, ".got")
    require(size == 8 and data[pos:pos+8] == bytes(8), "missing empty GOT anchor")
    at_bias(data, 0x2000000000)
    bad = assemble("fixed", ".globl _start; _start: movabs $fixed@GOTOFF,%rax; ret")
    run(ref, "-o", "failed", "-static-pie", "--defsym=fixed=0", bad, failure="fixed address relative")
    bad = assemble("wrong", """
        .globl _start
        _start: .long 0
        .reloc _start,R_X86_64_GOTPC32,_start
    """)
    run(ref, "-o", "failed", bad, failure="expected _GLOBAL_OFFSET_TABLE_")


def signed32(ref, others):
    obj = assemble("adjusted", """
        .globl _start,here,value
        _start:
            lea _GLOBAL_OFFSET_TABLE_(%rip),%rax
            movslq here(%rip),%rcx
            mov 4(%rax,%rcx),%rax
            mov (%rax),%edi
            mov $60,%eax
            syscall
        .data
        .balign 8
        here: .long value@GOT-4
        value: .long 42
    """)
    args = ["--no-relax", obj]
    link(ref, "adjusted", args, 42, others)
    audit_signed(ref, others, args)
    data, syms = link(ref, "adjusted-pie", ["-static-pie", *args], 42)
    require(struct.unpack_from("<i", data, at(data, syms["here"][0]))[0] == -4,
            "GOT32 signed addend")
    at_bias(data, -0x200000)

    # The slot has offset zero in the reference image.
    for n in (-(2**31), 2**31-1, -(2**31)-1, 2**31):
        name = f"bound-{n}"
        obj = assemble(name, f"""
            .globl _start,here,value
            _start: mov $42,%edi; mov $60,%eax; syscall
            .data
            here: .long value@GOT{n:+d}
            value: .long 42
        """)
        if -(2**31) <= n < 2**31:
            data, syms = link(ref, name, [obj], 42)
            require(struct.unpack_from("<i", data, at(data, syms["here"][0]))[0] == n, name)
        else:
            run(ref, "-o", name, obj, failure="unrepresentable PIC layout")
            require(not Path(name).exists(), "GOT32 overflow produced a file")


def extended(ref):
    # Older assemblers cannot spell the CODE_4/5/6 variants. Change only
    # r_type. The same PC-relative arithmetic applies to each field.
    obj = assemble("extra", """
        .globl _start,refs,value
        _start: mov $42,%edi; mov $60,%eax; syscall
        .data
        refs:
            .long value@GOTPCREL
            .long value@GOTPCREL+4
            .long value@GOTPCREL-4
        value: .long 42
    """)
    source = bytearray(Path(obj).read_bytes())
    _, pos, size = section(source, ".rela.data")
    require(size == 3*24, "missing GOTPCREL input")
    for i, code in enumerate((43, 46, 49)):
        struct.pack_into("<I", source, pos + 24*i + 8, code)
    Path(obj).write_bytes(source)
    data, syms = link(ref, "extra", ["-static-pie", obj], 42)
    got, _, size = section(data, ".got")
    require(size == 8 and decode_relr(data) == [got], "extended codes did not share a slot")
    refs = syms["refs"][0]
    fields = struct.unpack_from("<iii", data, at(data, refs))
    require(fields == tuple(got + n - (refs + 4*i) for i, n in enumerate((0, 4, -4))),
            "extended GOTPCRELX addends")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    others = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        large_model(ref, others, "gcc")
        if shutil.which("clang"):
            large_model(ref, others, "clang")
        fields(ref)
        signed32(ref, others)
        extended(ref)
    print("Large-model PIC, signed GOT offset, base and external audits passed")


if __name__ == "__main__":
    main()
