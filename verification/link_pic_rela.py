"""Exercise the explicit and implicit relocation loops of a freestanding PIE."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_pic import at_bias, damage, decode_relr, link, named_sections, no_labels, section
from link_pic_strip import check_stripping
from link_reference_tools import assemble, at, require, run, symbols


def records(data):
    _, pos, size = section(data, ".rela.dyn")
    return list(struct.iter_unpack("<QQQ", data[pos:pos+size]))


def expected(syms):
    value = syms["value"][0]
    return {syms["even"][0]: value, syms["odd"][0]: value-8, syms["last"][0]: value+4}


def control(ref, linker, obj, pack):
    # A producer may leave additional even sites in RELA.
    image = Path(Path(linker).name + "-" + pack)
    run(linker, "-static", "-pie", "--no-dynamic-linker", "-z", pack, "-o", image, obj)
    run(ref, "--audit", image, "-static-pie", "-z", pack, obj)
    data = image.read_bytes()
    values = expected(symbols(image))
    sites = decode_relr(data) if list(named_sections(data, ".relr.dyn")) else []
    rest = records(data)
    _, pos, _ = section(data, ".rela.dyn")
    no_labels(ref, data, ["-static-pie", "-z", pack, obj], [pos, pos+16])
    require(len(rest) + len(sites) == len(values), "external visit count")
    loaded = bytearray(data)
    for site in sites:
        pos = at(data, site)
        require(site % 2 == 0 and struct.unpack_from("<Q", data, pos)[0] == values.pop(site),
                "external RELR addend")
    for site, code, addend in rest:
        require(code == 8 and values.pop(site) == addend, "external RELA record")
    require(not values, "missing external pointer")
    bias = 0x2000000000
    for site, value in expected(symbols(image)).items():
        struct.pack_into("<Q", loaded, at(data, site), value + bias)
    at_bias(loaded, bias)


def mixed(ref, others):
    obj = assemble("mixed", """
        .globl _start,value,even,odd,last
        _start:
            lea value(%rip),%rax
            cmp %rax,even(%rip)
            jne failed
            sub $8,%rax
            cmp %rax,odd(%rip)
            jne failed
            add $12,%rax
            cmp %rax,last(%rip)
            jne failed
            cmpb $0x55,odd-1(%rip)
            jne failed
            cmpb $0x33,odd+8(%rip)
            jne failed
            mov (%rax),%edi
            mov $60,%eax
            syscall
        failed: ud2
        .data
        .balign 8
        even: .quad value
              .byte 0x55
        odd:  .quad value-8
              .byte 0x33
        last: .quad value+4
        value: .long 11,42
    """)
    for pack, other in [("pack-relative-relocs", "nopack-relative-relocs"),
                        ("nopack-relative-relocs", "pack-relative-relocs")]:
        args = ["-static-pie", "-z", other, "-z", pack, obj]
        data, syms = link(ref, pack, args, 42)
        check_stripping(pack)
        values = expected(syms)
        require(syms["last"][0] % 8 == 2, "expected an even unaligned pointer")
        compressed = pack == "pack-relative-relocs"
        implicit = sorted(a for a in values if compressed and a % 2 == 0)
        if compressed:
            require(decode_relr(data) == implicit, "wrong mixed RELR set")
        else:
            require(not list(named_sections(data, ".relr.dyn")), "unwanted RELR table")
        rows = records(data)
        require(rows == sorted((a, 8, v) for a, v in values.items() if a not in implicit),
                "wrong explicit addend or site")
        tags = run("readelf", "-dW", pack)
        require(all("(" + key + ")" in tags for key in ["RELA", "RELASZ", "RELAENT", "RELACOUNT"])
                and ("(RELR)" in tags) == compressed, "bad explicit tags")
        _, pos, _ = section(data, ".rela.dyn")
        damage(ref, args, data, pos, pos+8, pos+16, section(data, ".dynstr")[1],
               section(data, ".dynsym")[1], section(data, ".hash")[1],
               next(named_sections(data, ".rela.dyn")) + 40)
        run(ref, "--check", pack, "-static-pie", "-z", other, obj, failure="does not satisfy")
        # RELA must overwrite the target, even if its initial word is
        # different. An add-to-memory implementation fails this test.
        damaged = bytearray(data)
        for site, _, _ in rows:
            struct.pack_into("<Q", damaged, at(data, site), 0xeeeeeeeeeeeeeeee)
        for bias in (-0x200000, 0, 0x40000000, 0x2000000000):
            at_bias(damaged, bias)
        for linker in others:
            control(ref, linker, obj, pack)


def wrapped(ref, others):
    # An offset below the image base encodes a negative addend in RELA.
    # Two missing weak references straddle zero but must stay fixed.
    obj = assemble("wrapped", """
        .globl _start,value,negative,minus_one,plus_eight
        .weak absent
        _start:
            lea value(%rip),%rax
            sub $0x800000,%rax
            cmp %rax,negative(%rip)
            jne failed
            cmpq $-1,minus_one(%rip)
            jne failed
            cmpq $8,plus_eight(%rip)
            jne failed
            mov value(%rip),%edi
            mov $60,%eax
            syscall
        failed: ud2
        .data
        .balign 8
        negative: .quad value-0x800000
        minus_one: .quad absent-1
        plus_eight: .quad absent+8
        value: .long 42
    """)
    for pack in ("pack-relative-relocs", "nopack-relative-relocs"):
        args = ["-static-pie", "-z", pack, obj]
        data, _ = link(ref, "wrapped-" + pack, args, 42)
        for bias in (-0x200000, 0x2000000000):
            at_bias(data, bias)
        for linker in others:
            path = Path("wrapped-" + Path(linker).name + "-" + pack)
            run(linker, "-static", "-pie", "--no-dynamic-linker", "-z", pack, "-o", path, obj)
            run(ref, "--audit", path, *args)
            data = path.read_bytes()
            syms = symbols(path)
            site, target = syms["negative"][0], syms["value"][0] - 0x800000
            pos = at(data, site)
            require(target < 0 and struct.unpack_from("<qqq", data, pos) == (target, -1, 8),
                    "negative addend or weak value")
            if pack == "pack-relative-relocs":
                require(decode_relr(data) == [site], "expected one relative word")
            else:
                require(records(data) == [(site, 8, target % 2**64)], "wrong signed addend")
                _, start, _ = section(data, ".rela.dyn")
                bad = bytearray(data)
                bad[start+16] ^= 1
                Path("bad-addend").write_bytes(bad)
                run(ref, "--audit", "bad-addend", *args, failure="inconsistent static PIE")
            loaded = bytearray(data)
            bias = 0x2000000000
            struct.pack_into("<Q", loaded, pos, target + bias)
            at_bias(loaded, bias)


def inspect_entry(ref, args, data, entry, target, case):
    """Decode PC-relative operands without using the linker's layout."""
    start = at(data, entry)

    def destination(field):
        delta, = struct.unpack_from("<i", data, field)
        return entry + field - start + 4 + delta

    require(data[start:start+9] == bytes.fromhex("48 8d 05 00 00 00 00 48 b9")
            and struct.unpack_from("<Q", data, start+9)[0] == entry+7
            and data[start+17:start+20] == bytes.fromhex("48 29 c8"), "bad bias prologue")
    flips = [start+2, start+9, start+19]
    pos = start+20
    for name, length, branch in [(".relr.dyn", 55, 52), (".rela.dyn", 25, 24)]:
        if (name == ".relr.dyn" and case == "explicit") or (
                name == ".rela.dyn" and case == "implicit"):
            require(not list(named_sections(data, name)), "unneeded relocation loop")
            continue
        addr, _, size = section(data, name)
        require(data[pos:pos+3] == bytes.fromhex("48 8d 35")
                and data[pos+7:pos+10] == bytes.fromhex("48 8d 3d")
                and (destination(pos+3), destination(pos+10)) == (addr, addr+size),
                "wrong table register, start or end")
        flips.extend((pos+2, pos+3, pos+10, pos+14+branch))
        pos += 14+length
    require(data[pos] == 0xe9 and destination(pos+1) == target, "wrong user entry")
    damage(ref, args, data, *flips, pos, pos+1)


def entry_state(ref):
    # Enter the unmodified bootstrap with a nonzero %rdx equal to the
    # original stack pointer and an unusable initial bitmap cursor.
    for case, gap, packing in [("implicit", "", "pack-relative-relocs"),
                               ("mixed", ".byte 1", "pack-relative-relocs"),
                               ("explicit", ".byte 1", "nopack-relative-relocs")]:
        obj = assemble("seed-" + case, f"""
            .globl _start,probe,branch
            probe:
                mov %rsp,%rdx
                mov $-1,%r8
                .byte 0xe9
            branch: .long 0
            _start:
                cmp %rdx,%rsp
                jne failed
                cmpq $1,(%rsp)
                jne failed
                lea answer(%rip),%rax
                cmp %rax,first(%rip)
                jne failed
                cmp %rax,second(%rip)
                jne failed
                mov (%rax),%edi
                mov $60,%eax
                syscall
            failed: ud2
            .data
            .balign 8
            first: .quad answer
            {gap}
            second: .quad answer
            answer: .long 42
        """)
        path = Path("entry-" + case)
        args = ["-static-pie", "-z", packing, obj]
        run(ref, "-o", path, *args)
        run(ref, "--check", path, *args)
        data = bytearray(path.read_bytes())
        syms = symbols(path)
        entry, = struct.unpack_from("<Q", data, 24)
        require(entry != syms["_start"][0], "missing startup code")
        inspect_entry(ref, args, data, entry, syms["_start"][0], case)
        # Only the test shim and the ELF entry change. The branch
        # reaches the same first startup instruction at every bias.
        field = syms["branch"][0]
        struct.pack_into("<i", data, at(data, field), entry - (field + 4))
        struct.pack_into("<Q", data, 24, syms["probe"][0])
        for bias in (-0x200000, 0x2000000000):
            at_bias(data, bias)


def endpoints(ref, others):
    # A zero-length contribution has an aligned address, even when
    # there is no load segment for it. Only the GOT word needs storage.
    start = assemble("empty-use", """
        .globl _start
        _start: mov endpoint@GOTPCREL(%rip),%rax
                mov endpoint@GOTPCREL(%rip),%rcx
                lea endpoint(%rip),%rdi
                cmp %rax,%rcx
                jne .Lbad
                cmp %rax,%rdi
                jne .Lbad
                test $15,%al
                jne .Lbad
                mov $42,%edi
                mov $60,%eax
                syscall
        .Lbad:  ud2
    """)
    for kind in ("text", "rodata", "data", "bss", "common"):
        name = "empty-" + kind
        source = ".comm endpoint,0,16" if kind == "common" else f"""
            .section .{kind}
            .balign 16
            .globl endpoint
            endpoint:
        """
        obj = assemble(name, source)
        if kind == "bss":
            run("ar", "rcsT", name + ".a", obj)
            obj = name + ".a"
        args = ["--gc-sections", "--no-relax", start, obj]
        fixed, _ = link(ref, name, args, 42, others)
        run(ref, "--audit", name, *args)
        no_labels(ref, fixed, args, [section(fixed, ".got")[1]])
        opts = ["-static-pie", *args]
        data, syms = link(ref, name + "-pie", opts, 42)
        got, pos, size = section(data, ".got")
        value = syms["endpoint"][0]
        require(value % 16 == 0 and size == 8 and struct.unpack_from("<Q", data, pos)[0] == value,
                (kind, "wrong endpoint slot"))
        require(decode_relr(data) == [got], (kind, "unexpected endpoint relocation"))
        at_bias(data, -0x200000)
        at_bias(data, 0x2000000000)
        direct, _ = link(ref, name + "-direct", [*opts, "--relax"], 42)
        require(not list(named_sections(direct, ".got")), (kind, "unneeded endpoint slot"))
        at_bias(direct, 0x40000000)

        for tool in others:
            out = Path(name + "-pie-" + Path(tool).name)
            run(tool, "-static", "-pie", "--no-dynamic-linker", "-z", "pack-relative-relocs",
                "-o", out, *args)
            run(ref, "--audit", out, *opts)
            other = out.read_bytes()
            no_labels(ref, other, opts, [section(other, ".got")[1]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.ref.resolve()
    others = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        entry_state(ref)
        mixed(ref, others)
        wrapped(ref, others)
        endpoints(ref, others)
    print("Static PIE RELA, mixed tables, signed addends and empty endpoints passed")


if __name__ == "__main__":
    main()
