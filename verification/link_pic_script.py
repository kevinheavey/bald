"""Exercise section assignments and relative tables in scripted static PIEs."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from link_pic import at_bias, damage, decode_relr, section, without_tables
from link_pic_script_pie import verify
from link_reference_tools import assemble, at, execute, named_sections, require, run, symbols
from link_repair_cli import History


def exercise(ref, others):
    obj = assemble("main", """
        .globl _start,ptr,answer
        _start:
            mov mark@GOTPCREL(%rip),%rax
            lea mark(%rip),%rdx
            cmp %rdx,%rax
            jne .Lbad
            cmp %rax,ptr(%rip)
            jne .Lbad
            mov answer@GOTPCREL(%rip),%rcx
            cmp %rcx,ptr+9(%rip)
            jne .Lbad
            mov (%rax),%edi
            add (%rcx),%edi
            mov $60,%eax
            syscall
        .Lbad: ud2
        .section .data.values,"aw"
        answer: .long 21
        ptr: .quad mark
             .byte 99
             .quad answer
    """)
    script = Path("pie.ld")
    h = History(ref)
    for explicit in (False, True):
        # Include the dynamic directory before the GOT in one layout.
        # The other leaves the metadata to the linker's default placement.
        code = "*(.pic.start)" if explicit else ""
        tables = """
            . = ALIGN(4096);
            .dynstr : { *(.dynstr) }
            .dynsym : { *(.dynsym) }
            .hash : { *(.hash) }
            .relr.dyn : { *(.relr.dyn) }
            .rela.dyn : { *(.rela.dyn) }
            . = ALIGN(4096);
            .dynamic : { *(.dynamic) }
        """ if explicit else ""
        script.write_text(f"""SECTIONS {{
            . = ALIGN(0x440000 + SIZEOF_HEADERS, 4096);
            .text : {{ *(.text) {code} }}
            {tables}
            . = ALIGN(32768);
            .got : {{ *(.got) }}
            .got.plt : {{ *(.got.plt) }}
            .data : {{
                mark = .;
                LONG(21)
                *(.data.values)
                QUAD(SIZEOF_HEADERS)
            }}
        }}""")
        base = ["--gc-sections", "-e", "_start", "-T", script, obj]
        if not explicit:
            for ld in others:
                out = Path("fixed-" + Path(ld).name)
                run(ld, "-static", "-o", out, "--no-relax", *base)
                execute(out, 42)
        for flag, width in [("--no-relax", 16), ("--relax", 8)]:
            for policy in ("pack-relative-relocs", "nopack-relative-relocs"):
                args = ["-static-pie", flag, "-z", policy, *base]
                out = h.edit(args)
                execute(out, 42)
                data = out.read_bytes()
                verify(ref, args, out, data, without_tables)
                syms = symbols(out)
                got, pos, size = section(data, ".got")
                ptr = syms["ptr"][0]
                mark = syms["mark"][0]
                require(syms["_start"][0] == 0x441000 and got % 32768 == 0, "script placement")
                require(size == width and mark == got + width and ptr == mark + 8, "stale dot")
                require(struct.unpack_from("<Q", data, pos)[0] == mark, "wrong GOT target")
                phnum, = struct.unpack_from("<H", data, 56)
                require(struct.unpack_from("<Q", data, at(data, ptr+17))[0] == 64+56*phnum,
                        "wrong SIZEOF_HEADERS")
                if policy == "pack-relative-relocs":
                    slots = list(range(got, got + width, 8))
                    require(decode_relr(data) == [*slots, ptr], "stale RELR table")
                    require(section(data, ".rela.dyn")[2] == 24, "lost odd pointer")
                else:
                    require(not list(named_sections(data, ".relr.dyn")), "unrequested RELR")
                    require(section(data, ".rela.dyn")[2] == 24*(2+width//8), "wrong RELA size")
                for bias in (-0x200000, 0x40000000, 0x2000000000):
                    at_bias(data, bias)
                damage(ref, args, data, at(data, ptr), pos, section(data, ".dynamic")[1])
                h.edit(args, same=True)

    # The provisional script definition is absolute. Resolving mark to
    # .data creates the only relocation, so it also creates the bootstrap.
    single = assemble("single", """
        .globl _start,only
        _start:
            lea mark(%rip),%rcx
            cmp %rcx,only(%rip)
            jne .Lbad
            mov (%rcx),%edi
            mov $60,%eax
            syscall
        .Lbad: ud2
        .data
        only: .quad mark
    """)
    script.write_text("""SECTIONS {
        .text 0x440000 : { *(.text) }
        .data 0x460000 : {
            mark = .; LONG(42) LONG(SIZEOF_HEADERS) FILL(0x012345) . += 8; *(.data)
        }
    }""")
    args = ["-static-pie", "-T", script, single]
    out = h.edit(args)
    execute(out, 42)
    data = out.read_bytes()
    verify(ref, args, out, data, without_tables)
    syms = symbols(out)
    require(decode_relr(data) == [syms["only"][0]], "missing assignment relocation")
    require(struct.unpack_from("<I", data, at(data, syms["mark"][0])+4)[0]
            == 64+56*struct.unpack_from("<H", data, 56)[0], "stale header count")
    padding = at(data, syms["mark"][0]+8)
    require(data[padding:padding+8] == bytes.fromhex("0123450123450123"), "lost script fill")
    damage(ref, args, data, padding, padding+6)
    broken = bytearray(data)
    broken[padding+3] ^= 1
    out.write_bytes(broken)
    require(h.edit(args).read_bytes() == data, "failed to repair script fill")
    h.edit(args, same=True)

    # A failed LEA must restore the slot, then reevaluate the assignment,
    # the generated QUAD, and both relocation table sizes in that layout.
    far = assemble("far", """
        .globl _start,remote
        _start:
            mov mark@GOTPCREL(%rip),%rax
            mov remote@GOTPCREL(%rip),%rcx
            mov (%rax),%edi
            add (%rcx),%edi
            mov $60,%eax
            syscall
        .section .data.remote,"aw",@progbits
        remote: .long 21
    """)
    script.write_text("""SECTIONS {
        .text 0x440000 : { *(.text) *(.pic.start) }
        . = 0x442000;
        .relr.dyn : { *(.relr.dyn) }
        .rela.dyn : { *(.rela.dyn) }
        .got 0x444000 : { *(.got) }
        .data : { mark = .; LONG(21) QUAD(mark) }
        .far 0x100000000 : { *(.data.remote) }
    }""")
    args = ["-static-pie", "-T", script, far]
    for policy in ("pack-relative-relocs", "nopack-relative-relocs"):
        fixed = h.edit(["--no-relax", "-z", policy, *args]).read_bytes()
        out = h.edit(["--relax", "-z", policy, *args], same=True)
        execute(out, 42)
        data = out.read_bytes()
        verify(ref, ["--relax", "-z", policy, *args], out, data, without_tables)
        got, pos, size = section(data, ".got")
        mark = symbols(out)["mark"][0]
        require(data == fixed and size == 16 and mark == got+size, "stale range retry")
        require(struct.unpack_from("<QQ", data, pos) == (mark, 2**32), "wrong retried GOT")
        require(struct.unpack_from("<IQ", data, at(data, mark)) == (21, mark), "stale words")
        if policy == "pack-relative-relocs":
            require(decode_relr(data) == [got, got+8], "stale bitmap")
        else:
            require(section(data, ".rela.dyn")[2] == 48, "stale explicit table")
        at_bias(data, 0x40000000)

    # A script can move the third pointer through the end of the first
    # RELR bitmap. The first layout needs another word. The second has
    # no fixed point because a 16-byte table requires 24 bytes and vice versa.
    pointers = assemble("pointers", """
        .globl _start,first,last
        _start:
            lea _start(%rip),%rax
            cmp %rax,first(%rip)
            jne .Lbad
            cmp %rax,first+8(%rip)
            jne .Lbad
            cmp %rax,last(%rip)
            jne .Lbad
            mov $42,%edi
            mov $60,%eax
            syscall
        .Lbad: ud2
        .section .data.first,"aw"
        first: .quad _start, _start
        .section .data.last,"aw"
        last: .quad _start
    """)
    layout = """SECTIONS {
        .text 0x440000 : { *(.text) *(.pic.start) }
        .relr.dyn 0x450000 : { *(.relr.dyn) }
        .data 0x460000 : {
            *(.data.first)
            . += 480 + SIZEOF(.relr.dyn);
            *(.data.last)
        }
    }"""
    script.write_text(layout)
    args = ["-static-pie", "-T", script, pointers]
    out = h.edit(args)
    execute(out, 42)
    data = out.read_bytes()
    verify(ref, args, out, data, without_tables)
    first = symbols(out)["first"][0]
    require(decode_relr(data) == [first, first+8, first+520], "stale bitmap window")
    require(section(data, ".relr.dyn")[2] == 24, "wrong converged table size")
    at_bias(data, -0x200000)
    script.write_text(layout.replace("480 +", "512 -"))
    h.reject(args, "unstable relative relocation size")
    script.write_text(layout)
    h.edit(args, same=True)

    # A dynamic table must keep its name and its exact byte extent.
    invalid = """SECTIONS {
        .text 0x440000 : { *(.text) }
        TABLE
        .got 0x460000 : { *(.got) }
        .data : { mark = .; LONG(21) *(.data.values) }
    }"""
    for table in (".wrong 0x450000 : { *(.dynsym) }",
                  ".dynsym 0x450000 : { *(.dynsym) *(.dynstr) }"):
        script.write_text(invalid.replace("TABLE", table))
        h.reject(["-static-pie", *base], "invalid static PIE table layout")
    script.write_text(invalid.replace("TABLE", ".dynsym 0x450000 : { *(.dynsym) . += 8; }"))
    h.reject(["-static-pie", *base], "unsupported script data placement")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    linker = args.ref.resolve()
    others = ["ld.bfd"] + ([args.bald.resolve()] if args.bald else [])
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        exercise(linker, others)
    print("scripted static PIE, assignments, relative tables and repair checks passed")
