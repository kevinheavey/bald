"""Check automatic SHF_MERGE pooling in ordinary static links."""

from pathlib import Path
import shutil
import struct

from link_reference_boundaries import from_loads
from link_reference_sharing import compiled_inputs, literal_input, reject_damage, section_row
from link_reference_static import symbol_position
from link_reference_tools import assemble, at, execute, require, run, symbols


def pooled(ref, name, inputs, *, stripped=True):
    output = Path(f"merged-{name}")
    run(ref, "-o", output, *inputs)
    run(ref, "--check", output, *inputs)
    execute(output, 42)
    run(ref, "--audit", output, *inputs)
    if stripped:
        run("strip", "--strip-all", "-o", "merged-stripped", output)
        run(ref, "--audit-stripped", "merged-stripped", *inputs)
    return output


def aliases(ref):
    entry = assemble("pool-entry", """
        .globl _start
        .hidden word2
        .protected value3
        _start: lea word1(%rip),%rdx
                lea word2(%rip),%rax
                lea word3(%rip),%rcx
                mov value1(%rip),%edi
                add value2(%rip),%edi
                sub value3(%rip),%edi
                mov $exit_number,%eax; syscall
    """)
    inputs = ["--defsym=exit_number=60", entry, *(literal_input(i, w) for i, w in enumerate(["hello", "lo", "hello"], 1))]
    path = pooled(ref, "symbols", inputs)
    blob = path.read_bytes()
    names = symbols(path)
    require(names["word1"] == names["word3"], names)
    require(names["word1"][0]+3 == names["word2"][0], names)
    require(names["value1"] == names["value2"] == names["value3"], names)
    for prefix, size in [("word", 6), ("value", 4)]:
        rows = [section_row(blob, f"{prefix}{i}") for i in [1, 2, 3]]
        require(len(set(rows)) == 1, (prefix, rows))
        require(struct.unpack_from("<Q", blob, rows[0]+32)[0] == size, (prefix, "unused copy"))
    for name, other in [("word2", 2), ("value3", 3)]:
        pos = symbol_position(blob, name)
        require(blob[pos+5] == other, (name, "visibility"))
        for field in [5, 6, 8]:
            broken = bytearray(blob)
            broken[pos+field] ^= 1
            Path("wrong-alias").write_bytes(broken)
            run(ref, "--check", "wrong-alias", *inputs, failure="image does not satisfy")
    reject_damage(ref, path, inputs)
    run(ref, "-o", "repeated", *inputs)
    require(Path("repeated").read_bytes() == blob, "constant placement changed on repeat")
    # A script controls each contribution's order and spacing.
    Path("fixed.ld").write_text("""SECTIONS {
        . = 0x420000;
        .text : { *(.text) }
        . = 0x530000;
        .read : { *(.rodata.*) }
    }""")
    script = ["-T", "fixed.ld", *inputs]
    fixed = pooled(ref, "script", script)
    placed = symbols(fixed)
    require(placed["word1"][0] == 0x530000, placed)
    for prefix in ["word", "value"]:
        addresses = [placed[f"{prefix}{i}"][0] for i in [1, 2, 3]]
        require(addresses[0] < addresses[1] < addresses[2], (prefix, placed))
    # The runtime writer has its own placement rules.
    runtime = Path("runtime-constants")
    run(ref, "-o", runtime, "--runtime", *inputs)
    run(ref, "--check", runtime, "--runtime", *inputs)
    execute(runtime, 42)
    separate = symbols(runtime)
    for prefix in ["word", "value"]:
        require(len({separate[f"{prefix}{i}"][0] for i in [1, 2, 3]}) == 3, (prefix, separate))


def edges(ref):
    entry = assemble("pool-edges", """
        .globl _start, pointer
        _start: mov a(%rip),%edi
                lea b(%rip),%rax
                lea pointer(%rip),%rcx
                lea _end(%rip),%rdx
                cmp (%rcx),%rdx
                je 1f
                xor %edi,%edi
             1: mov $60,%eax; syscall
        .data
        pointer: .quad _end
    """)
    copies = [assemble("page-"+name, f"""
        .section .rodata.cst4,"aM",@progbits,4
        .balign 4096
        .global {name}
        {name}: .long 42
        .section .rodata.dead,"aM",@progbits,4
        .global dead_{name}
        dead_{name}: .long 19
    """) for name in ["a", "b"]]
    inputs = ["--gc-sections", "-u", "pointer", entry, *copies]
    path = pooled(ref, "edges", inputs)
    # Change only SHF_MERGE on b. Its bytes, stride, name, alignment and
    # relocations are identical to the pooled case, but it now needs a page.
    obj = bytearray(Path(copies[1]).read_bytes())
    flags = section_row(obj, "b")+8
    require(obj[flags] == 0x12, "expected SHF_ALLOC | SHF_MERGE")
    obj[flags] &= ~0x10
    Path("unmarked.o").write_bytes(obj)
    unmarked = [*inputs[:-1], "unmarked.o"]
    plain = pooled(ref, "unmarked", unmarked)
    separate = symbols(plain)
    require(separate["a"][0] != separate["b"][0], separate)
    run(ref, "--check", path, *unmarked, failure="image does not satisfy")
    run(ref, "--check", plain, *inputs, failure="image does not satisfy")
    # Audits allow a producer to keep marked copies separate. They
    # reject sharing if either input lacks SHF_MERGE.
    for mode in ["--audit", "--audit-stripped"]:
        run(ref, mode, plain, *inputs)
        run(ref, mode, path, *unmarked, failure="observed bytes")
    data = path.read_bytes()
    end = from_loads(data)["_end"]
    original = from_loads(plain.read_bytes())["_end"]
    names = symbols(path)
    require("dead_a" not in names and "dead_b" not in names, "pool retained dead input")
    require(names["a"] == names["b"] and original == end+4096, (names, original, end))
    pointer, = struct.unpack_from("<Q", data, at(data, names["pointer"][0]))
    require(pointer == end == names["_end"][0], (pointer, end, names["_end"]))


def widths(ref):
    entry = [".globl _start", "_start:"]
    inputs = []
    for width, directive in [(1, "byte"), (2, "short"), (4, "long"), (8, "quad")]:
        for prefix, body in [("tail", "42,0"), ("host", "65,42,0")]:
            name = f"{prefix}{width}"
            entry.append(f"lea {name}(%rip),%rdx")
            inputs.append(assemble(name, f"""
                .section .rodata.str{width}.{width},"aMS",@progbits,{width}
                .balign {width}
                .globl {name}
                {name}: .{directive} {body}
                .size {name},.-{name}
            """))
    # Identical contents with different entity widths or absent SHF_MERGE
    # cannot share. A suffix address must meet the target's own alignment.
    for name, attrs, align, body in [
        ("narrow", '"aM",@progbits,4', 8, ".quad 42"),
        ("wide", '"aM",@progbits,8', 8, ".quad 42"),
        ("plain", '"a",@progbits', 8, ".quad 42"),
        ("long_string", '"aMS",@progbits,1', 8, '.asciz "hello"'),
        ("aligned", '"aMS",@progbits,1', 4, '.asciz "lo"'),
    ]:
        entry.append(f"lea {name}(%rip),%rdx")
        inputs.append(assemble("separate-"+name, f"""
            .section .rodata.{name},{attrs}
            .balign {align}
            .globl {name}
            {name}: {body}
        """))
    entry.append("movzbl tail1(%rip),%edi; mov $60,%eax; syscall")
    inputs.insert(0, assemble("pool-widths", "\n".join(entry)))
    path = pooled(ref, "widths", inputs)
    data = path.read_bytes()
    names = symbols(path)
    for width in [1, 2, 4, 8]:
        name = f"tail{width}"
        require(names[name][0] == names[f"host{width}"][0]+width, (width, names))
        size, = struct.unpack_from("<Q", data, symbol_position(data, name)+16)
        require(size == 2*width, (width, size))
    require(len({names[name][0] for name in ["narrow", "wide", "plain"]}) == 3, names)
    require(names["aligned"][0] % 4 == 0 and names["aligned"][0] != names["long_string"][0]+3,
            names)


def check_pooling(ref):
    aliases(ref)
    edges(ref)
    widths(ref)
    for cc in ["gcc", "clang"]:
        if cc == "clang" and not shutil.which(cc):
            continue
        path = pooled(ref, cc, compiled_inputs(cc))
        data = path.read_bytes()
        require(data.count(struct.pack("<d", 13.25)) == 1, (cc, "double copies"))
        require(data.count(b"Lean\0") == 1, (cc, "string copies"))
        # With the compiler's default unwind settings GCC emits frame
        # records with no incoming address-bearing relocation.
        pooled(ref, cc+"-ordinary", compiled_inputs(cc, split=False), stripped=False)
    print("Lean constant pooling, alias labels, alignment and load boundary checks passed")
