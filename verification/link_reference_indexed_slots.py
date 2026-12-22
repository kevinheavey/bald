"""Physical addresses and sizes for escaped local and global section indices."""

from pathlib import Path
import struct

from link_reference_extended import quad, word
from link_reference_tools import assemble, at, execute, require, run, static_producers, symbols


SECTIONS = (0xff02, 0xfff1, 0xfff2, 0xffff, 0x10000, 0x10001)
EXIT = sum(23 + 4*i for i in range(len(SECTIONS)))


def sources():
    # Each pair shares a physical section, with a nonzero local offset.
    # Local and global fields use different widths, sizes and addends.
    body, local, external = [], [], []
    index = 4  # GNU as starts with the null, .text, .data and .bss rows.
    for i, sec in enumerate(SECTIONS):
        body.extend(f'.section .pad{j},"",@progbits' for j in range(index, sec))
        index = sec + 1
        body.append(f"""
            .section .rodata.slot{i},"a",@progbits
            .globl ext{i}
            .type ext{i},@object
            ext{i}: .fill {7+i},1,{6+i}
            .size ext{i},.-ext{i}
            .local loc{i}
            .type loc{i},@object
            loc{i}: .fill {2+i},1,{1+i}
            .size loc{i},.-loc{i}
        """)
        local.append(f"""
            .reloc ., R_X86_64_64, loc{i}+1
            .quad 0
            .reloc ., R_X86_64_SIZE32, loc{i}+3
            .long 0
        """)
        external.append(f"""
            .quad ext{i}+2
            .reloc ., R_X86_64_SIZE64, ext{i}+4
            .quad 0
        """)
    obj = assemble("indexed-provider", "\n".join(body) + """
        .section .rodata.local_slots,"a",@progbits
        .globl local_slots
    local_slots:
    """ + "".join(local))
    caller = assemble("indexed-main", f"""
        .globl _start
    _start:
        lea local_slots(%rip),%rsi
        lea global_slots(%rip),%rdx
        mov ${len(SECTIONS)},%ecx
        xor %edi,%edi
    1:
        mov (%rsi),%rax
        movzbl (%rax),%eax
        add %eax,%edi
        add 8(%rsi),%edi
        mov (%rdx),%rax
        movzbl (%rax),%eax
        add %eax,%edi
        add 8(%rdx),%edi
        add $12,%rsi
        add $16,%rdx
        loop 1b
        mov $60,%eax
        syscall
        .data
        .globl global_slots
    global_slots:
    """ + "".join(external))
    return caller, obj


def check_indices(obj):
    data = Path(obj).read_bytes()
    start = quad(data, 40)
    headers = range(start, start + 64*quad(data, start+32), 64)
    ext, = (p for p in headers if word(data, p+4) == 18)
    st = start + 64*word(data, ext+40)
    names = quad(data, start + 64*word(data, st+40) + 24)
    indices = {}
    for i in range(quad(data, st+32)//24):
        p = quad(data, st+24) + 24*i
        begin = names + word(data, p)
        name = data[begin:data.index(0, begin)].decode()
        indices[name] = (data[p+4] >> 4, struct.unpack_from("<H", data, p+6)[0],
                         word(data, quad(data, ext+24) + 4*i))
    for i, sec in enumerate(SECTIONS):
        require(indices[f"loc{i}"] == (0, 0xffff, sec), indices)
        require(indices[f"ext{i}"] == (1, 0xffff, sec), indices)


def check_slots(path):
    data = path.read_bytes()
    table = symbols(path)
    local, external = (table[n][0] for n in ("local_slots", "global_slots"))
    for i, sec in enumerate(SECTIONS):
        base = table[f"ext{i}"][0]
        own = struct.unpack_from("<QI", data, at(data, local) + 12*i)
        other = struct.unpack_from("<QQ", data, at(data, external) + 16*i)
        require(own == (base + 7+i + 1, 2+i + 3), (path, sec, own, base))
        require(other == (base + 2, 7+i + 4), (path, sec, other, base))
    execute(path, EXIT)
    return data, local, external


def corrupt(ref, inputs, path, data, local, external):
    # Treat 0xfff1 as ABS, borrow a neighbouring symbol's size, or
    # mistake the low half of section 65536 for an undefined reference.
    edits = [(local+8, "<I", 0), (local+12, "<Q", 9),
             (external+2*16+8, "<Q", 12), (local+3*12+8, "<I", 0),
             (external+4*16, "<Q", 2), (external+5*16+8, "<Q", 2**32 + 16)]
    bare = Path("indexed-stripped")
    run("strip", "-s", "-o", bare, path)
    run(ref, "--audit", path, *inputs)
    run(ref, "--audit-stripped", bare, *inputs)
    execute(bare, EXIT)
    bad = Path("indexed-bad")
    for mode, image in [("--audit", data), ("--audit-stripped", bare.read_bytes())]:
        for address, fmt, value in edits:
            changed = bytearray(image)
            struct.pack_into(fmt, changed, at(image, address), value)
            require(changed != image, (mode, address, value))
            bad.write_bytes(changed)
            # Without symbols this pointer is the last way to discover
            # the base of the contribution at index 65536.
            failure = "observed bytes"
            if mode == "--audit-stripped" and address == external+4*16:
                failure = "cannot locate every contribution"
            run(ref, mode, bad, *inputs, failure=failure)
    return 2*len(edits)


def check_indexed_slots(ref, bald):
    caller, provider = sources()
    check_indices(provider)
    # Extraction changes the file number without changing any symbol ordinal.
    unused = assemble("indexed-unused", ".globl not_selected\nnot_selected: ret")
    run("ar", "rcs", "indexed-slots.a", unused, provider)
    inputs = ["--gc-sections", caller, "indexed-slots.a"]
    baseline = Path("indexed-reference")
    run(ref, "-o", baseline, *inputs)
    run(ref, "--check", baseline, *inputs)
    check_slots(baseline)
    producers = static_producers(bald)
    results = {}
    for name, tool in producers.items():
        path = Path("indexed-" + name)
        run(*tool, "-static", "--build-id=none", "-o", path, *inputs)
        checked = check_slots(path)
        if checked not in results.values():
            run(ref, "--audit", path, *inputs)
        results[name] = checked
    if bald:
        for flavor in ("ld.lld", "ld.bfd"):
            require(results[flavor+"-1"] == results[flavor+"-4"], flavor)
    test = "ld.bfd-4" if bald else "gnu"
    # The same selected file order also works without archive lookup.
    direct = ["--gc-sections", caller, provider]
    changes = corrupt(ref, direct, Path("indexed-" + test), *results[test])
    print(f"Extended local and global slots passed (external links {len(producers)}, "
          f"corruptions {changes})")
