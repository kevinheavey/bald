"""Seeded mixed-assembler links with relocated address pairs spanning calls."""

from contextlib import chdir
from pathlib import Path
import random
import struct
from tempfile import TemporaryDirectory

from link_arch_cross import program
from link_arch_matrix import tool
from link_arch_tools import assemble, execute
from link_reference_tools import require, run, symbol_table_header, symbols


def reordered(obj, rng):
    """Shuffle RELA groups, preserving all same-offset rows and hints in order."""
    buf = bytearray(Path(obj).read_bytes())
    _, rows = symbol_table_header(buf)
    for hdr in rows:
        if struct.unpack_from("<I", buf, hdr + 4)[0] != 4:
            continue
        pos, size = struct.unpack_from("<QQ", buf, hdr + 24)
        by_offset = {}
        for i in range(pos, pos + size, 24):
            offset = struct.unpack_from("<Q", buf, i)[0]
            by_offset.setdefault(offset, []).append(buf[i:i + 24])
        groups = list(by_offset.values())
        rng.shuffle(groups)
        if len(groups) > 1 and groups == list(by_offset.values()):
            groups.reverse()
        buf[pos:pos + size] = b"".join(row for group in groups for row in group)
    dest = "shuffled-" + obj
    Path(dest).write_bytes(buf)
    return dest


def function(name, body, alignment):
    return f"""
.section .text.{name},"ax",%progbits
.p2align {alignment}
.globl {name}
.type {name},%function
{name}:
{body}
.size {name},.-{name}
"""


def prepare(clang, arch, index, rng):
    rv = arch == "riscv64"
    compressed = rv and index % 3 != 0
    mode = index // 2 % 3
    got = index % 2
    x, y, z = rng.randint(1, 29), rng.randint(1, 60), rng.randint(1, 60)
    align, entry_align = rng.randint(2, 7), rng.randint(2, 6)
    if rv:
        first = "auipc s1,%got_pcrel_hi(cookie)" if got else "auipc s1,%pcrel_hi(cookie)"
        last = "ld s1,%pcrel_lo(.Lh)(s1)\n lw a1,0(s1)" if got else "lw a1,%pcrel_lo(.Lh)(s1)"
        main = f""" .Lh: {first}
    call relay
    .p2align {align}
.globl aligned
aligned:
    {last}
    add a0,a0,a1
    call plus
    li a7,93
    ecall"""
        relay = " tail inner"
        inner = f" li a0,{x}\n ret"
        plus = f" addi a0,a0,{z}\n ret"
    else:
        first = "adrp x19,:got:cookie" if got else "adrp x19,cookie"
        last = "ldr x19,[x19,:got_lo12:cookie]\n ldr w1,[x19]" if got else "ldr w1,[x19,:lo12:cookie]"
        main = f""" {first}
    bl relay
    .p2align {align}
.globl aligned
aligned:
    {last}
    add w0,w0,w1
    bl plus
    mov x8,93
    svc 0"""
        relay = " b inner"
        inner = f" mov w0,{x}\n ret"
        plus = f" add w0,w0,{z}\n ret"
    data = f"""
.section .rodata.cookie,"a",%progbits
.p2align 3
.space {rng.randint(0, 7) * 4}
.globl cookie
.type cookie,%object
cookie: .word {y}
.size cookie,4
"""
    objects = [
        ("entry", function("_start", main, entry_align)),
        ("tail", function("relay", relay, rng.randint(2, 6))),
        ("leaf", function("inner", inner, rng.randint(2, 6)) + function("plus", plus, rng.randint(2, 6))),
        ("data", data),
    ]
    flags = []
    if rv:
        flags = ["-march=rv64ic" if compressed else "-march=rv64i", "-mabi=lp64"]
    files = []
    for k, (name, code) in enumerate(objects):
        gas = mode == 1 or (mode == 2 and (k + index // 6) % 2 == 1)
        if gas:
            run(arch + "-linux-gnu-as", *flags, "-o", name + ".o", "-", source=code)
            files.append(name + ".o")
        else:
            files.append(assemble(clang, arch, name, code, *flags))
    rng.shuffle(files)
    options = ["--relax" if index % 4 < 2 else "--no-relax"]
    if index // 3 % 2:
        options.append("--gc-sections")
    return options, files, x + y + z, 1 << align


def check_stripped(args, arch, path, inputs, expected):
    variants = [
        ("llvm-strip", "--strip-sections"),
        (arch + "-linux-gnu-strip", "--strip-all"),
        (arch + "-linux-gnu-strip", "--strip-section-headers"),
    ]
    for strip, flag in variants:
        run(strip, flag, "-o", "stripped", path)
        data = Path("stripped").read_bytes()
        if flag != "--strip-all":
            require(not any(data[40:48] + data[58:64]), (path, flag, "section directory"))
        start, = struct.unpack_from("<Q", data, 32)
        size, count = struct.unpack_from("<HH", data, 54)
        for i in range(count):
            kind, _, off, _, _, filesz, memsz, _ = struct.unpack_from("<II6Q", data, start+i*size)
            if kind == 1 and off + filesz > len(data):
                # GNU strip can leave a zero-sized load at the next page.
                next_page = (len(data)+4095)//4096*4096
                require(flag == "--strip-section-headers" and not filesz and not memsz and
                        off == next_page, (flag, off, filesz, memsz))
        execute("qemu-" + arch, "stripped", expected)
        run(args.ref, "--audit-stripped", "stripped", *inputs)


def case(args, arch, index, ld):
    rv = arch == "riscv64"
    rng = random.Random(20261221 + 100*index + int(rv))
    flags, files, expected, alignment = prepare(args.clang, arch, index, rng)
    inputs = flags + files
    program(args, arch, 243 if rv else 183, "original", inputs, expected=expected, gnu=ld)
    run(args.ref, "--check", "original", *flags, *(reordered(f, rng) for f in files))
    for suffix in ("", ".bald", ".lld", ".gnu"):
        path = "original" + suffix
        require(symbols(path)["aligned"][0] % alignment == 0, (path, alignment))
        check_stripped(args, arch, path, inputs, expected)


def objects(args):
    arches = [args.arch] if args.arch else ["aarch64", "riscv64"]
    for arch in arches:
        tool("qemu-" + arch)
        ld = tool(arch + "-linux-gnu-ld")
        for index in range(args.start, args.start + args.count):
            with TemporaryDirectory() as directory, chdir(directory):
                try:
                    case(args, arch, index, ld)
                except Exception as error:
                    error.add_note(f"Reproduce with --suite objects --arch {arch} --start {index} --count 1")
                    raise
            done = index - args.start + 1
            if done % 24 == 0 or done == args.count:
                print(arch, done, "of", args.count, "four-object comparisons passed", flush=True)
