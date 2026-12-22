"""SHF_LINK_ORDER tables follow the order and liveness of their targets."""

from pathlib import Path
import shutil
import struct

from link_reference_static import images
from link_reference_tools import assemble, named_sections, require, run, symbols


def table(data, name, owners):
    row, = named_sections(data, name)
    shoff, = struct.unpack_from("<Q", data, 40)
    flags, addr, off, size, link = struct.unpack_from("<QQQQI", data, row+8)
    require(flags & 0x82 == 0x82, (name, flags))
    require(shoff+64*link in [r for owner in owners for r in named_sections(data, owner)],
            (name, link, owners))
    return row, addr, off, size


def corrupt(ref, data, row, off, inputs):
    for pos, fmt, value, error in [
        (row+40, "I", 0, "link-order"),
        (row+40, "I", 0xffffffff, "link-order"),
        (row+8, "Q", 2, "link-order"),
        (row+32, "Q", 4, "link-order"),
        (off, "I", 99, "observed bytes"),
    ]:
        broken = bytearray(data)
        struct.pack_into("<"+fmt, broken, pos, value)
        Path("wrong-order").write_bytes(broken)
        run(ref, "--audit", "wrong-order", *inputs, failure=error)


def check_link_order(ref, producers):
    # The table records are deliberately emitted in reverse order.
    obj = assemble("order", """
        .global _start
        _start: mov $60,%eax; mov $42,%edi; syscall
        .section aa,"ax",@progbits
        .global first
        first: nop
        .section bb,"ax",@progbits
        .global second
        second: ret
        .section rows,"ao",@progbits,second
        .global field2
        field2: .long 2
        .section rows,"ao",@progbits,first
        .global field1
        field1: .long 1
    """)
    for tool, path in images(ref, producers, "order", [obj], 42):
        data = path.read_bytes()
        row, base, off, size = table(data, "rows", ["aa", "bb"])
        names = symbols(path)
        require(size == 8 and struct.unpack_from("<II", data, off) == (1, 2), (path, "order"))
        require(names["field1"][0] == base and names["field2"][0] == base+4, (path, "labels"))
        if tool == ref:
            shoff, = struct.unpack_from("<Q", data, 40)
            first, = named_sections(data, "aa")
            require(struct.unpack_from("<I", data, row+40)[0] == (first-shoff)//64, path)
        corrupt(ref, data, row, off, [obj])

    # Each selector assigns a distinct owner. Reversing those selectors
    # must also reverse the table, even though its wildcard is unchanged.
    script = Path("order.ld")
    for left, right, expected in [("aa", "bb", (1, 2)), ("bb", "aa", (2, 1))]:
        script.write_text(f"""ENTRY(_start)
            SECTIONS {{
                .code 0x401000 : {{ *(.text) *({left}) *({right}) }}
                table 0x403000 : {{ *(rows) }}
            }}
        """)
        args = ["-T", script, obj]
        for _, path in images(ref, producers, "order-script-"+left, args, 42):
            data = path.read_bytes()
            _, _, off, size = table(data, "table", [".code"])
            require(size == 8 and struct.unpack_from("<II", data, off) == expected, path)

    # Association is directional. Reaching a table does not keep its
    # otherwise unused owner. The live record cannot have a dangling link.
    dangling = assemble("order-dangling", """
        .globl _start
        _start: mov field(%rip),%edi; mov $60,%eax; syscall
        .section aux,"ax",@progbits
        .globl auxowner
        auxowner: nop
        .section rows,"ao",@progbits,auxowner
        .globl field
        field: .long 42
    """)
    images(ref, producers, "order-both-live", ["--gc-sections", "-u", "auxowner", dangling], 42)
    run(ref, "-o", "missing-owner", "--gc-sections", dangling, failure="missing live target")
    require(not Path("missing-owner").exists(), "dangling SHF_LINK_ORDER")
    data = Path(obj).read_bytes()
    shoff, = struct.unpack_from("<Q", data, 40)
    r1, r2 = named_sections(data, "rows")
    for link in [0, 0xffff, (r1-shoff)//64, (r2-shoff)//64]:
        broken = bytearray(data)
        struct.pack_into("<I", broken, r1+40, link)
        Path("bad-order.o").write_bytes(broken)
        run(ref, "-o", "bad-order", "bad-order.o", failure="unsupported allocated section")
        require(not Path("bad-order").exists(), "invalid order association")
    entry = assemble("order-entry", """
        .global _start
        _start: call answer; mov %eax,%edi; mov $60,%eax; syscall
    """)
    for cc in ("gcc", "clang"):
        if not shutil.which(cc):
            continue
        name = "order-" + cc
        run(cc, "-c", "-O2", "-ffunction-sections", "-fno-asynchronous-unwind-tables",
            "-fcf-protection=none", "-fno-pie", "-ffreestanding", "-fpatchable-function-entry=4,2",
            "-o", name+".o", "-x", "c", "-", source="""
                int dead(void) { return 70; }
                __attribute__((noinline)) int answer(void) { return 42; }
            """)
        run("ar", "rcsT", name+".a", name+".o")
        for label, inputs, live in [
            ("all", [entry, name+".o"], ["dead", "answer"]),
            ("gc", ["--gc-sections", entry, name+".a"], ["answer"]),
        ]:
            for _, path in images(ref, producers, name+"-"+label, inputs, 42):
                data = path.read_bytes()
                names = symbols(path)
                owners = [".text", ".text.dead", ".text.answer"]
                _, _, off, size = table(data, "__patchable_function_entries", owners)
                values = tuple(sorted(names[n][0]-2 for n in live))
                require(size == len(values)*8, (path, size, live))
                require(struct.unpack_from("<"+"Q"*len(values), data, off) == values, path)
                require(("dead" in names) == ("dead" in live), (path, "dead owner"))
    print("Link-order table placement, patchable entries, GC and sh_link checks passed")
