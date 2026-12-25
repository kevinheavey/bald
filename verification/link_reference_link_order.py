"""SHF_LINK_ORDER tables follow the order and liveness of their targets."""

from pathlib import Path
import shutil
import struct

from link_reference_static import images
from link_reference_tools import assemble, execute, named_sections, require, run, symbols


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


def flag(path, name, link=None):
    """Set SHF_LINK_ORDER on a section that GNU as cannot mark itself."""
    data = bytearray(Path(path).read_bytes())
    shoff, = struct.unpack_from("<Q", data, 40)
    row, = named_sections(data, name)
    struct.pack_into("<Q", data, row+8, struct.unpack_from("<Q", data, row+8)[0] | 0x80)
    struct.pack_into("<I", data, row+40, 0 if link is None else (next(named_sections(data, link))-shoff)//64)
    Path(path).write_bytes(data)


def check_owners(ref, producers):
    """Owners can be records, empty, zero-filled, thread-local or absent, and
    records can hold code, zeroes or mergeable constants."""
    start = """
        .global _start
        _start: {} mov $60,%eax; mov $42,%edi; syscall
        .section aa,"ax",@progbits
        .global first
        first: nop
        .section bb,"ax",@progbits
        .global second
        second: ret
    """
    cases = {
        # The outer table follows the inner one, which follows the code.
        "chain": ("""
            .section inner,"ao",@progbits,second
            m2: .long 20
            .section inner,"ao",@progbits,first
            m1: .long 10
            .section outer,"ao",@progbits,m2
            .global f2
            f2: .long 2
            .section outer,"ao",@progbits,m1
            .global f1
            f1: .long 1
        """, {"inner": [10, 20], "outer": [1, 2]}),
        "chain-first": ("""
            .section outer,"ao",@progbits,m2
            .global f2
            f2: .long 2
            .section outer,"ao",@progbits,m1
            .global f1
            f1: .long 1
            .section inner,"ao",@progbits,second
            m2: .long 20
            .section inner,"ao",@progbits,first
            m1: .long 10
        """, {"inner": [10, 20], "outer": [1, 2]}),
        "code": ("""
            .section codes,"axo",@progbits,second
            .global f2
            f2: .long 2
            .section codes,"axo",@progbits,first
            .global f1
            f1: .long 1
        """, {}),
        "merge": ("""
            .section rows,"aoM",@progbits,4,second
            .global f2
            f2: .long 2
            .section rows,"aoM",@progbits,4,first
            .global f1
            f1: .long 1
            .section rows,"aoM",@progbits,4,_start
            .long 1
        """, {"rows": [1, 1, 2]}),
        "empty": ("""
            .section void,"a",@progbits
            hollow:
            .section rows,"ao",@progbits,hollow
            .global f1
            f1: .long 1
        """, {"rows": [1]}),
        "zero-owner": ("""
            .section .bss.owner,"aw",@nobits
            zero: .zero 4
            .section wrows,"awo",@progbits,zero
            .global f2
            f2: .long 2
        """, {"wrows": [2]}),
    }
    for name, (rows, tables) in cases.items():
        obj = assemble("owners-"+name, start.format("") + rows)
        # LLD and Bald sort an outer table by the positions that its owners
        # had before the inner table was sorted. GNU ld uses the final ones.
        # All three pool ordered constants and lose the order. They also drop
        # the label of an empty owner, which the audit needs.
        tools = {"merge": [], "empty": [], "code": producers, "zero-owner": producers}.get(name, [t for t in producers if t == "ld.bfd"])
        for tool, path in images(ref, tools, "owners-"+name, [obj], 42):
            data = path.read_bytes()
            names = symbols(path)
            for row, values in tables.items():
                _, _, off, size = table(data, row, [n for n in ("aa", "bb", ".text", "inner", "void", ".bss.owner",
                                                                ".bss", ".rodata")
                                                    if named_sections(data, n)])
                require(list(struct.unpack_from(f"<{size//4}I", data, off)) == values, (path, row))
            if name == "chain":
                bad = bytearray(data)
                struct.pack_into("<II", bad, off, 2, 1)
                Path("owners-swapped").write_bytes(bad)
                run(ref, "--audit", "owners-swapped", obj, failure="observed bytes")
            if name == "code":
                require(names["f1"][0] < names["f2"][0], (path, names))

    # A zero sh_link means no owner. LLD puts such a record last.
    last = assemble("owners-none", start.format("") + """
        .section rows,"a",@progbits
        .global free
        free: .long 3
    """)
    flag(last, "rows")
    owned = assemble("owners-some", """
        .text
        .global other
        other: nop
        .section rows,"ao",@progbits,other
        .global bound
        bound: .long 1
    """)
    for tool, path in images(ref, producers, "owners-none", [last, owned], 42):
        if tool != "ld.bfd":
            names = symbols(path)
            require(names["bound"][0] + 4 == names["free"][0], (path, names))

    zeroes = assemble("owners-zero", start.format("mov r1(%rip),%eax;") + """
        .section zrows,"awo",@nobits,second
        .global r2
        r2: .zero 4
        .section zrows,"awo",@nobits,first
        .global r1
        r1: .zero 8
    """)
    # GNU ld leaves zero-filled records in input order.
    for _, path in images(ref, [t for t in producers if t != "ld.bfd"], "owners-zero", [zeroes], 42):
        names = symbols(path)
        require(names["r1"][0] + 8 == names["r2"][0], (path, names))

    # In a link with TLS the owner's header precedes the ordinary ones.
    local = assemble("owners-tls", start.format("mov $v@tpoff,%rax;") + """
        .section .tdata,"awT",@progbits
        .type v,@tls_object
        v: .long 7
        .section rows,"ao",@progbits,v
        .long 1
        .section rows,"ao",@progbits,w
        .long 2
        .section .tbss,"awT",@nobits
        .type w,@tls_object
        w: .zero 4
    """)
    run(ref, "-o", "owners-tls-ref", local)
    run(ref, "--check", "owners-tls-ref", local)
    execute(Path("owners-tls-ref"), 42)
    data = Path("owners-tls-ref").read_bytes()
    _, _, off, size = table(data, "rows", [".tdata"])
    require(struct.unpack_from("<II", data, off) == (1, 2) and size == 8, "TLS owners")

    # These two kinds keep their own order and format.
    for kind, source in [("array", '.section .init_array,"aw",@init_array\n.quad first'),
                         ("note", '.section .note.x,"a",@note\n.long 4,0,1\n.asciz "abc"')]:
        bad = assemble("owners-"+kind, start.format("") + source)
        flag(bad, ".init_array" if kind == "array" else ".note.x", "aa")
        run(ref, "-o", "owners-bad", bad, failure="unsupported allocated section")
        require(not Path("owners-bad").exists(), kind)


def check_link_order(ref, producers):
    check_owners(ref, producers)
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
    cycle = bytearray(data)
    struct.pack_into("<I", cycle, r2+40, (r1-shoff)//64)
    data = bytes(cycle)
    # The object has no section 0xffff. The other two owners make a cycle.
    for link, reason in [(0xffff, "a loaded section that is a table"), ((r1-shoff)//64, "unsupported allocated section"),
                         ((r2-shoff)//64, "unsupported allocated section")]:
        broken = bytearray(data)
        struct.pack_into("<I", broken, r1+40, link)
        Path("bad-order.o").write_bytes(broken)
        run(ref, "-o", "bad-order", "bad-order.o", failure=reason)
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
