"""GNU linkonce selection across files and single-member COMDAT groups."""

from pathlib import Path

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, at, require, run, symbols


def gnu_tools(producers):
    tools = ["ld.bfd"]
    if len(producers) > 1:
        gnu = Path("linkonce-tools/ld.bfd").absolute()
        gnu.parent.mkdir()
        gnu.symlink_to(producers[1].resolve())
        tools.append(gnu)
    return tools


def check_linkonce(ref, producers):
    tools = gnu_tools(producers)
    start = assemble("once-start", """
        .globl _start
        _start: call answer
        mov %eax,%edi
        mov $60,%eax
        syscall
    """)

    def function(obj, value, modern=False, kind="function", extra="", tail=""):
        section = ('.text.answer,"axG",@progbits,answer,comdat' if modern else
                   '.gnu.linkonce.t.answer,"ax",@progbits')
        return assemble(obj, f"""
            .section {section}
            .globl answer
            .type answer,@{kind}
            {extra}
            answer: mov ${value},%eax; ret
            {tail}
        """)

    first = function("once-first", 42)
    second = function("once-second", 13)
    modern = function("once-group", 17, modern=True)
    pair = function("once-pair", 77, tail="""
        .section .gnu.linkonce.r.answer,"a",@progbits
        .quad missing
    """)
    other = function("once-other", 19, kind="object")
    run("ar", "rcsT", "once.a", first, second)
    cases = [
        ("old", [first, second], 42), ("reversed", [second, first], 13),
        ("modern", [first, modern], 42), ("old-last", [modern, first], 17),
        ("name", [first, other], 42), ("pair", [second, pair], 13),
        ("collected", ["--gc-sections", modern, first], 17),
        ("archive", ["once.a"], 42),
        ("whole", ["--whole-archive", "once.a", "--no-whole-archive"], 42),
    ]
    for case, extra, expected in cases:
        inputs = [start, *extra]
        for tool, path in images(ref, tools, "once-"+case, inputs, expected):
            stripped(ref, path, inputs)
            if case == "old" and tool == ref:
                data = bytearray(path.read_bytes())
                data[at(data, symbols(path)["answer"][0])+1] ^= 1
                Path("once-damaged").write_bytes(data)
                run(ref, "--audit", "once-damaged", *inputs, failure="observed bytes")

    # Bald also drops an orphan when the winning function came from
    # a single-member COMDAT. GNU ld can keep the table in this case.
    inputs = [start, modern, pair]
    for _, path in images(ref, tools[1:], "once-orphan", inputs, 17):
        stripped(ref, path, inputs)

    # Suffix equality with a COMDAT is insufficient if the shape differs.
    for i, opts in enumerate([dict(kind="object"), dict(extra=".hidden answer"),
                              dict(extra=".globl extra_alias; extra_alias:")]):
        different = function(f"once-mismatch-{i}", 81, modern=True, **opts)
        # The second legacy copy and the second physical group lose
        # before their symbol sets could participate in a mixed match.
        for extra in ([first, different], [first, other, different],
                      [different, modern, first], [first, different, modern]):
            inputs = [start, *extra]
            run(ref, "-o", "duplicate", *inputs, failure="duplicate definition")
            for tool in tools:
                mode = [] if tool == "ld.bfd" else ["--no-incremental"]
                run(tool, *mode, "-o", "duplicate", *inputs,
                    failure="multiple definition" if not mode else "duplicate symbol")
    run(ref, "-o", "invalid", start, pair, failure="unresolved symbol")

    # The same suffix in different families need not denote the same object.
    data_start = assemble("once-use", """
        .globl _start
        _start:
        mov writable(%rip),%edi
        add constant(%rip),%edi
        add empty(%rip),%edi
        mov $60,%eax
        syscall
    """)
    data = []
    for i in range(2):
        data.append(assemble(f"once-storage-{i}", f"""
            .section .gnu.linkonce.d.values,"aw",@progbits
            .globl writable
            writable: .long {20+i}
            .section .gnu.linkonce.r.values,"a",@progbits
            .globl constant
            constant: .long 22
            .section .gnu.linkonce.b.values,"aw",@nobits
            .globl empty
            empty: .zero 4
        """))
    for _, path in images(ref, tools, "once-families", [data_start, *data], 42):
        require(len({symbols(path)[n][0] for n in ["writable", "constant", "empty"]}) == 3, path)
    print("GNU linkonce names, companions, archive extraction and COMDAT twins passed")
