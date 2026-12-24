"""Mixed archive groups, rescan boundaries and mandatory input order."""

from pathlib import Path

from link_reference_sections import stripped
from link_reference_static import images
from link_reference_tools import assemble, execute, require, run, symbols


def group(*items):
    return ["--start-group", *items, "--end-group"]


def compare(ref, label, inputs, mode, commands, expected):
    args = [mode, *inputs]
    for i, cmd in enumerate([[ref], *commands]):
        path = Path(f"mixed-{label}-{i}")
        if cmd == [ref]:
            run(ref, "-o", path, *args)
            run(ref, "--check", path, *args)
        else:
            run(*cmd, "-static", "--build-id=none", "-o", path, *inputs)
        execute(path, expected)
        run(ref, "--audit", path, *args)
        stripped(ref, path, args)
        yield path


def nested(ref, producers):
    """Groups inside groups, written out or through a library script.

    GNU ld finishes a pass over a group before it starts again, and closes an
    inner group on each pass. Demand order takes the first definition instead."""
    start = assemble("nest-start", """
        .globl _start
        _start: call a; mov %eax,%edi; mov $60,%eax; syscall
    """)
    members = {
        "caller": "a: jmp c", "chain": "c: jmp x", "early": "x: mov $1,%eax; ret",
        "late": "x: mov $2,%eax; ret", "back": "y: jmp z", "chain2": "c: jmp y",
        "early2": "z: mov $3,%eax; ret", "late2": "z: mov $4,%eax; ret",
    }
    for name, code in members.items():
        obj = assemble("nest-"+name, f".globl {code[0]}\n{code}\n")
        run("ar", "rcs", f"libn-{name}.a", obj)
    run("ar", "rcs", "libn-callers.a", "nest-caller.o", "nest-back.o")
    a, b, c, d = (f"libn-{n}.a" for n in ("caller", "early", "chain", "late"))
    a2, b2, c2, d2 = "libn-callers.a", "libn-early2.a", "libn-chain2.a", "libn-late2.a"
    Path("libn-group.a").write_text(f"/* GNU ld script */\nOUTPUT_FORMAT(elf64-x86-64)\nGROUP ( {b} {c} )\n")
    Path("libn-input.a").write_text(f"INPUT({b} AS_NEEDED({c}))\n")
    Path("libn-outer.a").write_text("SEARCH_DIR(.) GROUP(-ln-group)\n")
    linkers = {"ld.bfd": ["ld.bfd"]}
    for tool in producers:
        linkers[str(tool)] = [tool] if tool == "ld.bfd" else [tool, "--no-incremental"]
    for label, inputs, demand, gnu, others in [
        ("flat", group(a, b, c, d), 1, 2, True),
        ("inner", group(a, *group(b, c), d), 1, 1, False),
        ("rescan", group(a2, *group(c2, b2), d2), 3, 3, False),
        ("last", group(a2, d2, *group(c2, b2)), 4, 4, False),
        ("deep", group(*group(*group(a2), c2), *group(), *group(d2)), 4, 4, False),
        ("script", [a, "libn-group.a", d], 1, 1, True),
        ("script-inner", group(a, "libn-group.a", d), 1, 1, True),
        ("script-input", [a, "libn-input.a", d], 1, 2, True),
        ("script-chain", ["-L.", *group(a, "-ln-outer")], 1, 1, True),
        ("script-whole", [a, "--whole-archive", "libn-group.a", "--no-whole-archive"], 1, 1, True),
    ]:
        args = [start, *inputs]
        for mode, expected in [([], demand), (["--archive-mode=gnu"], gnu)]:
            out = Path(f"nest-{label}-{len(mode)}")
            run(ref, "-o", out, *mode, *args)
            run(ref, "--check", out, *mode, *args)
            run(ref, "--audit", out, *mode, *args)
            execute(out, expected)
        for i, (tool, command) in enumerate(linkers.items()):
            # LLD and Bald reject a literal nested --start-group.
            if tool != "ld.bfd" and not others:
                continue
            out = Path(f"nest-{label}-tool{i}")
            run(*command, "-static", "-o", out, *args)
            execute(out, gnu if tool == "ld.bfd" else demand)
    for text, error in [("GROUP(", "library script"), ("VERSION(x)", "unsupported command"),
                        ("INPUT()", "unsupported command"), ("GROUP(AS_NEEDED(AS_NEEDED(x)))", "unsupported command"),
                        ("INPUT(libn-bad.a)", "depth"), ("OUTPUT_FORMAT(elf32-avr)", "another machine's OUTPUT_FORMAT"),
                        ("OUTPUT_FORMAT(elf32-i386)", "another machine's OUTPUT_FORMAT"),
                        ("INPUT(libn-none.a)", "missing linker input")]:
        Path("libn-bad.a").write_text(text)
        run(ref, "-o", "nest-bad", start, "libn-bad.a", failure=error)
        require(not Path("nest-bad").exists(), text)


def resumed(ref, producers):
    """GNU ld goes on through an archive after the member that it loads.

    The first definition of `value` stands, so the order of loading shows."""
    start = assemble("resume-start", """
        .weak value
        .globl _start
        _start: call middle; mov value(%rip),%edi; mov $60,%eax; syscall
    """)
    members = [assemble("resume-"+name, f"""
        .globl {name}
        {name}: ret
        .weak value
        .data
        value: .long {i}
    """) for i, name in [(1, "before"), (3, "after")]]
    middle = assemble("resume-middle", ".globl middle\nmiddle: call before; call after; ret\n")
    run("ar", "rcs", "libresume.a", members[0], middle, members[1])
    for i, (command, options, expected) in enumerate([
        ([ref], [], 1), ([ref], ["--archive-mode=gnu"], 3), (["ld.bfd"], ["-static"], 3),
        *(([tool, "--flavor", "ld.bfd"], ["-static"], 3) for tool in producers if tool != "ld.bfd"),
    ]):
        out = Path(f"resume-{i}")
        run(*command, "-o", out, *options, start, "libresume.a")
        execute(out, expected)


def check_mixed(ref, producers):
    nested(ref, producers)
    resumed(ref, producers)
    use = assemble("mixed-use", """
        .globl _start
        _start: call answer; mov %eax,%edi; mov $60,%eax; syscall
    """)
    answer = assemble("mixed-answer", """
        .globl answer
        answer: call helper; add $2,%eax; ret
    """)
    helper = assemble("mixed-helper", """
        .globl helper
        helper: mov $40,%eax; ret
    """)
    other = assemble("mixed-other", """
        .globl answer
        answer: mov $12,%eax; ret
    """)
    extra = assemble("mixed-extra", """
        .section .rodata
        .globl kept
        kept: .long 1
    """)
    dormant = assemble("mixed-dormant", """
        .globl dormant
        dormant: jmp missing
    """)
    for archive, members in [
        ("libmixed.a", [helper, answer, dormant]), ("libfirst.a", [helper, dormant]),
        ("libsecond.a", [answer]), ("libother.a", [other]), ("libcaller.a", [use, extra]),
    ]:
        run("ar", "rcs", archive, *members)
    run("ar", "rcsT", "libmixed-thin.a", helper, answer, dormant)
    run("ar", "rcS", "libwhole.a", use, extra)

    for label, inputs in [
        ("regular", group(use, answer, helper)),
        ("empty", [*group(), use, *group(), "libmixed.a", *group()]),
        ("empty-whole", [*group("--whole-archive"), "libwhole.a", "--no-whole-archive", "libmixed.a"]),
        ("before", group("libmixed.a", use)),
        ("between", group("libfirst.a", use, "libsecond.a")),
        ("after", group(use, "libmixed.a")),
        ("thin", ["--gc-sections", *group("libmixed-thin.a", use)]),
        ("search", ["-L", ".", *group("-l", "mixed", use)]),
        ("end", [*group("libfirst.a", use, "libsecond.a"), "libother.a"]),
        ("two", [*group(use, "libsecond.a"), *group(extra, "libfirst.a")]),
        ("inside", group("libmixed.a", "--whole-archive", "libwhole.a", "--no-whole-archive")),
        ("outside", ["--whole-archive", *group("libwhole.a"), "--no-whole-archive", "libmixed.a"]),
        ("switch", ["--whole-archive", *group("libcaller.a", "--no-whole-archive", "libmixed.a")]),
    ]:
        for tool, output in images(ref, producers, "mixed-"+label, inputs, 42):
            table = symbols(output)
            require("dormant" not in table and "answer" in table and "helper" in table, (tool, label, table))
            if label in ("inside", "outside", "switch", "two", "empty-whole"):
                require("kept" in table, (tool, label, table))
            if label in ("between", "thin"):
                stripped(ref, output, inputs)

    # Script patterns identify the physical archive members even
    # when extraction order is different from the directory order.
    script = Path("group-origin.ld")
    script.write_text("""
        GROUP(libfirst.a mixed-use.o libsecond.a)
        SECTIONS {
            .text 0x401000 : {
                mixed-use.o(.text)
                libfirst.a:mixed-helper.o(.text)
                libsecond.a:mixed-answer.o(.text)
                *(.text*)
            }
        }
    """)
    for tool, output in images(ref, producers, "mixed-script", ["-T", script], 42):
        table = symbols(output)
        require(table["_start"][0] < table["helper"][0] < table["answer"][0], (tool, table))

    # The GNU first scan reaches the later archive before rescanning
    # the earlier one. Demand order pulls the earlier answer immediately.
    inputs = group("libmixed.a", use, "libother.a")
    images(ref, [p for p in producers if p != "ld.bfd"], "mixed-demand", inputs, 42)
    bfd = [["ld.bfd"]]
    lld = []
    for tool in producers:
        if tool != "ld.bfd":
            gnu = Path("mixed-gnu/ld.bfd")
            gnu.parent.mkdir()
            gnu.symlink_to(tool.resolve())
            bfd.append([gnu, "--no-incremental"])
            lld.append([tool, "--no-incremental", "--fortran-common"])
    for out in compare(ref, "map", inputs, "--archive-mode=gnu", bfd, 12):
        require("helper" not in symbols(out), (out, "rescanned too soon"))

    # COMMON upgrades depend on the provider's original position.
    tentative = assemble("mixed-tentative", """
        .comm store,4,4
        .globl _start
        _start: mov store(%rip),%edi; mov $60,%eax; syscall
    """)
    value = assemble("mixed-value", """
        .data
        .globl store
        .type store,@object
        .size store,4
        store: .long 42
    """)
    run("ar", "rcs", "mixed-value.a", value)
    for i, items in enumerate([group("mixed-value.a", tentative), group(tentative, "mixed-value.a")]):
        images(ref, [p for p in producers if p != "ld.bfd"], "mixed-common-"+str(i), items, 0)
        for out in compare(ref, f"gnu-{i}", items, "--archive-mode=gnu", bfd, 42):
            require(symbols(out)["store"][1] == "D", out)
        for out in compare(ref, f"fortran-{i}", items, "--fortran-common", lld, 42*i):
            require(symbols(out)["store"][1] == ("D" if i else "B"), out)

    # A balanced empty group leaves the surrounding default archive
    # search unchanged, including a dependency on an earlier library.
    for suffix, args in [
        ("plain", [use, "libfirst.a", "libsecond.a"]),
        ("empty", [use, "libfirst.a", *group(), "libsecond.a"]),
    ]:
        run(ref, "-o", "mixed-search-"+suffix, *args)
        run(ref, "--check", "mixed-search-"+suffix, *args)
        run(ref, "-o", "forward-only", "--archive-mode=gnu", *args, failure="unresolved symbol")
    require(Path("mixed-search-plain").read_bytes() == Path("mixed-search-empty").read_bytes(),
            "an empty group interrupted the ordinary search")

    # A previously pulled strong member is not suppressed by a later
    # duplicate. A later input cannot reopen a closed group.
    for i, (inputs, error) in enumerate([
        (group(use, "libmixed.a", other), "duplicate definition"),
        ([*group("libmixed.a", extra), use], "unresolved symbol"),
        (group(use, "--whole-archive", "libmixed.a", "--no-whole-archive"), "unresolved symbol"),
        (group(use, "libwhole.a"), "index"),
    ]):
        path = Path(f"mixed-bad-{i}")
        run(ref, "-o", path, *inputs, failure=error)
        require(not path.exists(), path)
    print("Mixed and nested groups, library scripts, interleaved whole archives, demand order and GNU rescans passed")
