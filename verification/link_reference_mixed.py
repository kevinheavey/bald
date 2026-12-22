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


def check_mixed(ref, producers):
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
    print("Mixed groups, interleaved whole archives, demand order and GNU rescans passed")
