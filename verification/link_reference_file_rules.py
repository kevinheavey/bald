"""File selectors follow physical object slots through ordered extraction."""

from pathlib import Path
import shutil

from link_reference_tools import assemble, execute, require, run, symbols


def check_file_rules(ref, linkers, gnu):
    entry = assemble("file-entry", """
        .globl _start
        _start: mov beta(%rip),%edi
            mov $60,%eax
            syscall
    """)

    def unit(stem, name, value, extra=""):
        return assemble("file-" + stem, f"""
            .section .data.cell,"aw"
            .globl {name}
            {name}: .long {value}
            {extra}
            .section .data.unused,"aw"
            .globl {name}_dead
            {name}_dead: .long 99
        """)

    first = unit("a", "aa", 11)
    second = unit("b", "bb", 22)
    b = unit("beta", "beta", 42, ".quad gamma")
    c = unit("gamma-long-name", "gamma", 19)
    unused = unit("never", "never", 77)
    script = Path("file-rules.ld")
    count = 0
    case = 0

    def compare(source, files, layout, family, mode=()):
        nonlocal count, case
        case += 1
        script.write_text(source)
        args = ["--gc-sections", "-T", script, *files]
        for i, linker in enumerate([[ref], *family]):
            out = Path(f"file-rules-{case}-{i}")
            run(*linker, "-o", out, *(mode if not i else ()), *args)
            execute(out, 42)
            table = symbols(out)
            require(not any(k.endswith("_dead") for k in table), (files, table))
            for name in ["aa", "bb", "beta", "gamma", "never"]:
                if name in layout:
                    require(table[name][0] == 0x403000 + layout[name], (linker, name, table, source))
                else:
                    require(name not in table, (linker, name, table))
            if not i:
                run(ref, "--check", out, *mode, *args)
            run(ref, "--audit", out, *mode, *args)
            data = bytearray(out.read_bytes())
            data[40:48] = bytes(8)
            data[58:64] = bytes(6)
            Path("file-bare").write_bytes(data)
            run(ref, "--audit-stripped", "file-bare", *mode, *args)
        count += len(family)
        return args

    template = """SECTIONS {
        .text 0x401000 : { *(.text*) }
        .rw 0x403000 : {
            FIRST
            KEEP(file-?.o(.data.cell))
            *(.data.cell)
        }
    }"""
    for archive, flags in [("regular.a", "rcs"), ("thin.a", "rcsT")]:
        # The initial request pulls beta before gamma, opposite to disk order.
        run("ar", flags, archive, unused, c, b)
        source = template.replace("FIRST", "KEEP(*.a:file-gamma*.o(.data.cell))")
        layout = dict(gamma=0, aa=4, bb=8, beta=12)
        files = [entry, first, second, archive]
        args = compare(source, files, layout, linkers)
        script.write_text(source.replace("file-gamma*", "file-beta"))
        run(ref, "--audit-stripped", "file-bare", *args, failure="uncaught exception")
        compare(source, [entry, first, "--start-group", archive, "--end-group", second], layout, linkers)
        compare(source, [entry, first, second, "--whole-archive", archive], layout, linkers)
        compare(source.replace("KEEP(*.a:", "LONG(7) KEEP(*.a:"),
                files, {k: v+4 for k, v in layout.items()}, linkers)
    files = [entry, first, second, "regular.a"]
    # Both searches load beta before gamma. The selector leaves both
    # to the trailing wildcard, which must preserve that order.
    extracted = dict(bb=0, aa=4, beta=8, gamma=20)
    lazy = linkers[len(gnu):]
    for rule in ["EXCLUDE_FILE(*-a.o *.a:*) *(.data.cell)",
                 "*(EXCLUDE_FILE(*-a.o *.a:*) .data.cell)", "file-b.o(.data.cell)"]:
        source = template.replace("FIRST", "KEEP(" + rule + ")")
        compare(source, files, extracted, gnu, ["--archive-mode=gnu"])
        compare(source, files, extracted, lazy)
    # No file guards. This uses the lowering path without origin labels.
    plain = template.replace("FIRST", "").replace("file-?.o", "*")
    family = lazy.copy()
    if lld := shutil.which("ld.lld"):
        family.append([lld, "-static", "--build-id=none", "-e", "_start"])
    for archive in ["regular.a", "thin.a"]:
        compare(plain, [entry, first, second, archive], dict(aa=0, bb=4, beta=8, gamma=20), family)
    # A selector without KEEP still chooses a live input. An orphan of
    # the same spelling inserted before it cannot take that occurrence.
    script.write_text("""SECTIONS {
        .text 0x401000 : { *(.text*) }
        .data 0x403000 : { file-a.o(.data.cell) }
        .last 0x404000 : { file-beta.o(.data.cell) }
        .tail : { *(.data.unused) }
    }""")
    args = ["--gc-sections", "-u", "aa", "-u", "bb", "-T", script, entry, first, second, b, c]
    out = Path("file-orphan")
    run(ref, "-o", out, *args)
    run(ref, "--audit", out, *args)
    execute(out, 42)
    table = symbols(out)
    require([table[n][0] for n in ["aa", "bb", "gamma", "beta"]] ==
            [0x403000, 0x403004, 0x403008, 0x404000], table)
    # A qualified KEEP retains just one otherwise dead contribution.
    selective = template.replace("FIRST", "KEEP(file-b.o(.data.cell))").replace(
        "KEEP(file-?.o(.data.cell))", "KEEP(*.a:file-beta.o(.data.cell))")
    compare(selective, files, dict(bb=0, beta=4, gamma=16), linkers)
    for malformed in ["*(EXCLUDE_FILE() .data.cell)", "*(EXCLUDE_FILE(foo))",
                      "a:b:c(.data.cell)", "KEEP(EXCLUDE_FILE(a) )"]:
        script.write_text(template.replace("FIRST", malformed))
        run(ref, "-o", "file-invalid", "-T", script, *files, failure="unsupported script")
        require(not Path("file-invalid").exists(), malformed)
    return count
