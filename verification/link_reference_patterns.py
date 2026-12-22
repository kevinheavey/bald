"""Compare exact, prefix and general patterns across the same live inputs."""

from pathlib import Path
import shutil

from link_reference_tools import assemble, execute, require, run, symbols


def check_patterns(ref, linkers):
    obj = assemble("patterns", """
        .globl _start
        _start: mov result(%rip),%edi
            mov $60,%eax
            syscall
        .section .data.az2.end,"aw"
        .globl zed
        zed: .long 1
        .section .data.aX4.end,"aw"
        .globl extra
        extra: .long 2
        .section .data.a1.end,"aw"
        .globl short
        short: .long 3
        .section .data.ax1.end,"aw"
        .globl first
        first: .long 4
        .section .data.ax1.more.end,"aw"
        .globl second
        second: .long 5
        .section .data.bad,"aw"
        .globl unused
        unused: .long 9
        .section "app-result","aw"
        .globl result
        result: .long 42
    """)
    script = Path("patterns.ld")
    args = ["--gc-sections", "-T", script, obj]
    family = list(linkers)
    if lld := shutil.which("ld.lld"):
        family.append([lld, "-static", "--build-id=none", "-e", "_start"])
    source = """
    ENTRY(_start)
    SECTIONS {
        .text 0x401000 : { *(.text) }
        "packed-data" 0x402000 : {
            KEEP(*(SORT_BY_NAME(.data.a?[1-3].end)))
            KEEP(*(.data.a*1*.end))
            KEEP(*(.data.a[!x-z]4.end))
            *("app-result")
        }
        extent = SIZEOF("packed-data");
        ASSERT(extent == 24, "all patterns matched")
    }
    """
    script.write_text(source)
    for i, linker in enumerate([[ref], *family]):
        path = Path(f"patterns-{i}")
        run(*linker, "-o", path, *args)
        execute(path, 42)
        table = symbols(path)
        require("unused" not in table and table["extent"][0] == 24, (linker, table))
        for j, name in enumerate(["first", "zed", "short", "second", "extra", "result"]):
            require(table[name][0] == 0x402000 + 4*j, (linker, name, table))
        if i == 0:
            run(ref, "--check", path, *args)
        run(ref, "--audit", path, *args)
        data = bytearray(path.read_bytes())
        data[40:48] = bytes(8)
        data[58:64] = bytes(6)
        Path("patterns-bare").write_bytes(data)
        run(ref, "--audit-stripped", "patterns-bare", *args)
    for bad in [".data.[z-a]", ".data.[", ".data.[]"]:
        script.write_text(source.replace(".data.a?[1-3].end", bad))
        run(ref, "-o", "bad-pattern", *args, failure="unsupported script")
        require(not Path("bad-pattern").exists(), bad)
    return len(family)
