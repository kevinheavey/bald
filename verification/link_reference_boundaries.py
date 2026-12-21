"""Read generated boundary symbols and their uses at each producer's own layout."""

from pathlib import Path
import struct

from link_reference_static import images, symbol_position
from link_reference_tools import assemble, at, execute, require, run, symbols


def from_loads(blob):
    table, = struct.unpack_from("<Q", blob, 32)
    count, = struct.unpack_from("<H", blob, 56)
    rows = [struct.unpack_from("<II6Q", blob, table+56*i) for i in range(count)]
    loads = [row for row in rows if row[0] == 1]
    [header] = [p[3] for p in loads if p[2] == 0 and p[5] >= 64]
    text = max(p[3]+p[6] for p in loads if p[1] & 1)
    data = max(p[3]+p[5] for p in loads if p[5])
    bss = next((p[3]+p[5] for p in loads if p[1] & 2 and p[6] > p[5]), data)
    end = max(p[3]+p[6] for p in loads)
    return {
        "__ehdr_start": header, "__executable_start": header,
        "etext": text, "_etext": text, "edata": data, "_edata": data,
        "__bss_start": bss, "end": end, "_end": end,
    }


def check_boundaries(ref, producers):
    start = assemble("bounds", """
        .global _start, bounds, scratch
        _start: lea __ehdr_start(%rip),%rsi
                movzbl 1(%rsi),%edi
                lea bounds(%rip),%rax
                lea scratch(%rip),%rcx
                mov $60,%eax; syscall
        .data
        bounds: .quad __ehdr_start, __executable_start, etext, _etext, edata, _edata
                .quad __bss_start, end, _end
        .bss
        scratch: .space 17
    """)
    args = ["--gc-sections", start]
    for tool, path in images(ref, producers, "bounds", args, ord("E")):
        blob = bytearray(path.read_bytes())
        pos = at(blob, symbols(path)["bounds"][0])
        run("strip", "--strip-all", "-o", "without-bounds", path)
        run(ref, "--audit-stripped", "without-bounds", *args)
        for i, (name, expected) in enumerate(from_loads(blob).items()):
            slot = symbol_position(blob, name)
            value, size = struct.unpack_from("<QQ", blob, slot+8)
            stored, = struct.unpack_from("<Q", blob, pos+8*i)
            require(value == expected == stored and size == 0, (tool, name, value, stored, expected))
            if tool == ref:
                require(struct.unpack_from("<H", blob, slot+6)[0] == 0xfff1, (name, "not absolute"))
            bad = blob.copy()
            bad[slot+8] ^= 1
            Path("wrong-boundary").write_bytes(bad)
            run(ref, "--audit", "wrong-boundary", *args, failure="stale linker-defined symbol")
            if tool == ref:
                run(ref, "--check", "wrong-boundary", *args, failure="image does not satisfy")
        bad = blob.copy()
        bad[pos] ^= 1
        Path("wrong-boundary").write_bytes(bad)
        for mode in ["--audit", "--audit-stripped"]:
            run(ref, mode, "wrong-boundary", *args, failure="observed bytes")
        if tool == ref:
            # The header alias requires file offset zero to be mapped.
            bad = blob.copy()
            struct.pack_into("<Q", bad, struct.unpack_from("<Q", blob, 32)[0]+8, 1)
            Path("unmapped-header").write_bytes(bad)
            run(ref, "--audit", "unmapped-header", *args, failure="ELF header is not mapped")

    # Moving initialized data and BSS must move the generated values.
    Path("bounds.ld").write_text("""SECTIONS {
      . = 0x420000;
      .text : { *(.text) }
      . = 0x530000;
      .data : { *(.data) }
      .bss : { *(.bss) }
    }""")
    script = ["-T", "bounds.ld", *args]
    [(tool, shifted)] = images(ref, [], "bounds-script", script, ord("E"))
    for name, value in from_loads(shifted.read_bytes()).items():
        require(symbols(shifted)[name][0] == value, (name, "stale script placement"))
    run(ref, "--check", shifted, *args, failure="image does not satisfy")

    # A weak request must never quietly become zero. __etext is a GNU
    # alias that is absent from some other linkers.
    weak = assemble("bounds-weak", """
        .global _start
        .weak __ehdr_start, _end, etext, __etext
        _start: lea __ehdr_start(%rip),%rsi
                movzbl 1(%rsi),%edi
                mov $60,%eax; syscall
                .quad _end, etext, __etext
        .bss
        .global scratch
        scratch: .space 3
    """)
    images(ref, ["ld.bfd"], "bounds-weak", [weak], ord("E"))

    # Some default scripts round _end up to a fresh page with no data
    # segment. It then disagrees with the last mapped byte.
    code = assemble("bounds-code", """
        .global _start
        .weak _end
        _start: mov $_end,%edi; test %edi,%edi; setne %dil
                mov $60,%eax; syscall
    """)
    images(ref, [], "bounds-code", [code], 1)
    run("ld.bfd", "-static", "--build-id=none", "-o", "bounds-gnu", code)
    end = from_loads(Path("bounds-gnu").read_bytes())["_end"]
    mismatch = symbols("bounds-gnu")["_end"][0] != end
    run(ref, "--audit", "bounds-gnu", code, failure="stale linker-defined symbol" if mismatch else None)
    # Force the same synthesis pass to see input winners, archive
    # definitions and a user assignment. It may supply only the header.
    uses = assemble("bounds-user", """
        .global _start
        _start: lea __ehdr_start(%rip),%rsi
                mov $etext,%edi
                mov $60,%eax; syscall
    """)
    provider = assemble("bounds-provider", ".globl etext; etext=42")
    run("ar", "rcsT", "bounds.a", provider)
    for case, winner in enumerate([provider, "bounds.a", "--defsym=etext=42"]):
        args = [uses, winner, "--gc-sections"]
        path = Path(f"bounds-override-{case}")
        run(ref, "-o", path, *args)
        execute(path, 42)
        run(ref, "--check", path, *args)
        run(ref, "--audit", path, *args)
        require(symbols(path)["etext"][0] == 42, (case, "overwritten definition"))
    run(ref, "-o", "bounds-forced", "-u", "_end", uses)
    require(symbols("bounds-forced")["_end"][0] == from_loads(Path("bounds-forced").read_bytes())["_end"],
            "missing forced boundary")
    run(ref, "-o", "rejected", uses, "-u", "absent", failure="unresolved symbol")
    require(not Path("rejected").exists(), "missing ordinary symbol left an image")
    print("Lean static ELF boundary symbols, precedence and relocation checks passed")
