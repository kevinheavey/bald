"""Demand, resolution and visibility of conditional script definitions."""

from pathlib import Path

from link_reference_script_symbols import symbol_offset
from link_reference_tools import assemble, execute, require, run, symbols


def check_provide(ref, linkers, gnu):
    code = """
        .globl _start
        _start: mov $dft, %edi
        mov $60, %eax
        syscall
    """
    entry = assemble("offer-entry", code)
    weak = assemble("offer-weak", ".weak dft\n" + code)
    actual = assemble("offer-actual", """
        .globl dft, actual
        .set dft, 42
        .set actual, 32
    """)
    secondary = assemble("offer-secondary", """
        .globl dep, picked
        .set dep, 17
        .set picked, 42
    """)
    run("ar", "rcs", "offer.a", actual)
    run("ar", "rcs", "secondary.a", secondary)
    missing = "PROVIDE(ghost = missing);"
    simple = "PROVIDE(dft = 24); " + missing
    private = "PROVIDE_HIDDEN(dft = 24); HIDDEN(here = 0x410000);"
    script = Path("offer.ld")
    image = Path("offered")
    count = 0

    def compare(source, files, expected, *, family=linkers, value=None, absent=(),
                hidden=(), body="", mode=()):
        nonlocal count
        script.write_text("SECTIONS { .text 0x410000 : { " + body + " *(.text) } " + source + " }")
        args = ["-T", script, *files]
        check = [*mode, *args]
        for linker in [[ref], *family]:
            image.unlink(missing_ok=True)
            run(*linker, "-o", image, *(check if linker == [ref] else args))
            execute(image, expected)
            rows = symbols(image)
            for n, v in dict(dft=expected, **(value or {})).items():
                require(rows[n][0] == v, (linker, args, n, rows))
            for n in ("ghost", "missing", *absent):
                require(n not in rows, (linker, args, n, rows))
            data = image.read_bytes()
            for n in hidden:
                pos = symbol_offset(data, n)
                require(data[pos+4] >> 4 == 0 or data[pos+5] == 2, (linker, n, rows))
            if linker == [ref]:
                run(ref, "--check", image, *check)
                if hidden:
                    pos = symbol_offset(data, hidden[0])
                    require(data[pos+5] == 2, (linker, rows))
                    changed = bytearray(data)
                    changed[pos+5] = 0
                    Path("exposed").write_bytes(changed)
                    run(ref, "--audit", "exposed", *check, failure="visibility mismatch")
            else:
                count += 1
            run(ref, "--audit", image, *check)
            run("strip", "-o", "offered.stripped", image)
            run(ref, "--audit-stripped", "offered.stripped", *check)

    compare(simple, [entry], 24)
    compare(simple, [weak], 24)
    compare(simple, [entry, actual], 42, value={"actual": 32})
    compare(simple, [entry, "offer.a"], 42, value={"actual": 32})
    compare(simple, ["--defsym=dft=36", entry], 36)
    compare(private, [entry], 24, value={"here": 0x410000}, hidden=("dft", "here"))
    gnu_mode = ["--archive-mode=gnu"]
    compare(private, [entry, actual], 42, family=gnu, mode=gnu_mode, hidden=("dft", "here"))
    compare(private, [entry, actual], 42, family=linkers[len(gnu):], hidden=("here",))
    chain = "PROVIDE(dft = dep + 1); PROVIDE(dep = 23); " + missing
    compare(chain, [entry], 24, value={"dep": 23})
    compare(chain, [entry, "secondary.a"], 24, value={"dep": 23}, absent=("picked",),
            family=gnu, mode=gnu_mode)
    compare(chain, [entry, "secondary.a"], 18, value={"dep": 17, "picked": 42},
            family=linkers[len(gnu):])
    compare("PROVIDE(dft = 24); PROVIDE(ghost = dep);", [entry, "secondary.a"], 24,
            absent=("picked", "dep"))
    compare("dft = fallback + 1; PROVIDE(fallback = 23);", [entry], 24, value={"fallback": 23})
    compare("PROVIDE(ghost = 1); dft = DEFINED(ghost) ? 2 : 3;", [entry], 3)
    compare(simple + " PROVIDE(dft = 45);", [entry], 24)
    compare(missing, [entry], 24, body="PROVIDE(dft = ABSOLUTE(24));")
    compare("PROVIDE(dft = missing); " + missing, [entry, actual], 42)
    compare("PROVIDE(dft = 24); PROVIDE(need = 35);", ["-u", "need", entry], 24, value={"need": 35})
    # A later required file cannot reopen a closed group in the reference.
    # Bald's default lazy search does reopen it, so compare GNU modes here.
    compare(simple, ["offer.a", entry], 24, absent=("actual",), family=gnu)
    compare(simple, ["offer.a", entry], 24, absent=("actual",), family=gnu, mode=gnu_mode)
    for bad, reason in [
        ("PROVIDE(. = 123);", "invalid script assignment"),
        ("PROVIDE(ghost = 2 + );", "invalid script assignment"),
        ("PROVIDE(dft = missing);", "unresolved symbol"),
        ("PROVIDE(dft = dep); PROVIDE(dep = dft);", "unsupported script"),
    ]:
        script.write_text("SECTIONS { .text 0x410000 : { *(.text) } " + bad + " }")
        run(ref, "-o", "bad-offer", "-T", script, entry, failure=reason)
        require(not Path("bad-offer").exists(), bad)
    return count
