"""Reorder lazy definitions and move their offsets behind inline BSD names."""
from contextlib import chdir
from pathlib import Path
import re

from link_history import History, install
from link_reference_bsd import library
from link_reference_tools import assemble, execute, require, run, symbols
from link_repair_cli import History as Repair


def member(name, symbol, value):
    return assemble(name, f".globl {symbol}; {symbol}: mov ${value},%eax; ret"), symbol


def bsd(work, linker, ref):
    h = History(work, linker, None, prefix=())
    with chdir(work):
        history(h, ref)


def history(h, ref):
    entry = assemble("entry", ".globl _start; _start: call answer; mov %eax,%edi; mov $60,%eax; syscall")
    caller = assemble("answer", ".globl answer; answer: call helper; ret"), "answer"
    archive = Path("lib.a")
    args = ["--gc-sections", entry, archive]
    repair = Repair(ref)
    # Ranlib word size, both candidate bodies, order, extra name bytes, expected route.
    cases = [
        (4, 23, 42, False, 0, "full"),
        (4, 23, 42, False, 0, "null"),
        (4, 25, 42, False, 0, "patch"),
        (4, 25, 44, False, 0, "patch"),
        (4, 25, 44, True, 0, "full"),
        (8, 25, 44, True, 0, "patch"),
        (8, 25, 44, True, 65, "full"),
        (8, 25, 44, True, 65, "null"),
        (8, 26, 49, True, 65, "patch"),
        (4, 26, 49, False, 7, "full"),
        (4, 26, 49, False, 7, "null"),
    ]
    last = None
    for width, a, b, flip, pad, route in cases:
        left = member("first long name", "helper", a)
        right = member("second long name", "helper", b)
        dormant = member("dormant " + "x"*pad, "ignored", 9)
        ordered = [right, left] if flip else [left, right]
        install(archive, library([dormant, *ordered, caller], width))
        value = b if flip else a
        if last is not None:
            run(ref, "--audit", h.out, *args, failure=None if value == last else "observed bytes")
        if route == "null":
            unchanged = h.out.read_bytes()
        fresh = h.work / "fresh"
        fresh.unlink(missing_ok=True)
        for warm, path in [(False, fresh), (True, h.out)]:
            result = h.invoke(args, warm)
            require(result.returncode == 0, result.stderr)
            if warm and route != "full":
                require(f"bald: {route}-link:" in result.stderr, result.stderr)
            else:
                require(re.search(r"bald:\s+write:", result.stderr), result.stderr)
            run(ref, "--audit", path, *args)
            require("ignored" not in symbols(path), "extracted a dormant definition")
            execute(path, value)
        if route == "null":
            require(h.out.read_bytes() == unchanged, "null hit changed the publication")
        execute(repair.edit(args, same=value == last), value)
        last = value
        if width == 8 and route == "full":
            before = h.out.read_bytes()
            install(archive, library([dormant, caller], width))
            for warm in (False, True):
                result = h.invoke(args, warm)
                require(result.returncode > 0 and "undefined symbol: helper" in result.stderr, result)
            require(h.out.read_bytes() == before, "failed archive edit replaced the output")
            repair.reject(args, "unresolved symbol")
    print(f"Checked {len(cases)} BSD archive edits, a refusal and a null retry.")
