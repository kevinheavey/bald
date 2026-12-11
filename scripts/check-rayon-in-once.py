#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Keep Rayon work out of lazy-cell initializers.

A Rayon worker that waits inside `join` or `scope` runs other queued tasks
on the same thread. If it waits while initializing a `OnceLock` (or a
`LazyLock`, `Once` or `get_or_init` of any kind), a stolen task that reads
the same cell waits on the lock the worker holds, and the link hangs at
0% CPU: `bald-dso-definitions` did so on 2026-12-11, linking against
libstdc++.

So an initializer may not start parallel work itself. Build the value
before the parallel region that reads it, build it on one thread inside
the lock, or fill it without a lock. A site where nothing else can reach the
cell while it initializes (a `std::cell::OnceCell`, or a cell only one task
can see) says why on the line before the call:

    // rayon-in-once: <why no other task can wait on this cell>

This sees only parallel calls written in the initializer itself, not ones
in the functions it calls: those need the same care, unchecked.
"""

import re
from pathlib import Path

from script_support import files_outside_target

INIT = re.compile(r"\.(get_or_init|get_or_try_init|call_once|call_once_force)\s*\(|\bLazyLock::new\s*\(")
PARALLEL = re.compile(r"\b(par_[a-z_]+|into_par_iter|par_bridge)\b|\brayon::(join|scope|in_place_scope|spawn)\b")
ANNOTATION = "// rayon-in-once:"


def argument_end(text: str, start: int) -> int:
    """The index of the parenthesis closing the call that opens at `start`."""
    depth = 0
    for index in range(start, len(text)):
        if text[index] == "(":
            depth += 1
        elif text[index] == ")":
            depth -= 1
            if depth == 0:
                return index
    return len(text)


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    found = []
    for source in files_outside_target(root / "crates", "*.rs"):
        text = source.read_text("utf-8")
        if "par_" not in text and "rayon::" not in text:
            continue
        lines = text.split("\n")
        for call in INIT.finditer(text):
            opening = text.index("(", call.start())
            body = text[opening : argument_end(text, opening)]
            parallel = PARALLEL.search(body)
            if not parallel:
                continue
            number = text.count("\n", 0, call.start()) + 1
            before = lines[max(0, number - 4) : number - 1]
            if any(ANNOTATION in line for line in before):
                continue
            found.append(f"{source.relative_to(root)}:{number}: {parallel.group(0)} inside {call.group(0).strip('.( ')}")
    for entry in found:
        print(entry)
    if found:
        print("rayon-in-once: parallel work in a lazy-cell initializer can hang the link; see scripts/check-rayon-in-once.py")
        return 1
    print("rayon-in-once: OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
