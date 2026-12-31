#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Ban `include!` except for build-script output under OUT_DIR.

`include!` pastes another file's tokens into the current one. It hides which
file owns the code, lets one crate reach into another's `src/`, and splices
fragments into expression position where no reader, IDE or rustfmt sees them
as a unit. Share code through a crate (or an ordinary module) instead. The
one allowed form is `include!(concat!(env!("OUT_DIR"), "/file.rs"))`, which
is how Rust exposes code a build script generated.

Uses that predate this check are listed, per file, in
scripts/include-macro-baseline.txt. A file may not gain uses beyond its
baseline count, and a file that is not listed may have none. The baseline only
shrinks: after removing uses, run this script with --update to lower it; the
check fails until you do, so the improvement cannot be lost silently.
--update never raises a count or adds a file.
"""

import argparse
from pathlib import Path
import re

from script_support import files_outside_target, rust_tokens

DIRECTORIES = ("crates", "fuzz", "verification")
BASELINE = Path("scripts/include-macro-baseline.txt")
OPENERS = {"(": ")", "[": "]", "{": "}"}
OUT_DIR = re.compile(r'\A\(\s*"OUT_DIR"\s*\)\Z')


def generated_include(text: str, source: list[tuple[str, int]], index: int) -> bool:
    """Whether tokens from `index` read `concat!(env!("OUT_DIR")` (the literal
    is checked in the raw text, because the tokenizer drops literals)."""
    shape = ["concat", "!", "(", "env", "!", "(", ")"]
    window = source[index:index + len(shape)]
    if [value for value, _ in window] != shape:
        return False
    return bool(OUT_DIR.match(text[window[5][1]:window[6][1] + 1]))


def include_lines(text: str) -> list[int]:
    """Lines of forbidden `include!` invocations, outside comments and literals."""
    # After the identifier we need a bang or the start of a comment
    # or literal that rust_tokens skips (including b, r and c prefixes).
    if "include" not in text or "!" not in text or not re.search(r"""include\b\s*[!/'"brc]""", text):
        return []
    source = rust_tokens(text)
    lines = []
    for index, (value, position) in enumerate(source[:-2]):
        if value != "include" or source[index + 1][0] != "!" or source[index + 2][0] not in OPENERS:
            continue
        # `macro_rules! include` defines a macro rather than invoking one.
        if index >= 2 and source[index - 1][0] == "!" and source[index - 2][0] == "macro_rules":
            continue
        if generated_include(text, source, index + 3):
            continue
        lines.append(text.count("\n", 0, position) + 1)
    return lines


def scan(root: Path) -> dict[str, list[int]]:
    found = {}
    for directory in DIRECTORIES:
        for source in files_outside_target(root / directory, "*.rs"):
            if lines := include_lines(source.read_text("utf-8")):
                found[source.relative_to(root).as_posix()] = lines
    return found


def read_baseline(path: Path) -> dict[str, int]:
    baseline = {}
    if not path.exists():
        return baseline
    for line in path.read_text("utf-8").splitlines():
        if line and not line.startswith("#"):
            count, name = line.split(" ", 1)
            baseline[name] = int(count)
    return baseline


def write_baseline(path: Path, counts: dict[str, int]) -> None:
    header = (
        "# Files that still use include! (count, path), from before\n"
        "# scripts/check-include-macros.py existed. Remove uses; never add lines\n"
        "# or raise counts. Lower it with: scripts/check-include-macros.py --update\n"
    )
    body = "".join(f"{counts[name]} {name}\n" for name in sorted(counts))
    path.write_text(header + body, "utf-8")


def main(root: Path | None = None, update: bool = False) -> int:
    root = root if root is not None else Path(__file__).resolve().parent.parent
    found = scan(root)
    baseline = read_baseline(root / BASELINE)
    errors, stale = [], []
    for name, lines in sorted(found.items()):
        allowed = baseline.get(name, 0)
        if len(lines) > allowed:
            where = ", ".join(map(str, lines))
            errors.append(f"{name}: {len(lines)} include! (baseline {allowed}) at lines {where}")
    for name, allowed in sorted(baseline.items()):
        if len(found.get(name, [])) < allowed:
            stale.append(f"{name}: {len(found.get(name, []))} include! (baseline {allowed})")
    if update and not errors:
        write_baseline(root / BASELINE, {name: len(lines) for name, lines in found.items()})
        stale = []
    for entry in errors + stale:
        print(entry)
    if errors:
        print("include-macros: share code through a crate or module, not include!; "
              'only include!(concat!(env!("OUT_DIR"), ...)) is allowed')
        return 1
    if stale:
        print("include-macros: uses were removed; lower the baseline with "
              "scripts/check-include-macros.py --update")
        return 1
    print("include-macros: OK" + (" (baseline updated)" if update else ""))
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--update", action="store_true",
                        help="lower the baseline to the current counts (never raises one)")
    raise SystemExit(main(update=parser.parse_args().update))
