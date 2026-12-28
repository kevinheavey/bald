#!/usr/bin/env python3
"""Print Bald's plain leaf crates, with the number of tests in each.

A plain leaf crate is a library without dependencies on any target whose code, comments
aside, matches none of the patterns below and has no `&mut` in a struct.
"""
import re
import tomllib
from pathlib import Path

BALD = Path(__file__).resolve().parent.parent.parent
HARD = re.compile(
    r"\bunsafe\b|\*const |\*mut |std::simd|std::arch|core::arch|\basm!|extern \"C\"|\bmmap\b|\bdyn\b|\bAtomic|\bthread::|\brayon\b"
)
FIELDS = re.compile(r"struct \w+(?:<[^>]*>)?\s*[{(]([^})]*)[})]")


def leaf_crates():
    found = []
    for crate in sorted((BALD / "crates").iterdir()):
        if not (crate / "src/lib.rs").exists():
            continue
        manifest = tomllib.loads((crate / "Cargo.toml").read_text())
        if any(table.get("dependencies") for table in [manifest, *manifest.get("target", {}).values()]):
            continue
        sources = [f.read_text() for f in sorted((crate / "src").rglob("*.rs"))]
        code = re.sub(r"//.*|(forbid|deny)\(unsafe_code\)", "", "\n".join(sources))
        if HARD.search(code) or any(re.search(r"&('\w+ )?mut ", f) for f in FIELDS.findall(code)):
            continue
        tests = [f.read_text() for f in (crate / "tests").rglob("*.rs")]
        lines = sum(len(s.splitlines()) for s in sources)
        found.append((crate.name, lines, sum(s.count("#[test]") for s in sources + tests)))
    return found


if __name__ == "__main__":
    for name, lines, tests in leaf_crates():
        print(f"{name}\t{lines}\t{tests}")
