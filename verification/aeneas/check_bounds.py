"""Check the one Bald lookup modeled at the static-borrow boundary."""

import json
from pathlib import Path
import re
import sys


def check(root, model):
    # Keep the source check narrow. A change in the lookup or the literal
    # alphabet must be reviewed together with the Lean library contract.
    bounds = (root / "crates/bald-elf-replace-resolve/src/bounds.rs").read_text()
    plan = (root / "crates/bald-elf-replace-plan/src/lib.rs").read_text()
    if not re.search(r"pub\(super\) fn data_bound\(name: &\[u8\]\) -> bool \{\s*"
                     r"bald_elf_replace_plan::DATA_BOUNDS\.contains\(&name\)\s*\}", bounds):
        raise ValueError("data_bound is no longer a DATA_BOUNDS membership test")
    rust = re.search(r"pub const DATA_BOUNDS: \[&\[u8\]; \d+\] = \[([^]]+)\];", plan)
    lean = re.search(r"let names := \[([^]]+)\]", model.read_text())
    if not rust or not lean or not re.fullmatch(r'(\s*b"[a-zA-Z_]+"\s*,)+\s*', rust[1]):
        raise ValueError("expected a literal list of data-bound names")
    if re.findall(r'b"([a-zA-Z_]+)"', rust[1]) != json.loads(f"[{lean[1]}]"):
        raise ValueError("Rust and Lean disagree on the set of data-bound names")


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))
