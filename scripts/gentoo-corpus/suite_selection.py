"""Shared rules for the test runner and optional upstream discovery."""
from pathlib import Path
import json
import re


def restricted(meta: dict[str, str]) -> bool:
    # With USE=test, this common conditional no longer restricts tests.
    rest = re.sub(r"!test\?\s*\(\s*test\s*\)", "", meta.get("RESTRICT", ""))
    return "test" in rest.replace("(", " ").replace(")", " ").split()


def has_tests(meta: dict[str, str]) -> bool:
    flags = {s.lstrip("+-") for s in meta.get("IUSE", "").split()}
    return not restricted(meta) and ("test" in flags or "test" in meta.get("DEFINED_PHASES", "").split())


def read_upstream(path: Path | None, include_make: bool = False, include_links: bool = False) -> dict[str, str]:
    """Use only the exact package versions that were inspected."""
    out = {}
    if path is None:
        return out
    seen = set()
    with path.open() as f:
        for i, line in enumerate(f, 1):
            row = json.loads(line)
            cpv = row["cpv"]
            kind = row["evidence"]
            if kind not in {"linked", "declaration", "make-target", "link-hint"} or cpv in seen:
                raise ValueError(f"{path}:{i} unknown evidence or duplicate package version")
            seen.add(cpv)
            if (kind == "make-target" and not include_make) or (kind == "link-hint" and not include_links):
                continue
            out[cpv] = kind
    return out


def selection(meta: dict[str, str], cpv: str, upstream: dict[str, str]) -> str | None:
    if restricted(meta):
        return None
    if has_tests(meta):
        return "gentoo"
    return upstream.get(cpv)
