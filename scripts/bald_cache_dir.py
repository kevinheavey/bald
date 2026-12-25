#!/usr/bin/env python3
"""Print the directory holding an output's default Bald relink cache.

The same rule as `bald_default_cache::default_cache_directory` (a test there
checks the two agree): an output under a directory with a `CACHEDIR.TAG`
file within eight levels (Cargo's `target/`), or in a directory of Cargo's
beside its `.cargo-lock`, keeps its cache beside it, in
`.<name>.bald-cache.d`; any other output's is in the user's cache directory,
`<root>/bald/links/<FNV-1a of the absolute path>-<name's first 48 characters>`.
The root is `BALD_INTERNAL_USER_CACHE`, else `XDG_CACHE_HOME`, else
`~/.cache` (`LOCALAPPDATA` on Windows).

    python3 scripts/bald_cache_dir.py OUTPUT...

Benchmark scripts import `default_cache_dir` to clear a cache before a cold
link.
"""

from __future__ import annotations

import os
import sys
from pathlib import Path


def _absolute(output: str | os.PathLike[str]) -> Path:
    """`std::path::absolute`: lexical; on POSIX it keeps `..` and drops `.`."""
    if os.name == "nt":
        return Path(os.path.abspath(output))
    path = os.fspath(output)
    if not path.startswith("/"):
        path = os.getcwd() + "/" + path
    parts = [part for part in path.split("/") if part not in ("", ".")]
    return Path("/" + "/".join(parts))


def _root() -> Path | None:
    value = os.environ.get("BALD_INTERNAL_USER_CACHE")
    if value:
        return Path(value) if os.path.isabs(value) else None
    if os.name == "nt":
        value = os.environ.get("LOCALAPPDATA")
        root = Path(value) if value else None
    else:
        value = os.environ.get("XDG_CACHE_HOME")
        home = os.environ.get("HOME")
        root = Path(value) if value else (Path(home) / ".cache" if home else None)
    return root if root is not None and root.is_absolute() else None


def _tagged(parent: Path) -> bool:
    above = [parent, *parent.parents]
    return any((directory / "CACHEDIR.TAG").is_file() for directory in above[:8]) or any(
        (directory.parent / lock).is_file() for directory in above[:4] if directory.name in ("deps", "build", "examples")
        for lock in (".cargo-lock", ".cargo-build-lock"))


def default_cache_dir(output: str | os.PathLike[str]) -> Path | None:
    """The directory Bald keeps `output`'s default relink cache in."""
    output = _absolute(output)
    if _tagged(output.parent):
        parent = output.parent
        unit = parent.parent
        # A Cargo build script's out/ directory: the cache lives above it.
        if (parent.name == "out" and unit.parent.parent.name == "build" and len(unit.name) == 16
                and all(c in "0123456789abcdefABCDEF" for c in unit.name)):
            parent = unit
        return parent / f".{output.name}.bald-cache.d"
    root = _root()
    if root is None:
        return None
    digest = 0xCBF29CE484222325
    raw = os.fsencode(str(output)) if os.name != "nt" else str(output).encode("utf-8", "surrogatepass")
    for byte in raw:
        digest = ((digest ^ byte) * 0x100000001B3) & 0xFFFFFFFFFFFFFFFF
    return root / "bald" / "links" / f"{digest:016x}-{output.name[:48]}"


if __name__ == "__main__":
    for argument in sys.argv[1:]:
        print(default_cache_dir(argument) or "")
