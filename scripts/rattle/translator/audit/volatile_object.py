"""Validate archived and linked bytes for the native volatile operations."""
from collections import Counter
from hashlib import sha256
import subprocess

from verified import ROOT, TARGET


def check_archive(native, folder, version, module, symbols):
    if (native["target"] != TARGET or native["rustc"] != version
            or version != subprocess.check_output(["rustc", "-Vv"], text=True).strip()
            or native["requires_review"] is not True or native["undefined"] != [] or native["name"] != "rt_" + module
            or native["definitions"] != {name: "native.o" for name in symbols}
            or set(native["symbols"]) != set(symbols)):
        raise ValueError("changed volatile helper")
    for name, field in [("host.rs", "host_sha256"), ("native.a", "sha256"), ("src/lib.rs", "bindings_sha256")]:
        if sha256((folder / name).read_bytes()).hexdigest() != native[field]:
            raise ValueError(f"changed native input {name}")
    for name, field in [("host", "host_sha256"), ("bindings", "bindings_sha256")]:
        if sha256((ROOT / "src" / module / (name + ".rs.in")).read_bytes()).hexdigest() != native[field]:
            raise ValueError(f"volatile template changed since translation of {name}")


def check_bindings(image, sections, symbols, library, code, *, adapters):
    # Rattle emits a forwarding stub under the original name too. Check
    # the actual code in .text independently of that .rattle.text entry.
    text, = [row for row in map(str.split, sections.splitlines()) if row[1:2] == [".text"]]
    length, start, offset = (int(text[i], 16) for i in (2, 3, 5))
    found = set()
    for name, expected_bytes in code.items():
        adapter = f"{library}::{name}::adapter"
        rows = [row for row in map(str.split, symbols.splitlines()) if row and row[-1] in (name, adapter)]
        expected = [(".text", name), (".rattle.text", name)]
        if adapters:
            expected.append((".rattle.text", adapter))
        if (any(len(row) != 6 or row[1:3] != ["g", "F"] for row in rows)
                or Counter((row[3], row[-1]) for row in rows) != Counter(expected)):
            raise ValueError(f"unexpected native or Rattle binding for {name}")
        native, = [r for r in rows if r[3] == ".text"]
        index = int(native[0], 16) - start
        end = index + int(native[4], 16)
        if (not 0 <= index < end <= length or image[offset+index:offset+end] != expected_bytes
                or index in found):
            raise ValueError(f"changed linked transfer {name}")
        found.add(index)
