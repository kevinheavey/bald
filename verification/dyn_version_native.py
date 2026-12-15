"""Check Bald's GNU and LLD version outputs and a GNU ld reference."""

import argparse
import ctypes
from pathlib import Path
import subprocess
import tempfile


SOURCE = """
.data
.globl va,vb,vc,vd
va: .quad 11
vb: .quad 22
vc: .quad 33
vd: .quad 44
.symver va,foo@A,remove
.symver vb,foo@@B,remove
.symver vc,bar@,remove
.symver vd,test@@C,remove
.section .note.GNU-stack,"",@progbits
"""

SCRIPT = """
A { global: foo; };
B { global: foo; } A;
C { global: test; } B A;
EMPTY {};
"""


def observe(path):
    handle = ctypes.CDLL(str(path))
    lookup = ctypes.CDLL(None).dlvsym
    lookup.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_char_p]
    lookup.restype = ctypes.POINTER(ctypes.c_uint64)
    old = lookup(handle._handle, b"foo", b"A")
    new = lookup(handle._handle, b"foo", b"B")
    default = ctypes.c_uint64.in_dll(handle, "foo")
    if (old.contents.value, new.contents.value, default.value) != (11, 22, 22):
        raise RuntimeError(f"unexpected version binding in {path}")


def run(linker, directory):
    obj = directory / "test.o"
    subprocess.run(["as", "--64", "-o", obj], input=SOURCE, text=True, check=True)
    paths = []
    for mode in ("ld.lld", "ld.bfd", "reference"):
        if mode == "reference":
            driver = "ld.bfd"
        else:
            driver = directory / mode
            driver.symlink_to(linker.resolve())
        script = directory / "versions.map"
        # LLD's dialect accepts a single dependency and omits it on disk.
        script.write_text(SCRIPT.replace(" B A;", " B;") if mode == "ld.lld" else SCRIPT)
        path = directory / f"{mode}.so"
        subprocess.run([driver, "-shared", "--hash-style=both", "-z", "now",
                        "-soname", path.name, f"--version-script={script}",
                        "-o", path, obj], check=True)
        observe(path)
        paths.append(path)
    subprocess.run(["lean", "-DwarningAsError=true", "--run",
                    "verification/DynVersionReplay.lean", *paths], check=True)
    print("Validated hidden globals, symbol aliases, weak flags and ordered version parents")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(args.linker, Path(tmp))
