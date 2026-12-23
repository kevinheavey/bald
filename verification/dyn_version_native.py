"""Check hidden globals and version nodes from Bald, GNU ld and Lean."""

import argparse
import ctypes
from pathlib import Path
import struct
import subprocess
import tempfile

from link_dynamic import sections
from link_dynamic_scope import execute
from link_reference_tools import compare_file, hosted, require, run as command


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
    unversioned = ctypes.c_uint64.in_dll(handle, "bar")
    if (old.contents.value, new.contents.value, default.value, unversioned.value) != (11, 22, 22, 33):
        raise RuntimeError(f"unexpected version binding in {path}")


HOST = """
#include <dlfcn.h>
long bar = 42;
int main(void) {
    void *h = dlopen("plugin.so", RTLD_NOW);
    if (!h) return 1;
    long **p = dlsym(h, "selected");
    if (!p || *p != &bar) return 2;
    int result = **p;
    return dlclose(h) ? 3 : result;
}
"""


def lean_outputs(ref, obj, directory):
    """Check our own links in both flavors, and return the one like GNU ld."""
    client = directory / "client.o"
    command("gcc", "-fPIC", "-c", "-x", "c", "-", "-o", client,
            source="extern long bar; long *selected = &bar;")
    host, code = directory / "host", directory / "host.o"
    command("gcc", "-O2", "-fPIE", "-c", "-x", "c", "-", "-o", code, source=HOST)
    command(ref, "-o", host, *hosted("-E", code))
    tool = Path(ref).with_name("SystemLinkRunMain")
    empty, other = directory / "empty", directory / "empty.o"
    command("gcc", "-fPIE", "-c", "-x", "c", "-", "-o", other, source="int main(void) { return 0; }")
    command(ref, "-o", empty, *hosted("-E", other))
    for flavor in ["ld.lld", "ld.bfd"]:
        script = directory / "lean.map"
        script.write_text(SCRIPT.replace(" B A;", " B;") if flavor == "ld.lld" else SCRIPT)
        path = directory / ("lean-"+flavor+".so")
        args = ["-z", "now", "-shared", "-soname", path.name, "--version-script", script, obj]
        command(ref, "--flavor", flavor, "-o", path, *args)
        compare_file(ref, path, "--flavor", flavor, *args)
        # The hidden global cannot satisfy a bare link-time request.
        # An open plugin can still get bar from the executable.
        plugin = directory / "plugin.so"
        request = ["-shared", "-soname", plugin.name, client, path]
        command(ref, "--flavor", flavor, "-o", directory / "bad.so", "-z", "defs", *request,
                failure="undefined reference to `bar'")
        command(ref, "--flavor", flavor, "-o", plugin, *request)
        compare_file(ref, plugin, "--flavor", flavor, *request)
        opened = command(tool, "opens", f"--host={host}", f"--with={path}", "--flavor", flavor, *request)
        require("Found 1 names" in opened, opened)
        command(tool, "opens", f"--host={empty}", f"--with={path}", "--flavor", flavor, *request,
                failure="incompatible host definition")
        execute(host, env={"LD_LIBRARY_PATH": str(directory.resolve())})
        plugin.unlink()
        # Clearing just bit 15 leaves a legal global index but changes
        # whether a bare static request may pick the row.
        image = bytearray(path.read_bytes())
        start, size = sections(image)[".gnu.version"]
        slot, = [p for p in range(start, start+size, 2) if struct.unpack_from("<H", image, p)[0] == 0x8001]
        image[slot+1] = 0
        changed = directory / "changed.so"
        changed.write_bytes(image)
        compare_file(ref, changed, "--flavor", flavor, *args, failure="missing or ambiguous export `bar@")
        observe(path)
    return path


def run(linker, directory, ref):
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
    replays = [paths]
    if ref:
        # In LLD's flavor our own links also name the parents of versions, unlike LLD.
        replays.append([*paths[:2], lean_outputs(ref, obj, directory)])
    for files in replays:
        subprocess.run(["lean", "-DwarningAsError=true", "--run",
                        "verification/DynVersionReplay.lean", *files], check=True)
    print("Validated hidden globals, symbol aliases, weak flags and ordered version parents")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--reference", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(args.linker, Path(tmp), args.reference)
