"""Find the unwind information of the inputs in files from several linkers.

Each file and the Lean linker's own link of the same command must have every frame, exception
table and class descriptor of the inputs, and then an unwinder does the same in both. The programs
also run. Changed copies must be refused, with the reason that belongs to the change.
"""

import argparse
import struct
import subprocess
import tempfile
from contextlib import chdir
from pathlib import Path

from link_reference_tools import LINKS, compare_linked, require, run, unwind_linked

CXX = """
#include <cstdio>
#include <stdexcept>
#include <string>
struct Base { virtual ~Base() {} int a = 1; };
struct Left : virtual Base { int b = 2; };
struct Right : virtual Base { int c = 3; };
struct Both : Left, Right { int d = 4; };
struct Plain { int z; };
struct Second : Plain, Both {};
struct Mine : std::runtime_error { using std::runtime_error::runtime_error; };
__attribute__((noinline)) void raise(int n) {
  std::string s(n, 'x');
  if (n == 1) throw 42;
  if (n == 2) throw Both();
  if (n == 3) throw Mine("mine");
  if (n == 4) throw Second();
  if (n == 5) throw std::out_of_range("r");
}
int run() {
  int sum = 0;
  for (int i = 0; i < 6; i++) {
    try { try { raise(i); } catch (const Mine &) { sum += 100; throw; } }
    catch (int k) { sum += k; }
    catch (Base &b) { sum += b.a; }
    catch (std::logic_error &) { sum += 7; }
    catch (const std::exception &) { sum += 3; }
    catch (...) { sum += 1000; }
  }
  return sum;
}
"""
MAIN = "int run(); int main() { return run() != 154; }"
# Folding joins the first two functions, whose exception tables are equal.
TWINS = """
struct Guard { int *p; ~Guard() { ++*p; } };
int raise_it(int);
int one(int n) { int a = 0; { Guard g{&a}; raise_it(n); } return a; }
int two(int n) { int a = 0; { Guard g{&a}; raise_it(n); } return a; }
int raise_it(int n) { if (n == 7) throw n; return n; }
int main() {
  int bad = one(1) != 1 || two(1) != 1;
  try { one(7); bad = 1; } catch (int n) { bad |= n != 7; }
  try { two(7); bad = 1; } catch (int n) { bad |= n != 7; }
  return bad;
}
"""
RUST = """
use std::panic::catch_unwind;
struct Drops(&'static str);
impl Drop for Drops { fn drop(&mut self) { if self.0.is_empty() { std::process::abort() } } }
fn check(n: u32) -> u32 { let _d = Drops("x"); if n == 3 { panic!("three") } n }
fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let sum: u32 = (0..5u32).map(|i| catch_unwind(|| check(i)).unwrap_or(9)).sum();
    assert_eq!(sum, 16);
}
"""


def works(path):
    p = subprocess.run([Path(path).resolve()], capture_output=True, timeout=20)
    require((p.returncode, p.stdout, p.stderr) == (0, b"", b""), (path, p))


def same(ref, path, functions, classes):
    compare_linked(ref, path)
    result = unwind_linked(ref, path)
    words = result.split()
    require(words[:2] == ["Both", "unwind"] and int(words[2]) >= functions and int(words[9]) >= classes, (path, result))


def section(path, name):
    """The position, address and size of a section."""
    for row in run("readelf", "-SW", path).splitlines():
        fields = row.replace("[ ", "[").split()
        if len(fields) > 6 and fields[1] == name:
            return int(fields[4], 16), int(fields[3], 16), int(fields[5], 16)
    raise AssertionError((path, name))


def symbol(path, name):
    for row in run("nm", "-S", path).splitlines():
        fields = row.split()
        if len(fields) == 4 and fields[3] == name:
            return int(fields[0], 16)
    raise AssertionError((path, name))


class Frames:
    """The search table of a file, and the record of a function."""

    def __init__(self, path):
        self.data = Path(path).read_bytes()
        self.table, self.at, size = section(path, ".eh_frame_hdr")
        self.frames, self.base, _ = section(path, ".eh_frame")
        self.path = path
        self.count = (size-12)//8

    def record(self, name):
        code = symbol(self.path, name)
        for i in range(self.count):
            start, record = struct.unpack_from("<ii", self.data, self.table+12+8*i)
            if self.at+start == code:
                return self.table+12+8*i, self.frames+self.at+record-self.base
        raise AssertionError(name)


def refuse(ref, path, position, value, reason):
    data = bytearray(Path(path).read_bytes())
    require(data[position:position+len(value)] != value, (path, hex(position), "no change"))
    data[position:position+len(value)] = value
    Path("changed").write_bytes(data)
    unwind_linked(ref, "changed", failure=reason)


def damage(ref, path):
    f = Frames(path)
    data = f.data
    row, record = f.record("_Z5raisei")
    size = struct.unpack_from("<I", data, record)[0]
    header = record+4-struct.unpack_from("<I", data, record+4)[0]
    table, _, _ = section(path, ".gcc_except_table")
    field = record+17
    lsda = field-f.frames+f.base+struct.unpack_from("<i", data, field)[0]
    start = table+lsda-section(path, ".gcc_except_table")[1]
    for position, value, reason in [
        (row+4, struct.pack("<i", struct.unpack_from("<i", data, row+4)[0]+4), "different frame record"),
        (record+size+3, b"\x0b", "different frame record"),
        (header+10, b"\0", "different frame record"),
        (start+4, bytes([data[start+4] ^ 1]), "changed contents"),
        (record+12, struct.pack("<I", struct.unpack_from("<I", data, record+12)[0]+1), "different frame record"),
    ]:
        refuse(ref, path, position, value, reason)


def unused(ref, path):
    """A record of a function that nothing refers to still has to describe an input."""
    f = Frames(path)
    _, record = f.record("unused")
    refuse(ref, path, record+17, b"\x44", "for no function of the inputs")
    refuse(ref, path, record+12, struct.pack("<I", struct.unpack_from("<I", f.data, record+12)[0]+1), "for no function of the inputs")


def test(ref, bald, clang):
    tools = [("bfd", ["-fuse-ld=bfd"]), ("lld", ["-fuse-ld=lld"])] + ([("bald", ["-B./bin/"])] if bald else [])
    for tag, cxx in [("gcc", "g++"), ("clang", clang)]:
        for name, source in [("cxx", CXX), ("main", MAIN), ("twins", TWINS)]:
            run(cxx, "-O2", "-fPIC", "-ffunction-sections", "-x", "c++", "-c", "-", "-o", f"{name}-{tag}.o", source=source)
    run("gcc", "-O2", "-ffunction-sections", "-x", "c", "-c", "-", "-o", "unused.o",
        source='#include <stdio.h>\nint unused(int n) { puts("a"); return puts("b")+n; }')
    count = 0
    for tool, flags in tools:
        for tag in ["gcc", "clang"]:
            objects = [f"cxx-{tag}.o", f"main-{tag}.o"]
            for form in [["-pie"], ["-no-pie"], ["-static-pie"], ["-static"]]:
                path = f"app-{tool}-{tag}{form[0]}"
                run("g++", *flags, *form, "-o", path, *objects)
                works(path)
                same(ref, path, 15, 6)
                count += 1
            path = f"lib-{tool}-{tag}.so"
            run("g++", *flags, "-shared", "-o", path, objects[0])
            same(ref, path, 10, 6)
            count += 1
        run("g++", *flags, "-o", f"gc-{tool}", "-Wl,--gc-sections", "cxx-gcc.o", "main-gcc.o", "unused.o")
        same(ref, f"gc-{tool}", 15, 6)
        run("g++", *flags, "-o", f"unused-{tool}", "cxx-gcc.o", "main-gcc.o", "unused.o")
        same(ref, f"unused-{tool}", 15, 6)
        unused(ref, f"unused-{tool}")
        count += 2
    for tool, flags in tools[1:]:
        path = f"twins-{tool}"
        run("g++", *flags, "-Wl,--icf=all", "-o", path, "twins-gcc.o")
        works(path)
        require(symbol(path, "_Z3onei") == symbol(path, "_Z3twoi"), "nothing was folded")
        same(ref, path, 4, 0)
        count += 1
    damage(ref, "app-bfd-gcc-pie")
    count += rust(ref, tools)
    print(f"Checked unwind information in {count} files")


def rust(ref, tools):
    """Take the link commands from rustc, whose object files go away after it."""
    Path("panic.rs").write_text(RUST)
    keep = Path("keep").resolve()
    Path("linker").write_text(f"""#!/bin/sh
rm -rf {keep}; mkdir {keep}
for a; do
    case $a in *.o) cp "$a" {keep}/; a={keep}/${{a##*/}} ;; /tmp/*rustc*/*.rlib|*/rustc*/raw-dylibs) ;; esac
    printf '%s\\n' "$a"
done > {keep}/arguments
exec gcc "$@"
""")
    Path("linker").chmod(0o755)
    count = 0
    for tool, flags in tools:
        for options in [["-O"], ["-O", "-Cprefer-dynamic", "-Crpath"]]:
            path = Path(f"rust-{tool}-{len(options)}").resolve()
            flags = [f.replace("./", str(Path.cwd())+"/") for f in flags]
            run("rustc", *options, "-Clinker=./linker", *(f"-Clink-arg={f}" for f in flags), "panic.rs", "-o", path, timeout=120)
            works(path)
            LINKS[path] = Path.cwd(), ("gcc", *(keep/"arguments").read_text().splitlines())
            same(ref, path, 1, 0)
            unwind_linked(ref, path, "--panics")
            count += 1
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("ref", type=Path)
    parser.add_argument("--bald", type=Path)
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    bald = args.bald.resolve() if args.bald else None
    with tempfile.TemporaryDirectory() as root, chdir(root):
        if bald:
            Path("bin").mkdir()
            Path("bin/ld").symlink_to(bald)
        test(args.ref.resolve(), bald, args.clang)


if __name__ == "__main__":
    main()
