"""Compare GNU-only, System V-only and combined ELF lookup tables."""

import argparse
from contextlib import chdir
from pathlib import Path
import struct
import tempfile

from dyn_hash_native import sectionless
from link_dynamic import observe, sections
from link_dynamic_code import API, build, execute
from link_dynamic_exit import INTEGER, START, PIE, DSO, compare
from link_dynamic_objects import link
from link_dynamic_versions import LOOKUP
from link_reference_tools import assemble, require, run


STYLES = ["gnu", "sysv", "both"]


def inspect(path, style):
    raw = path.read_bytes()
    sec = sections(raw)
    p, n = sec[".dynamic"]
    tags = dict(struct.iter_unpack("<QQ", raw[p:p+n]))
    for label, tag, enabled in [(".hash", 4, style != "gnu"), (".gnu.hash", 0x6ffffef5, style != "sysv")]:
        require((tag in tags) == (label in sec) == enabled, (path, label, style))
    return sec


def damage(ref, path, args, style, sec):
    for label, offset in [(".gnu.hash", 28), (".hash", 8)]:
        if label not in sec:
            continue
        raw = bytearray(path.read_bytes())
        raw[sec[label][0]+offset] ^= 2
        Path("wrong.so").write_bytes(raw)
        run(ref, "--check", "wrong.so", *args, failure="incomplete dynamic hash")
    alternate = "sysv" if style == "gnu" else "gnu"
    run(ref, "--check", path, *args, "--hash-style", alternate, failure="dynamic publication differs")


def check_stripped(ref, path, start, obj, flags, tool):
    path.parent.mkdir()
    build(tool, ref, path, ["--hash-style=gnu", *flags, obj])
    sec = inspect(path, "gnu")
    image = sectionless(path.read_bytes())
    # Some producers leave the section header stride in place.
    if ".gnu.version" in sec:
        image[58] = 64
    path.write_bytes(image)
    app = path.parent/"app"
    args = [*PIE, start, path]
    link(ref, app, args)
    execute(app, False)
    fixed = path.parent/"again"
    run(ref, "--repair", app, "-o", fixed, *args)
    require(fixed.read_bytes() == app.read_bytes(), "inconsistent replay for a sectionless input")
    fixed.unlink()

    def reject(off, data, error):
        bad = bytearray(image)
        bad[off:off+len(data)] = data
        path.write_bytes(bad)
        run(ref, "--check", app, *args, failure=error)
        run(ref, "--repair", app, "-o", fixed, *args, failure=error)
        require(not fixed.exists(), "published despite invalid symbol inventory")

    p, n = sec[".dynamic"]
    tags = {struct.unpack_from("<Q", image, i)[0]: i+8 for i in range(p, p+n, 16)}
    for off in (58, 60, 62):
        reject(off, b"\x01", "inconsistent sectionless header")
    reject(40, b"\x01", "invalid section header table")
    reject(tags[11], b"\x10", "invalid sectionless symbol boundary")
    sym, size = sec[".dynsym"]
    reject(sym+size-24, bytes(24), "invalid sectionless symbol boundary")
    addr, = struct.unpack_from("<Q", image, tags[6])
    reject(tags[6], struct.pack("<Q", addr+8), "invalid sectionless symbol boundary")
    g, n = sec[".gnu.hash"]
    reject(g+n-4, bytes([image[g+n-4] ^ 1]), "incomplete mixed hash tables")
    reject(g+4, bytes([255])*4, "invalid GNU hash dimensions")
    reject(g, bytes([255])*4, "invalid sectionless symbol boundary" if g < sym else "unmapped hash table")
    reject(tags[0x6ffffef5], struct.pack("<Q", addr+size-1), "invalid sectionless symbol boundary")
    path.write_bytes(image)


def stripped_providers(ref, tools, lib, start):
    plain = assemble("plain", """
.text
.globl op
.type op,@function
op: mov $42,%eax
    ret
.size op,.-op
""")
    call = assemble("plain-call", """
.text
.globl _start
_start:
    call op@PLT
    mov %eax,%edi
    mov $60,%eax
    syscall
""")
    for name, tool in tools:
        check_stripped(ref, Path(name+"-ver")/API, start, lib, DSO, tool)
        check_stripped(ref, Path(name+"-plain")/API, call, plain, ["-shared", "-soname", API], tool)


def test(ref, tools):
    Path("api.map").write_text("API_1 {}; API_2 {} API_1;\n")
    lib = assemble("lib", INTEGER)
    # The PIE has several undefined imports but no hashed definitions.
    start = assemble("caller", START+"\n.hidden _start")
    stripped_providers(ref, tools, lib, start)
    for i, style in enumerate(STYLES):
        d = Path(style)
        d.mkdir()
        args = ["--hash-style="+style, *DSO, lib]
        link(ref, d/API, args)
        run(ref, "--check", d/API, "--hash-style", "sysv", *args)
        sec = inspect(d/API, style)
        damage(ref, d/API, args, style, sec)
        observe(d/API, LOOKUP, "14 7\n20 1\n14 7")
        other = STYLES[(i+1) % len(STYLES)]
        flags = ["--hash-style="+other, "-z", "relro", *PIE, start, d/API]
        link(ref, d/"app", flags)
        sec = inspect(d/"app", other)
        if ".gnu.hash" in sec:
            require(sec[".gnu.hash"][1] == 28, "expected empty GNU bucket")
        execute(d/"app", False)
        for name, tool in tools:
            alt = d/name
            alt.mkdir()
            build(tool, ref, alt/API, ["--hash-style="+other, *DSO, lib])
            build(tool, ref, alt/"app", ["--hash-style="+style, "-z", "relro", *PIE, start, alt/API])
            inspect(alt/API, other)
            inspect(alt/"app", style)
            compare(ref, alt/"app", flags, alt/API)
            execute(alt/"app", False)
    run(ref, "-o", "bad", "--hash-style=bad", *DSO, lib, failure="expected sysv, gnu or both")
    # An empty provider has only STN_UNDEF. It must still be loadable.
    obj = assemble("private", ".data\n.globl a\n.hidden a\na: .quad 42")
    for style in STYLES:
        out = Path("empty-"+style+".so")
        link(ref, out, ["-shared", "-soname", out, "--hash-style", style, obj])
        sec = inspect(out, style)
        require(sec[".dynsym"][1] == 24, "expected one null symbol")
        observe(out, "print(hasattr(lib, 'a'))", "False")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve()
    tools = [("bfd", "ld.bfd"), ("lld", "ld.lld"), ("lean", ref)]
    if args.bald:
        tools.append(("bald", args.bald.resolve()))
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        test(ref, tools)
    print("Lean hash styles passed sectionless providers, empty suffix, alias lookup, versioned calls and damaged-table checks")


if __name__ == "__main__":
    main()
