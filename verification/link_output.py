"""Debug information, symbol tables and metadata options in static output."""

import argparse
from contextlib import chdir
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zlib

from link_reference_tools import check_static, compare_file, require, run, static_link, static_producers, strict


MAIN = """
struct pair { int x, y; };
static struct pair p = {1, 2};
__thread int tls = 4;
extern int counter;
int add(int, int);
__attribute__((noreturn)) static void leave(int code) {
  __asm__ volatile("syscall" :: "a"(60), "D"(code));
  __builtin_unreachable();
}
__attribute__((noinline)) static int total(struct pair *q) {
  int sum = add(q->x, q->y);
  return sum + counter;
}
void _start(void) { __asm__("and $-16, %rsp"); leave(total(&p)); }
"""
MATH = """
#define SCALE(x) ((x) * 2)
int counter = 8;
static inline int helper(int a) { int doubled = SCALE(a); return doubled; }
int add(int a, int b) { return helper(a) + b; }
int unused(int a) { return helper(a) + 1; }
"""
EXIT = 12
# GDB prints source positions, types, locals, inlined frames and macros.
SESSION = ["break helper", "run", "backtrace", "info locals", "up", "info args", "up", "print *q", "print counter",
           "ptype struct pair", "finish", "info line add", "continue"]


def tool(name):
    path = shutil.which(name)
    require(path, f"{name} is needed for this test")
    return path


def debug(path, commands):
    args = [tool("gdb"), "-nx", "-q", "-batch", "-ex", "set debuginfod enabled off", "-ex", "set width 0",
            "-ex", "set disable-randomization on"]
    for c in commands:
        args += ["-ex", c]
    p = subprocess.run([*args, f"./{path}"], capture_output=True, text=True, timeout=60,
                       env=dict(os.environ, LC_ALL="C"))
    # Linkers may place code and data at different addresses.
    text = re.sub(r"0x[0-9a-f]+", "ADDR", p.stdout + p.stderr)
    return re.sub(r"process \d+", "process", text)


def headers(path):
    rows = {}
    for m in re.finditer(r"^\s*\[\s*\d+\]\s+(\S+)\s+([A-Z_]+)\s+\S+\s+\S+\s+(\S+)\s+\S+\s([A-Za-z ]{4})",
                         run("readelf", "-SW", path), re.M):
        rows[m[1]] = (m[2], int(m[3], 16), m[4].split())
    return rows


def table(path):
    """Name, type, binding, visibility and section name of every symbol."""
    names = dict(re.findall(r"^\s*\[\s*(\d+)\]\s+(\S+)", run("readelf", "-SW", path), re.M))
    rows = []
    for line in run("readelf", "-sW", path).split(".symtab")[-1].splitlines():
        m = re.match(r"\s*\d+:\s+\S+\s+\S+\s+(\w+)\s+(\w+)\s+(\w+)\s+(?:\[.*\]\s+)?(\w+)\s*(.*)$", line)
        if m:
            section = names.get(m[4], m[4])
            rows.append((m[5], m[1], m[2], m[3], section.split(".")[1] if section.startswith(".") else section))
    return rows


def warnings(path):
    p = subprocess.run(["readelf", "-w", path], capture_output=True, text=True, timeout=60)
    require(p.returncode == 0 and "arning" not in p.stderr, (path, p.stderr[-2000:]))


def objects(cc, *flags):
    for name, source in (("main", MAIN), ("math", MATH)):
        Path(name + ".c").write_text(source)
        subprocess.run([cc, "-ffreestanding", "-fno-stack-protector", "-fcf-protection=none", "-fno-pic",
                        "-ffunction-sections", *flags, "-c", name + ".c"], check=True)
    return ["main.o", "math.o"]


def link(ref, out, *args):
    Path(out).unlink(missing_ok=True)
    text = run(*static_link(ref), "-o", out, *args)
    if "--build-id=0x01-02ab" in args:
        # The stages that `LinkReferenceMain` checks only take an ID of whole words.
        compare_file(ref, out, "-static", *args)
    else:
        check_static(ref, out, *args)
    return text


def execute(path, expected=EXIT):
    require(subprocess.run([f"./{path}"], timeout=10).returncode == expected, path)


def debugging(ref, producers, cc, flags):
    inputs = objects(cc, *flags)
    link(ref, "lean", *inputs)
    execute("lean")
    warnings("lean")
    transcript = debug("lean", SESSION)
    for part in ("helper (a=1)", "{x = 1, y = 2}", "main.c:", "exited with code 014"):
        require(part in transcript, (part, transcript))
    lines = run("readelf", "--debug-dump=info", "lean").count("DW_TAG_")
    symbols = [s for s in table("lean") if s[1] in ("FUNC", "OBJECT", "TLS", "FILE")]
    for name, command in producers.items():
        run(*command, "-o", name, *inputs)
        require(debug(name, SESSION).replace(name, "lean") == transcript, (name, "different GDB session"))
        require(run("readelf", "--debug-dump=info", name).count("DW_TAG_") == lines, name)
        theirs = [s for s in table(name) if s[1] in ("FUNC", "OBJECT", "TLS", "FILE") and s[0]]
        require(sorted(theirs) == sorted(s for s in symbols if s[0]),
                (name, set(theirs) ^ {s for s in symbols if s[0]}, len(theirs), len(symbols)))


def stripping(ref, producers):
    inputs = objects("gcc", "-g")
    kinds = {
        "all": ["-s"], "debug": ["-S"], "locals": ["-x"], "keep": ["--discard-none"],
        "long": ["--strip-debug", "--discard-all"], "both": ["-S", "-s"],
    }
    for name, flags in kinds.items():
        link(ref, name, *flags, *inputs)
        execute(name)
        mine = headers(name)
        for label, command in producers.items():
            run(*command, "-o", "other", *flags, *inputs)
            theirs = headers("other")
            for test in (lambda k: k.startswith(".debug"), lambda k: k == ".symtab"):
                require(any(map(test, mine)) == any(map(test, theirs)), (name, label, mine.keys(), theirs.keys()))
            if ".symtab" in mine:
                require({s[0] for s in table(name) if s[1] == "FUNC"} ==
                        {s[0] for s in table("other") if s[1] == "FUNC"}, (name, label))
    # A changed symbol table is not our output.
    strict(ref, "right", "--discard-none", *inputs)
    data = bytearray(Path("right").read_bytes())
    data[headers_offset(data)] ^= 1
    Path("wrong").write_bytes(data)
    run(ref, "--check", "wrong", "--discard-none", *inputs, failure="differs from the reference output")


def headers_offset(data):
    """The first byte of the string table for symbols."""
    from link_reference_tools import symbol_table
    return symbol_table(bytes(data))[2] + 1


def compression(ref, producers):
    for flag in ("-gz=none", "-gz=zlib", "-gz=zlib-gnu"):
        inputs = objects("gcc", "-g3", flag)
        link(ref, "plain", *inputs)
        link(ref, "packed", "--compress-debug-sections=zlib", *inputs)
        plain, packed = headers("plain"), headers("packed")
        require("C" not in "".join(plain[".debug_info"][2]) and "C" in "".join(packed[".debug_info"][2]), packed)
        require(packed[".debug_info"][1] < plain[".debug_info"][1], "no smaller")
        info = [run("readelf", "--debug-dump=info", p) for p in ("plain", "packed")]
        require(info[0] == info[1], "different debug information")
        for path in ("plain", "packed"):
            execute(path)
            warnings(path)
            require("helper (a=1)" in debug(path, ["break helper", "run"]), path)
        # Another implementation of the format must agree about the contents.
        run("objcopy", "--decompress-debug-sections", "packed", "opened")
        for name in plain:
            if name.startswith(".debug"):
                run("objcopy", "--dump-section", f"{name}=a", "plain", "ignored")
                run("objcopy", "--dump-section", f"{name}=b", "opened", "ignored")
                require(Path("a").read_bytes() == Path("b").read_bytes(), name)
    run(*static_link(ref), "-o", "bad", "--compress-debug-sections=zstd", *inputs, failure="zstd")
    require(zlib.decompress(zlib.compress(b"x")) == b"x", "zlib")


def identity(ref, producers):
    inputs = objects("gcc", "-g")
    seen = {}
    for style, size in (("", 20), ("=sha1", 20), ("=fast", 8), ("=md5", 16), ("=uuid", 16), ("=0x01-02ab", 3), ("=none", 0)):
        flag = "--build-id" + style
        link(ref, "ident", flag, *inputs)
        execute("ident")
        # `readelf -n` cannot read a note with an odd size at the end of its section.
        found = re.search(rb"\x04\0{3}(.)\0{3}\x03\0{3}GNU\0", Path("ident").read_bytes(), re.S)
        m = found and Path("ident").read_bytes()[found.end():][:found[1][0]].hex()
        require((len(m)//2 if m else 0) == size, (style, m))
        if m:
            require("NOTE" in run("readelf", "-lW", "ident"), "no note segment")
        seen[style] = m
        if style != "=uuid":
            first = Path("ident").read_bytes()
            link(ref, "ident", flag, *inputs)
            require(Path("ident").read_bytes() == first, "output is not deterministic")
    require(seen["=0x01-02ab"] == "0102ab" and seen[""] == seen["=sha1"], seen)
    # The ID covers everything in the file, including the debug information.
    Path("main.c").write_text(MAIN + "/* */ struct other { int z; } other;")
    run("gcc", "-ffreestanding", "-fno-stack-protector", "-fcf-protection=none", "-fno-pic",
        "-ffunction-sections", "-g", "-c", "main.c")
    link(ref, "ident", "--build-id", *inputs)
    require(seen[""] not in run("readelf", "-nW", "ident"), "same ID for another program")
    strict(ref, "right", "--build-id", *inputs)
    data = bytearray(Path("right").read_bytes())
    at = data.index(b"\x04\0\0\0\x14\0\0\0\x03\0\0\0GNU\0") + 16
    data[at] ^= 1
    Path("wrong").write_bytes(data)
    run(ref, "--check", "wrong", "--build-id", *inputs, failure="reference")


def collected(ref, producers):
    """Debug entries of removed functions must not match any address."""
    inputs = objects("gcc", "-g", "-O2")
    link(ref, "small", "--gc-sections", *inputs)
    execute("small")
    warnings("small")
    require("unused" not in {s[0] for s in table("small")}, "kept an unused function")
    text = debug("small", ["info line unused", "break add", "run"])
    require(re.search(r"Breakpoint 1, add \(a=(a@entry=)?1, b=", text), text)


WRAPPED = """
int __real_add(int, int);
int __wrap_add(int a, int b) { return __real_add(a, b) + 20; }
"""


def wrapping(ref, producers):
    inputs = objects("gcc", "-g")
    Path("wrap.c").write_text(WRAPPED)
    run("gcc", "-ffreestanding", "-fno-stack-protector", "-fcf-protection=none", "-fno-pic", "-g", "-c", "wrap.c")
    Path("libmath.a").unlink(missing_ok=True)
    run("ar", "rcs", "libmath.a", "math.o")
    for args in ([*inputs, "wrap.o"], ["main.o", "wrap.o", "libmath.a"]):
        for flags in (["--wrap=add"], ["--wrap", "add"]):
            link(ref, "wrapped", *flags, *args)
            execute("wrapped", EXIT+20)
            for command in producers.values():
                run(*command, "-o", "other", *flags, *args)
                execute("other", EXIT+20)


def mapping(ref, producers):
    inputs = objects("gcc", "-g")
    link(ref, "mapped", "-Map=out.map", *inputs)
    text = Path("out.map").read_text()
    addresses = {name: int(value, 16) for value, name in re.findall(r"^ {16}(0x[0-9a-f]+) {2,}(\w+)$", text, re.M)}
    for line in run("nm", "mapped").splitlines():
        value, kind, name = line.split()
        if kind in "TDB" and name != "tls":  # nm shows the offset in the TLS block
            require(addresses.get(name) == int(value, 16), (name, value, addresses))
    require("math.o" in text and ".text" in text, text)
    require(run(*static_link(ref), "-o", "again", "-M", *inputs).strip() == text.strip(), "different map on standard output")


def relocation_values(path):
    """Compute each emitted x86-64 relocation, and compare it with the file."""
    import struct
    data = Path(path).read_bytes()
    table = struct.unpack_from("<Q", data, 40)[0]
    count = struct.unpack_from("<H", data, 60)[0]
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, table+64*i) for i in range(count)]
    checked = 0
    for s in sections:
        if s[1] != 4 or s[2] & 2:
            continue
        symbols, target = sections[s[6]], sections[s[7]]
        require(symbols[1] == 2, "relocations need the full symbol table")
        for p in range(s[4], s[4]+s[5], 24):
            where, kind, index, addend = struct.unpack_from("<QIIq", data, p)
            width = {1: 8, 2: 4, 4: 4, 10: 4, 11: 4, 24: 8}.get(kind)
            require(width or kind in (0, 17, 21), f"unexpected relocation type {kind}")
            if width is None or kind == 0:
                continue
            value = struct.unpack_from("<Q", data, symbols[4]+24*index+8)[0]
            field = target[4] + where - target[3]
            expected = (value+addend-(where if kind in (2, 4, 24) else 0)) % 2**(8*width)
            require(int.from_bytes(data[field:field+width], "little") == expected, (path, hex(where), kind))
            checked += 1
    return checked


def emitting(ref, producers):
    for cc, flags in (("gcc", ["-g"]), ("gcc", ["-g", "-O2", "-fPIC"]), ("clang", ["-g", "-O1"])):
        inputs = objects(cc, *flags, *(["-fpic"] if "-fPIC" in flags else []))
        for option in ("-q", "--emit-relocs"):
            link(ref, "relocs", option, *inputs)
            execute("relocs")
            require(relocation_values("relocs") > 20, "too few relocations")
    run(*static_link(ref), "-o", "bad", "-q", "-s", *inputs, failure="--strip-all with --emit-relocs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path)
    args = parser.parse_args()
    ref = args.reference.resolve(strict=True)
    producers = static_producers(args.bald and args.bald.resolve(strict=True))
    if lld := shutil.which("ld.lld"):
        producers["lld"] = [lld]
    with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
        for cc in ("gcc", "clang"):
            for flags in (["-gdwarf-5", "-O0"], ["-gdwarf-4", "-O0"]):
                debugging(ref, producers, cc, flags)
        for check in (stripping, compression, identity, collected, wrapping, mapping, emitting):
            check(ref, producers)
    print("Lean debug information, GDB sessions, symbols, strip, compression, build IDs, --wrap, -Map and --emit-relocs passed")


if __name__ == "__main__":
    main()
