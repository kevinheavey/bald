"""Compare what a program does not run with a link plan: build IDs, debug
information, symbols, separate debug files and link maps.

Files of the reference, GNU ld, LLD and Bald are accepted. Each damaged file has
to be rejected, and the message has to name the part that is wrong. Status 1
stands for a wrong file, and 2 for something that the checker cannot handle.
"""

import argparse
import binascii
from concurrent.futures import ThreadPoolExecutor
import hashlib
import itertools
import os
from pathlib import Path
import random
import shutil
import struct
import subprocess
import tempfile

from link_reference_tools import driver_arguments, require, run
from system_link import Bench, CXX, SORT, START, WORK, compile_all

ENTRY = """
extern int f(int);
__attribute__((noinline)) int pass(int value) {return f(value) - 7;}
int unused(int value) {return f(value) * 3;}
void _start(void) {
    long rc=pass(2);
    __asm__ volatile ("syscall"::"a"(60L),"D"(rc):"rcx","r11","memory");
    __builtin_unreachable();
}
"""
CALLEE = """
__attribute__((noinline)) int add(int value) {return value + 5;}
int f(int value) {return add(value);}
"""
MULTI = """
static inline int twice(int x){ volatile int y = x; return y * 2; }
__attribute__((noinline)) static int first(int x) {return twice(x)+5;}
__attribute__((noinline)) static int second(int x) {return twice(x)-3;}
int _start(int x) {return first(x)+second(x);}
"""
BARE = ["-ffreestanding", "-fno-pie", "-ffunction-sections", "-O1", "-fno-stack-protector", "-fcf-protection=none"]
PLAIN = ["-static", "-e", "_start"]


def rows(data):
    """Name, type, flags, address, offset, size, link, info, alignment and entry
    size of each section, and the position of its header."""
    at, = struct.unpack_from("<Q", data, 40)
    count, names = struct.unpack_from("<HH", data, 60)
    found = [(*struct.unpack_from("<IIQQQQIIQQ", data, at+64*i), at+64*i) for i in range(count)]
    start = found[names][4]
    return [(data[start+r[0]:data.index(0, start+r[0])].decode(), *r[1:]) for r in found]


def section(data, name):
    row, = [r for r in rows(data) if r[0] == name]
    return row


def span(data, name):
    row = section(data, name)
    return row[4], row[4]+row[5]


def symbol(data, name):
    """The value and position of a row of the symbol table."""
    start, stop = span(data, ".symtab")
    names, _ = span(data, ".strtab")
    for p in range(start, stop, 24):
        at = names+struct.unpack_from("<I", data, p)[0]
        if data[at:data.index(0, at)] == name.encode():
            return struct.unpack_from("<Q", data, p+8)[0], p
    raise AssertionError(name)


def refresh(program, debug):
    """The program with the checksum of this debug file."""
    out = bytearray(program)
    _, stop = span(program, ".gnu_debuglink")
    struct.pack_into("<I", out, stop-4, binascii.crc32(debug))
    return bytes(out)


def flipped(data, at, bit=1):
    out = bytearray(data)
    out[at] ^= bit
    return bytes(out)


def written(data, at, form, value):
    out = bytearray(data)
    struct.pack_into(form, out, at, value)
    return bytes(out)


# How many files one process checks.
BATCH = 64


class Checker:
    def __init__(self, tool, bench, where):
        self.tool, self.bench, self.where, self.serial = tool, bench, where, 0
        self.accepted = self.rejected = 0

    def __call__(self, file, argv, *options, wrong=None, unsupported=None, cwd=None):
        p = subprocess.run([self.tool, *options, str(file), *argv], text=True, capture_output=True, timeout=180, cwd=cwd)
        what = (p.returncode, p.stdout, p.stderr, file, argv, options)
        if wrong is not None:
            require(p.returncode == 1 and p.stderr.startswith("wrong ") and wrong in p.stderr, (wrong, what))
            self.rejected += 1
        elif unsupported is not None:
            require(p.returncode == 2 and p.stderr.startswith("unsupported: ") and unsupported in p.stderr, (unsupported, what))
        else:
            require(p.returncode == 0 and not p.stderr, what)
            self.accepted += 1
        return p.stdout

    def damaged(self, data, argv, *options, wrong, cwd=None):
        """Check changed bytes under the name of a new file."""
        self.serial += 1
        path = self.where/f"damaged{self.serial}"
        path.write_bytes(data)
        self(path, argv, *options, wrong=wrong, cwd=cwd)
        path.unlink()

    def missed(self, good, copies, argv, *options):
        """Check many changed copies of a file that has to be right, in a few processes.
        `copies` has a name, bytes and a needle for each. Return those that are not rejected."""
        def batch(number):
            some = copies[number:number+BATCH]
            paths = [self.where/f"copy{self.serial}-{number+i}" for i in range(len(some))]
            for path, (_, data, _) in zip(paths, some):
                path.write_bytes(data)
            args = [self.tool, "--each", str(good), *map(str, paths), "--", *options, "--", *argv]
            p = subprocess.run(args, text=True, capture_output=True, timeout=300)
            lines = [line[3:].split(" ", 1) for line in p.stdout.splitlines() if line.startswith("== ")]
            what = (p.returncode, lines, p.stderr, argv, options)
            require(p.returncode == 0 and not p.stderr and len(lines) == 1+len(some), what)
            require(lines[0] == ["0", ""], what)
            for path in paths:
                path.unlink()
            return [(name, code, text) for (name, _, needle), (code, text) in zip(some, lines[1:])
                    if not (code == "1" and text.startswith("wrong ") and needle in text)]
        self.serial += 1
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            found = [m for part in pool.map(batch, range(0, len(copies), BATCH)) for m in part]
        self.rejected += len(copies)-len(found)
        return found

    def style(self, who):
        return f"--linker={who if who in ('gnu', 'lld') else 'bald'}"


def compression(check, where):
    """Read both sides independently. The changed output is itself a valid frame."""
    plain, packed = where/"plain", where/"packed"
    obj, other = where/"unit.o", where/"other.o"
    run("gcc", *BARE, "-g", "-gdwarf-4", "-c", "-x", "c", "-", "-o", obj, source=MULTI)
    # Cross a block boundary with nonuniform literals and repeated matches.
    extra = where/"bytes"
    extra.write_bytes(b"".join(f"local variable {i} at offset {i%113}\n".encode() for i in range(6000)))
    run("objcopy", "--add-section", f".debug_extra={extra}", obj)
    args = [*PLAIN, str(obj)]
    option = "--compress-debug-sections=zstd"
    run("ld.bfd", *args, "-o", plain)
    run("ld.bfd", option, *args, "-o", packed)
    gnu = "--linker=gnu"
    check(plain, args, gnu)
    check(packed, [option, *args], gnu)
    run(check.bench.linkers["lld"], option, *args, "-o", other)
    check(other, [option, *args], "--linker=lld")
    for style in ("zstd", "zlib", "zlib-gnu"):
        run("objcopy", f"--compress-debug-sections={style}", obj, other)
        check(plain, [*PLAIN, str(other)], gnu)
        run("objcopy", f"--compress-debug-sections={style}", plain, other)
        check(other, args, gnu)

    data = packed.read_bytes()
    start, _ = span(data, ".debug_extra")
    frame = start+24
    require(data[start:start+4] == struct.pack("<I", 2) and data[frame:frame+4] == bytes.fromhex("28b52ffd"), "no zstd")
    require(section(data, ".debug_info")[2] & 0x800, "uncompressed DWARF")
    for index in (start+8, frame, frame+4):
        check.damaged(flipped(data, index, 8), args, gnu, wrong="debug information")
    # GNU ld uses a single segment and a four-byte content size here.
    # Make both lengths agree but exceed the actual expansion by one.
    size = extra.stat().st_size
    require(data[frame+4] == 0xa0, "expected a single segment with four-byte size")
    larger = bytearray(data)
    struct.pack_into("<Q", larger, start+8, size+1)
    struct.pack_into("<I", larger, frame+5, size+1)
    check.damaged(larger, args, gnu, wrong="wrong decompressed zstd size")
    # The first block cannot also be the last.
    check.damaged(flipped(data, frame+9), args, gnu, wrong="trailing zstd data")
    for bit, message in ((1, "dictionary"), (4, "checksum")):
        other.write_bytes(flipped(data, frame+4, bit))
        check(other, args, gnu, unsupported=message)

    raw = plain.read_bytes()
    for name, index in ((".debug_info", span(raw, ".debug_info")[0]+4), (".debug_extra", span(raw, ".debug_extra")[1]-1)):
        other.write_bytes(flipped(raw, index))
        run("objcopy", option, other)
        require(section(other.read_bytes(), name)[2] & 0x800, name)
        check(other, args, gnu, wrong=f"changed bytes in {name}")

    # Invalid input prevents forming the expected bytes.
    run("objcopy", option, obj, other)
    source = other.read_bytes()
    other.write_bytes(flipped(source, span(source, ".debug_extra")[0]+24))
    check(plain, [*PLAIN, str(other)], gnu, unsupported="zstd frame magic")


def digests(check, where):
    """Bald's hashes, computed by another program."""
    data = bytes((17*i+(i >> 5)+19) & 255 for i in range((1 << 20)+1))
    file = where/"bytes"
    for size, value in ((0, "666c2ca195b935c71273c2395811500f6d1fa818"), (15, "9d3a9a47292beb8334e2f73a5486cb01e7065b96"),
                        (16, "02b7282876cee4df2cef31a241975e461501ed13"), (17, "9065e2d39c6bf621854fc4eb57e6da28b338efbd"),
                        (127, "ebec07d6e37b07a79033afbd6049eb1e90d0a856"), (128, "8a99f5810fb4f70489a201efa94a38dd2a36c776"),
                        (129, "96b78bf22b0493f8c6577508bbe2e5e49c2653db"), (1048577, "cd113823705bca0b032eb0d79c1ef641f051f276")):
        file.write_bytes(data[:size])
        require(run(check.tool, "--content-id", str(file)).strip() == value, size)
        require(run(check.tool, "--crc", str(file)).strip() == str(binascii.crc32(data[:size])), size)
    # The bytes around a note count, and the note's own value does not.
    for option, value in (("--content-id", "659e0e09081936a944f861ae6516e0f2b446248e"), ("--content-id", "d6b8d5d3b230bc975c8b1392263a480a"),
                          ("--content-id", "7f4424e58a2ce941"),
                          ("--tree-id", "3871e2fdbd0ef9bd5dee48f84c0f55f9528f14d5f629e97b3196c1c07f39d7f8")):
        size = len(value)//2
        image = b"\x55"*64 + struct.pack("<III", 4, size, 3) + b"GNU\0" + bytes(size) + b"\x3c"*70
        file.write_bytes(image)
        require(run(check.tool, option, str(file)).strip()[:2*size] == value, value)
        file.write_bytes(flipped(image, 3))
        require(run(check.tool, option, str(file)).strip()[:2*size] != value, value)
    file.write_bytes(data[:1000])
    require(run(check.tool, "--tree-id", str(file)).strip() == hashlib.sha256(data[:1000]).hexdigest(), "SHA-256")


def compiled(where, cc, *flags, sources=(ENTRY, CALLEE)):
    where.mkdir(exist_ok=True)
    for i, source in enumerate(sources):
        (where/f"{'ab'[i]}.c").write_text(source)
        run(cc, *BARE, *flags, "-c", str(where/f"{'ab'[i]}.c"), "-o", str(where/f"{'ab'[i]}.o"))
    return [str(where/f"{'ab'[i]}.o") for i in range(len(sources))]


def link(check, who, out, *argv):
    extra = ["--no-incremental", "--no-fork"] if who == "bald" else []
    run(check.bench.linkers[who], *extra, *argv, "-o", str(out), timeout=180)
    return out.read_bytes()


def identities(check, where):
    objects = compiled(where, "gcc", "-g")
    for style in ("", "=sha1", "=tree", "=md5", "=fast", "=sha256", "=0xD70c07e5", "=0x1234", "=uuid"):
        argv = [*PLAIN, f"--build-id{style}", *objects]
        app = where/"app"
        data = link(check, "bald", app, *argv)
        check(app, argv)
        start, stop = span(data, ".note.gnu.build-id")
        # A UUID has any value of the right length, and a given value does not depend on the file.
        for at in range(start, start+16 if style == "=uuid" else stop):
            check.damaged(flipped(data, at), argv, wrong="")
        if style != "=uuid" and "0x" not in style:
            for at in range(64, len(data), 1009):
                check.damaged(flipped(data, at), argv, wrong="")
            check.damaged(flipped(data, start+16), argv, wrong="build ID")
        for other in ("=none", "=md5" if style != "=md5" else "=sha1", "=0x11223344"):
            check(app, [*PLAIN, f"--build-id{other}", *objects], wrong="build ID")
        for size in (0, 63, start, start+4, start+16, stop):
            check.damaged(data[:size], argv, wrong="")
        for size in (12, 20):
            if style == "=uuid":
                check.damaged(written(data, start+4, "<I", size), argv, wrong="note")
    argv = [*PLAIN, "--build-id=none", *objects]
    link(check, "bald", where/"app", *argv)
    check(where/"app", argv)
    check(where/"app", [*PLAIN, "--build-id=md5", *objects], wrong="build ID")
    for style in ("unknown", "0x", "0xabc", "0x1234567"):
        check(where/"app", [*PLAIN, f"--build-id={style}", *objects], unsupported="build-id")

    # Each field that leads to the note. A given ID does not change with them.
    argv = [*PLAIN, "--build-id=0x11223344", *objects]
    data = link(check, "bald", where/"app", *argv)
    row = section(data, ".note.gnu.build-id")
    at = row[10]
    phoff, = struct.unpack_from("<Q", data, 32)
    count, = struct.unpack_from("<H", data, 56)
    note, = [p for p in range(phoff, phoff+56*count, 56) if struct.unpack_from("<I", data, p) == (4,)]
    for form, offset, value in (("<I", 4, 1), ("<Q", 8, 3), ("<Q", 48, 1), ("<Q", 56, 1), ("<Q", 32, row[5]+4),
                                ("<Q", 24, 2**64-4), ("<Q", 24, row[4]+4), ("<Q", 16, row[3]+4)):
        check.damaged(written(data, at+offset, form, value), argv, wrong="")
    for form, offset, value in (("<I", 0, 0), ("<I", 4, 6), ("<Q", 16, row[3]+4), ("<Q", 8, row[4]+4),
                                ("<Q", 32, row[5]-1), ("<Q", 40, row[5]+1), ("<Q", 48, 8)):
        check.damaged(written(data, note+offset, form, value), argv, wrong="")
    # A second segment and a second section with the note.
    stack, = [p for p in range(phoff, phoff+56*count, 56) if struct.unpack_from("<I", data, p) == (0x6474e551,)]
    twice = bytearray(data)
    twice[stack:stack+56] = twice[note:note+56]
    check.damaged(bytes(twice), argv, wrong="two segments")
    comment = section(data, ".comment")[10]
    twice = bytearray(data)
    twice[comment:comment+64] = twice[at:at+64]
    check.damaged(bytes(twice), argv, wrong="")
    gone = written(written(data, at+4, "<I", 1), note, "<I", 0)
    check.damaged(gone, argv, wrong="")
    for who in ("gnu", "lld"):
        for style in ("", "=md5", "=uuid", "=0x1234"):
            argv = [*PLAIN, f"--build-id{style}", *objects]
            data = link(check, who, where/"app", *argv)
            check(where/"app", argv, check.style(who))
            start, _ = span(data, ".note.gnu.build-id")
            check.damaged(flipped(data, start+4, 4), argv, check.style(who), wrong="")


def assembled(where, name, source):
    (where/f"{name}.s").write_text(source)
    run("as", "--64", str(where/f"{name}.s"), "-o", str(where/f"{name}.o"))
    return str(where/f"{name}.o")


# Notes of Firefox and Chromium.
TOOLKIT = """
.globl go
go: ret
.section .note.moz.toolkit-build-id,"a",@note
.p2align 2
.long 8,15,1
.asciz "mzbldid"
.asciz "20260810081701"
.zero 1
"""
CRASHPAD = """
.globl go
go: ret
.section .note.crashpad.info,"a",@note
.p2align 2
.long 9,8,0x4f464e49
.asciz "Crashpad"
.zero 3
.quad INFO-.
.data
.globl INFO
.hidden INFO
.p2align 3
INFO: .quad 1,2
"""


def notes(check, where):
    for name, source, title, changes in (
            ("toolkit", TOOLKIT, ".note.moz.toolkit-build-id", (0, 4, 8, 12, 19, 20, 25, 35)),
            ("crashpad", CRASHPAD, ".note.crashpad.info", (0, 4, 8, 15, 21, 24, 31))):
        obj = assembled(where, name, source)
        other = assembled(where, name+"2", source.replace("20260810", "20260811").replace("INFO-.", "INFO+4-."))
        none = assembled(where, name+"3", ".globl go\ngo: ret\n"+source[source.find(".data"):] if ".data" in source else ".globl go\ngo: ret\n")
        plain = assembled(where, name+"4", source.replace(".quad INFO-.", ".quad 0"))
        for who in ("bald", "gnu", "lld"):
            argv = lambda file: ["-shared", "--build-id=0x11223344", file]
            app = where/f"{name}-{who}"
            style = check.style(who)
            data = link(check, who, app, *argv(obj))
            check(app, argv(obj), style)
            row = section(data, title)
            for at in changes:
                check.damaged(flipped(data, row[4]+at), argv(obj), style, wrong="note")
            check(app, argv(other), style, wrong="note")
            check(app, argv(none), style, wrong="note")
            if name == "crashpad":
                check(app, argv(plain), style, wrong="note")
            for form, offset, value in (("<Q", 16, row[3]-4), ("<Q", 24, row[4]+4), ("<Q", 8, 3), ("<Q", 32, row[5]-4)):
                check.damaged(written(data, row[10]+offset, form, value), argv(obj), style, wrong="")
            comment = [r for r in rows(data) if r[0] in (".symtab", ".strtab")][0][10]
            twice = bytearray(data)
            twice[comment:comment+64] = twice[row[10]:row[10]+64]
            check.damaged(bytes(twice), argv(obj), style, wrong="")
            phoff, = struct.unpack_from("<Q", data, 32)
            for p in range(phoff, phoff+56*struct.unpack_from("<H", data, 56)[0], 56):
                kind, _, offset, _, _, size, memory, _ = struct.unpack_from("<IIQQQQQQ", data, p)
                if kind == 4 and offset <= row[4] < offset+size:
                    check.damaged(written(data, p+40, "<Q", memory+4), argv(obj), style, wrong="note")
                    check.damaged(written(data, p+32, "<Q", size-1), argv(obj), style, wrong="note")


def everything(check, where, clang):
    """Whole programs of four linkers, with their libraries."""
    cases = []
    for cc, sources, link_flags in ((("gcc", clang), (SORT, WORK), ("-lm", "-pthread")), (("gcc",), (START,), ()),
                                    (("g++", clang+"++" if not clang.endswith("++") else clang), (CXX,), ())):
        for compiler in cc:
            if not shutil.which(compiler):
                compiler = "clang++"
            for version in ("-gdwarf-4", "-gdwarf-5"):
                for flags, options in (
                        (("-fPIE", "-O2"), ("-pie",)),
                        (("-fno-pie", "-ffunction-sections", "-fdata-sections"), ("-no-pie", "-Wl,--gc-sections,-z,nostart-stop-gc,-Map=MAP")),
                        (("-fPIE", "-O1", "-gz=zlib"), ("-pie", "-Wl,--compress-debug-sections=zlib,-x")),
                        (("-fno-pie", "-O2"), ("-static", "-Wl,-Map=MAP"))):
                    cases.append((len(cases), compiler, sources, (version, "-fcommon", *flags), (*options, *link_flags)))

    def one(case):
        number, compiler, sources, flags, options = case
        here = where/str(number)
        here.mkdir(parents=True)
        objects = compile_all(compiler, sources, flags, here)
        # The Lean linker proves these parts of its own files.
        for who in ("gnu", "lld", "bald"):
            here_options = [o.replace("MAP", str(here/f"{who}.map")) for o in options]
            out = here/f"{who}.out"
            try:
                check.bench.link(who, out, compiler, *objects, *here_options)
            except AssertionError as e:
                failed.append(("link", who, *flags, str(e)[-300:])); continue
            argv = check.bench.argv(compiler, *objects, *here_options, "-o", str(out))
            try:
                check(out, argv, check.style(who))
            except AssertionError as e:
                failed.append((compiler, *flags, *options, who, e.args[0][:3]))
        shutil.rmtree(here)

    failed = []
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(one, cases))
    require(not failed, "\n".join(map(str, failed)))


def harmless(data, row, at, bit):
    """Whether this bit of a section header can change without any effect."""
    size = row[5]
    # The alignments 0 and 1 mean the same.
    if at == 48 and bit == 1 and row[8] < 2:
        return True
    # An empty section holds nothing, wherever it is and whatever its name.
    if size == 0 and (at < 4 or 16 <= at < 32 or at == 8 and bit == 1):
        return True
    # Zeros at the end are padding, empty strings or the end of `.eh_frame`.
    if 32 <= at < 40 and size:
        new = size ^ bit << 8*(at-32)
        start, stop = row[4]+min(size, new), row[4]+max(size, new)
        return new > 0 and stop <= len(data) and not any(data[start:stop])
    return False


def scan(check, where):
    """Change single bits: some everywhere, and each one of the section headers.
    Some of the file only runs, which other checks cover."""
    # The folder's name would change the layout, and with it which bits matter.
    objects = compiled(where, "gcc", "-g", f"-ffile-prefix-map={where}=.", f"-ffile-prefix-map={Path.cwd()}=.")
    argv = [*PLAIN, *objects]
    data = link(check, "bald", where/"app", *argv)
    runs = [span(data, ".eh_frame"), (64, 0x1000), (0x1000, 0x2000)]
    text = span(data, ".text")
    headers = {row[10]+at: (row, at) for row in rows(data) for at in range(64)}
    places = [(p, 1) for p in range(16, len(data), 7)
              if p not in headers and (text[0] <= p < text[1] or not any(a <= p < b for a, b in runs))]
    places += [(p, bit) for p, (row, at) in headers.items() for bit in (1 << n for n in range(8))
               if not harmless(data, row, at, bit)]
    # GCC can start .comment with an empty string. Flipping that NUL
    # prefixes the compiler ID. Linkers may add their own comments, and
    # both input strings still occur as suffixes of the new string.
    start, stop = span(data, ".comment")
    if data[start] == 0:
        end = data.index(0, start+1, stop)
        require(end > start+1, data[start:stop])
        prefixed = where/"prefixed"
        prefixed.write_bytes(flipped(data, start))
        check(prefixed, argv)
        # The same extra byte after the ID leaves a substring but loses
        # the suffix. Also aim the single-bit damage at the ID itself.
        check.damaged(data[:start]+data[start+1:end]+b"\x01"+data[end:], argv, wrong=".comment lacks a string")
        places = [(start+1 if p == start else p, bit) for p, bit in places]
    missed = check.missed(where/"app", [(p, flipped(data, *p), "") for p in places], argv)
    require(not missed, missed)
    require(len(places) > 1500, len(places))

    # Exercise real suffix sharing even when GCC emits no leading NUL.
    obj = assembled(where, "suffix", """
.section .comment,"MS",@progbits,1
.asciz "long-tail", "tail"
.section .note.GNU-stack,"",@progbits
""")
    args = [*argv, "-O2", obj]
    merged = link(check, "lld", where/"merged", *args)
    comments = merged[slice(*span(merged, ".comment"))].split(b"\0")
    require(b"long-tail" in comments and b"tail" not in comments, comments)
    check(where/"merged", args, check.style("lld"))


def separate(check, where, cc):
    """Damaged pairs of a program and its debug file."""
    a, b = compiled(where, cc, "-gdwarf-5")
    argv = [*PLAIN, "--separate-debug-file=app.debug", "a.o", "b.o"]
    here = {"cwd": where}

    def build():
        subprocess.run([check.bench.linkers["bald"], "--no-incremental", "--no-fork", *argv, "-o", "app"], cwd=where, check=True)
        return (where/"app").read_bytes(), (where/"app.debug").read_bytes()

    app, debug = build()
    check("app", argv, **here)
    check("app", [*PLAIN, "--separate-debug-file=stale.debug", "a.o", "b.o"], "--debug-file=app.debug", wrong="name", **here)
    check("app", [*PLAIN, "a.o", "b.o"], wrong="debug link", **here)

    def bad(debug, needle, program=None, argv=argv):
        (where/"bad.debug").write_bytes(debug)
        check.damaged(refresh(app, debug) if program is None else program, argv, "--debug-file=bad.debug", wrong=needle, **here)

    link_at, link_end = span(app, ".gnu_debuglink")
    bad(debug, "padding", flipped(app, link_at+10))
    bad(debug, "", flipped(app, span(app, ".text")[0]))
    line = span(debug, ".debug_line")[0]
    bad(flipped(debug, line), "checksum", app)
    bad(flipped(debug, line), "changed bytes in .debug_line")
    bad(flipped(debug, span(debug, ".symtab")[1]-16), "symbol table")
    pass_at, _ = symbol(app, "pass")
    for name in (".debug_addr", ".debug_rnglists", ".debug_aranges", ".debug_line"):
        if any(r[0] == name for r in rows(debug)):
            start, stop = span(debug, name)
            at = debug.find(struct.pack("<Q", pass_at), start, stop)
            if at >= 0:
                bad(flipped(debug, at), "debug information")
    # A segment, a mirrored section, a new relocation, and a missing name.
    phoff, = struct.unpack_from("<Q", debug, 32)
    bad(flipped(debug, phoff+16+56), "segment")
    text = section(debug, ".text")[10]
    bad(flipped(debug, text+16), ".text")
    bad(written(debug, text+4, "<I", 1), ".text has contents")
    bad(flipped(debug, 24), "ELF header")

    # Change the inputs in the same way. Then every byte agrees, and only the meaning is wrong.
    inputs = (where/"a.o").read_bytes()
    lists, out = span(inputs, ".debug_rnglists")[0], span(debug, ".debug_rnglists")[0]
    # GCC gives an address and a length, and Clang an index and a length.
    length = 21 if inputs[lists+12] == 7 else 18
    require(length == 21 or inputs[lists+16] == 3, inputs[lists:lists+32])

    def both(change, changed, needle):
        (where/"a.o").write_bytes(change)
        bad(changed, needle)
        (where/"a.o").write_bytes(inputs)

    shorter = lambda data, at: written(data, at, "B", data[at]-1)
    both(shorter(inputs, lists+length), shorter(debug, out+length), "compilation-unit range")
    if cc == "gcc":
        both(shorter(inputs, span(inputs, ".debug_aranges")[0]+24), shorter(debug, span(debug, ".debug_aranges")[0]+24), "address index")

    def renamed(data):
        start, stop = span(data, ".debug_str")
        return written(data, data.index(b"pass\0", start, stop)+3, "B", ord("t"))

    both(renamed(inputs), renamed(debug), "subprogram")

    # Make an earlier function longer, which moves `f`.
    old, _ = symbol(app, "f")
    (where/"a.c").write_text(ENTRY.replace("return f(value) - 7", "volatile int copy=value;"+"value=copy;"*20+"return f(value) - 7"))
    (where/"b.c").write_text("\n\n"+CALLEE)
    for name in "ab":
        run(cc, *BARE, "-gdwarf-5", "-c", str(where/f"{name}.c"), "-o", str(where/f"{name}.o"))
    stale = debug
    app, debug = build()
    check("app", argv, **here)
    new, _ = symbol(app, "f")
    require(new != old, new)
    bad(stale, "checksum", app)
    bad(stale, "")
    start, stop = span(debug, ".debug_line")
    at = debug.index(struct.pack("<Q", new), start, stop)
    bad(written(debug, at, "<Q", old), "debug information")

    # The ID names the file from before the split.
    for style in ("sha1", "sha256"):
        argv = [*PLAIN, f"--build-id={style}", "--separate-debug-file=app.debug", "-Map=app.map", "a.o", "b.o"]
        app, debug = build()
        check("app", argv, **here)
        whole = [*PLAIN, f"--build-id={style}", "a.o", "b.o"]
        subprocess.run([check.bench.linkers["bald"], "--no-incremental", *whole, "-o", "whole"], cwd=where, check=True)
        check("whole", whole, **here)
        at = span(debug, ".note.gnu.build-id")[0]+16
        require((where/"whole").read_bytes()[at:at+20] == debug[at:at+20], "the split changed the ID")
        changed = flipped(debug, at)
        bad(changed, "mirror", argv=argv)
        bad(changed, "build ID", flipped(refresh(app, changed), at), argv=argv)
        text = (where/"app.map").read_bytes()

        def mapped(data):
            (where/"bad.map").write_bytes(data)
            check("app", argv, "--map=bad.map", wrong="map", **here)

        for needle in (b"0x0000000000401000", b".text.pass", b"pass\n", b"a.o", b".debug_info", b"__bss_start"):
            at = text.rindex(needle)
            mapped(flipped(text, at+len(needle)-1 if needle.startswith(b"0x") else at))
        mapped(text+b" 0x401001 pass\n")
        mapped(text+b"                0x0000000000401001                pass\n")
        # Leave out one line of each kind.
        lines = text.splitlines(keepends=True)
        for start in (b".text ", b" .text.f ", b".debug_info ", b" .debug_info "):
            at, = [i for i, l in enumerate(lines) if l.startswith(start)][:1]
            mapped(b"".join(lines[:at]+lines[at+1:]))
        at, = [i for i, l in enumerate(lines) if l.split()[1:] == [b"add"]]
        mapped(b"".join(lines[:at]+lines[at+1:]))


def tables(check, where):
    """LLD's format, of LLD, and of Bald under LLD's name."""
    objects = compiled(where, "gcc", "-g")
    (where/"ld.lld").symlink_to(Path(check.bench.linkers["bald"]).resolve())
    for tool, style in ((check.bench.linkers["lld"], "lld"), (str(where/"ld.lld"), "bald")):
        argv = [*PLAIN, "--gc-sections", f"-Map={where/'map'}", *objects]
        run(tool, *argv, "-o", str(where/"app"))
        check(where/"app", argv, f"--linker={style}")
        text = (where/"map").read_bytes()
        value = b"%x" % symbol((where/"app").read_bytes(), "f")[0]
        lines = text.splitlines(keepends=True)
        for needle in (value, b"a.o:(.text.pass)", b"pass\n", b" .debug_info"):
            at = text.rindex(needle)+(1 if needle.startswith(b" ") else 0)
            (where/"bad").write_bytes(flipped(text, at))
            check(where/"app", argv, f"--linker={style}", f"--map={where/'bad'}", wrong="map")
        for needle in (b"b.o:(.text.f)", b".text"):
            at = [i for i, l in enumerate(lines) if l.rstrip().endswith(needle)][0]
            (where/"bad").write_bytes(b"".join(lines[:at]+lines[at+1:]))
            check(where/"app", argv, f"--linker={style}", f"--map={where/'bad'}", wrong="map")


INLINE_C = """
inline int twice(int x){ volatile int y = x; return y * 2; }
int extra(int x) { return twice(x) + 9; }
int unused(int x) { return twice(x) + 7; }
extern "C" int _start(int x) { return twice(x) - 1; }
"""
INLINE_RUST = """
#![no_std]
#[inline(always)] fn twice(x:i32) -> i32 { core::hint::black_box(x.wrapping_mul(2)) }
#[unsafe(no_mangle)] pub extern "C" fn extra(x:i32)->i32 { twice(x).wrapping_add(9) }
#[unsafe(no_mangle)] pub extern "C" fn unused(x:i32)->i32 { twice(x).wrapping_add(7) }
#[unsafe(no_mangle)] pub extern "C" fn _start(x:i32)->i32 { twice(x).wrapping_sub(1) }
"""
ADJUST = INLINE_RUST.replace("extra", "adjust").replace("_start", "discarded").replace("unused", "never")
CALLS = INLINE_C.replace("return twice(x) - 1", "return adjust(twice(x)) - 1").replace("int extra", 'extern "C" int adjust(int);\nint extra')


def split_units(check, where, clang):
    """Units that the compiler split, which name another file with their contents."""

    def compile_unit(name, source, split):
        rust = "no_std" in source
        (where/f"{name}.{'rs' if rust else 'cc'}").write_text(source)
        if rust:
            args = ["rustc", *(["-Csplit-debuginfo=unpacked", "-Csave-temps"] if split else []), "--crate-type=lib", "--emit=obj",
                    "--edition=2024", "-O", "-g", "-Cpanic=abort", "-Cdwarf-version=5", "-Crelocation-model=static", f"{name}.rs", "-o", f"{name}.o"]
        else:
            args = [clang, *(["-gsplit-dwarf"] if split else []), "-O2", "-ffreestanding", "-fno-pie", "-ffunction-sections", "-fno-exceptions",
                    "-gdwarf-5", "-c", f"{name}.cc", "-o", f"{name}.o"]
        before = set(where.glob("*.dwo"))
        p = subprocess.run(args, cwd=where, capture_output=True, text=True)
        require(p.returncode == 0, p.stderr)
        new = set(where.glob("*.dwo"))-before
        require(bool(new) == split, new)
        return new.pop() if split else None

    def build(*objects):
        argv = [*PLAIN, "--gc-sections", "--build-id=sha1", "--compress-debug-sections=zlib", "--separate-debug-file=app.debug", *objects]
        subprocess.run([check.bench.linkers["bald"], "--no-incremental", "--no-fork", *argv, "-o", "app"], cwd=where, check=True)
        return argv, (where/"app").read_bytes(), (where/"app.debug").read_bytes()

    def bad(argv, app, debug, needle):
        (where/"bad.debug").write_bytes(debug)
        check.damaged(refresh(app, debug), argv, "--debug-file=bad.debug", wrong=needle, cwd=where)

    for name, source, split in (("c", INLINE_C, False), ("cs", INLINE_C, True), ("r", INLINE_RUST, False), ("rs", INLINE_RUST, True)):
        dwo = compile_unit(name, source, split)
        argv, app, debug = build(f"{name}.o")
        report = check("app", argv, cwd=where)
        require("Found 1 functions of 1 units, and 2 that are not in the program." in report, report)
        if not split:
            row = [r for r in rows(debug) if r[2] & 0x800][0]
            bad(argv, app, flipped(debug, row[4]+row[5]-1), "debug information")
            bad(argv, app, written(debug, row[4]+8, "<Q", 2**64-1), "debug information")
            continue
        contents = dwo.read_bytes()
        table = section(debug, ".debug_addr")
        if name == "cs" and not table[2] & 0x800:
            # A function that is gone must not have the address of another one.
            require(debug[table[4]+8:table[4]+16] == bytes(8), "tombstone")
            bad(argv, app, written(debug, table[4]+8, "<Q", struct.unpack_from("<Q", app, 24)[0]), "debug information")
        wrong = where/"wrong"
        wrong.mkdir(exist_ok=True)
        at = [r for r in rows(contents) if r[0] == ".debug_info.dwo"][0][4]+12
        (wrong/dwo.name).write_bytes(flipped(contents, at))
        check("app", argv, f"--dwo=wrong/{dwo.name}", wrong="wrong split compilation unit", cwd=where)
        dwo.unlink()
        check("app", argv, unsupported="missing compiler file", cwd=where)
        dwo.write_bytes(contents)

    first, second = compile_unit("main", CALLS, True), compile_unit("math", ADJUST, True)
    argv, app, debug = build("main.o", "math.o")
    report = check("app", argv, cwd=where)
    require("of 2 units" in report, report)
    # Each unit has its own file.
    one, two = first.read_bytes(), second.read_bytes()
    first.write_bytes(two)
    second.write_bytes(one)
    check("app", argv, wrong="wrong split compilation unit", cwd=where)
    first.write_bytes(one)
    second.write_bytes(two)
    # Digests from the compiler tell a changed input from a wrong link.
    pins = [f"--sha256={p.name}={hashlib.sha256(p.read_bytes()).hexdigest()}" for p in (where/"main.o", where/"math.o", first, second)]
    check("app", argv, *pins, cwd=where)
    second.write_bytes(flipped(two, len(two)-1))
    check("app", argv, *pins, unsupported="changed input", cwd=where)
    second.unlink()
    check("app", argv, *pins, unsupported="missing input", cwd=where)
    second.write_bytes(two)
    objects = [(where/n).read_bytes() for n in ("main.o", "math.o")]
    for name, data in zip(("main.o", "math.o"), reversed(objects)):
        (where/name).write_bytes(data)
    check("app", argv, *pins, unsupported="changed input", cwd=where)


STACK = '.section .note.GNU-stack,"",@progbits\n'
FIRST = """
.text
.globl _start
.type _start,@function
_start:
.cfi_startproc
  call helper
  add local(%rip),%eax
  add extra(%rip),%eax
  mov %eax,%edi
  mov $60,%eax
  syscall
.cfi_endproc
.size _start,.-_start
.weak chosen
chosen: ret
.data
.globl source
source: .quad helper+1
.local local
.type local,@object
local: .long 7
.size local,.-local
.section .rodata,"a",@progbits
.byte 5
.bss
.local shadow
shadow: .zero 8
.section .text.pick,"axG",@progbits,pick,comdat
.weak pick
.type pick,@function
pick: ret
.size pick,.-pick
.globl only_a
only_a: ret
"""+STACK
SECOND = """
.text
.p2align 3
.globl helper,helper_copy,chosen
.type helper,@function
helper_copy:
helper:
.cfi_startproc
  mov local(%rip),%eax
  ret
.cfi_endproc
.size helper,.-helper
chosen: nop; ret
.data
.p2align 3
.quad .text+1
.local local
.type local,@object
local: .long 9
.size local,.-local
.section .rodata,"a",@progbits
.p2align 3
.quad local+2
.bss
.p2align 4
.local shadow
shadow: .zero 8
.section .text.pick,"axG",@progbits,pick,comdat
.weak pick
.type pick,@function
pick: ret
.size pick,.-pick
.globl only_b
only_b: ret
"""+STACK


def records(data, name):
    """The position, offset, kind, symbol and addend of each relocation of a section."""
    start, stop = span(data, name)
    return [(p, *struct.unpack_from("<QIIq", data, p)) for p in range(start, stop, 24)]


def symbols(data, name):
    """The numbers of the symbols with this name."""
    start, stop = span(data, ".symtab")
    names, _ = span(data, ".strtab")
    ats = [names+struct.unpack_from("<I", data, p)[0] for p in range(start, stop, 24)]
    return [i for i, at in enumerate(ats) if data[at:data.index(0, at)] == name.encode()]


def stack_markers(check, where):
    """GNU ld -r with a stack marker directly after .text or after its RELA table."""
    style = check.style("gnu")
    for flags, code in (("", ""), ("x", ".quad other")):
        obj = assembled(where, "stack", f"""
.text
.globl entry
entry: .space 5
{code}
.section .note.GNU-stack,"{flags}",@progbits
""")
        # Leave the same section order on both sides of binutils 2.44.
        run("objcopy", "-R", ".data", "-R", ".bss", obj)
        args = ["-r", obj]
        path = where/"stack.out"
        data = link(check, "gnu", path, *args)
        check(path, args, style)
        text = section(data, ".text")
        mark = section(data, ".note.GNU-stack")
        end, at = text[5], mark[10]
        require(mark[3] in (0, end) and mark[2] == (4 if flags else 0), mark)
        # Require both legitimate placements even with only one ld installed.
        for address in (0, end):
            path.write_bytes(written(data, at+16, "<Q", address))
            check(path, args, style)

        placed = path.read_bytes()

        def bad(pos, form, value, wrong="section headers"):
            check.damaged(written(placed, pos, form, value), args, style, wrong=wrong)

        for address in (end-1, end+1, text[4]+end):
            bad(at+16, "<Q", address)
        # Only the immediately preceding read-only allocation can supply
        # the address. Changing that section must not move the marker.
        bad(text[10]+16, "<Q", end)
        bad(text[10]+32, "<Q", end-1)
        for other in (4, 7):
            bad(text[10]+8, "<Q", other)
        bad(at+8, "<Q", mark[2] ^ 4, "stack note")
        bad(at+40, "<I", 1, "unsupported section link")
        for offset, form, value in ((4, "<I", 7), (8, "<Q", 2), (32, "<Q", 1),
                                    (44, "<I", 1), (48, "<Q", 2), (56, "<Q", 1)):
            bad(at+offset, form, value)
        for who in ("bald", "lld"):
            check.damaged(placed, args, check.style(who), wrong="section headers")
        if code:
            rela = section(placed, ".rela.text")
            bad(rela[10]+8, "<Q", 0)
            bad(rela[10]+16, "<Q", end)
            bad(rela[10]+44, "<I", 0, "relocation")
            bad(rela[4]+16, "<q", 1, "relocations")


def objects(check, where):
    """What `-r` writes, and changes that a final link would carry on without a word."""
    stack_markers(check, where)
    a, b = assembled(where, "a", FIRST), assembled(where, "b", SECOND)
    argv = ["-r", a, b]
    (where/"bin").mkdir()
    lld = where/"bin/ld.lld"
    lld.symlink_to(Path(check.bench.linkers["bald"]).resolve())
    for turn, who in enumerate(("gnu", "lld", "bald", "bald as lld")):
        style = check.style(who)
        flavor = ["--flavor=ld.lld"] if who == "bald as lld" else []

        def join(*inputs):
            tool = [str(lld), "--no-incremental", "--no-fork"] if flavor else \
                [check.bench.linkers[who]]+["--no-incremental", "--no-fork"]*(who == "bald")
            run(*tool, *inputs, "-o", str(where/"joined.o"))
            return (where/"joined.o").read_bytes()

        def bad(data, wrong, inputs=argv):
            check.damaged(data, [*flavor, *inputs], style, wrong=wrong)

        def good(data, inputs=argv):
            (where/"same.o").write_bytes(data)
            check(where/"same.o", [*flavor, *inputs], style)

        data = join(*argv)
        good(data)
        # Neither the numbers of symbols nor the order of records has a meaning.
        text = records(data, ".rela.text")
        changed = bytearray(data)
        changed[text[0][0]:text[0][0]+24], changed[text[1][0]:text[1][0]+24] = \
            data[text[1][0]:text[1][0]+24], data[text[0][0]:text[0][0]+24]
        good(bytes(changed))
        one, two = symbols(data, "helper")[0], symbols(data, "source")[0]
        table, table_end = span(data, ".symtab")
        changed = bytearray(data)
        changed[table+24*one:table+24*one+24], changed[table+24*two:table+24*two+24] = \
            data[table+24*two:table+24*two+24], data[table+24*one:table+24*one+24]
        for r in rows(data):
            for p, _, _, sym, _ in records(data, r[0]) if r[1] == 4 else ():
                struct.pack_into("<I", changed, p+12, {one: two, two: one}.get(sym, sym))
        good(bytes(changed))
        # A record with the addend of its input, at another place, of another type, twice or missing.
        for name in (".rela.rodata", ".rela.data", ".rela.text", ".rela.eh_frame"):
            wrong = "unwind records" if "frame" in name else "relocations"
            for p, offset, kind, sym, addend in records(data, name):
                bad(written(data, p+16, "<q", addend-16), wrong)
                bad(written(data, p, "<Q", offset+1), wrong)
                bad(written(data, p+8, "<I", kind ^ 3), wrong)
        bad(data[:text[0][0]]+data[text[1][0]:text[1][0]+24]+data[text[0][0]+24:], "relocations")
        bad(written(data, section(data, ".rela.text")[10]+32, "<Q", 24*len(text)-24), "")
        # Two names of one address, two locals of one name, and the names' values.
        call = next(r for r in text if r[3] in symbols(data, "helper"))
        bad(written(data, call[0]+12, "<I", symbols(data, "helper_copy")[0]), "relocations")
        for name in ("helper", "chosen", "source", "local", "shadow"):
            for n in symbols(data, name):
                value, = struct.unpack_from("<Q", data, table+24*n+8)
                bad(written(data, table+24*n+8, "<Q", value+1), "")
        # The weak definition of the first input.
        bad(written(data, table+24*symbols(data, "chosen")[0]+8, "<Q", symbol((where/"a.o").read_bytes(), "chosen")[0]), "symbol table")
        # Bytes of code and data, and what is between two inputs.
        at, _ = span(data, ".text")
        bad(flipped(data, at+1), "section contents")
        size = section((where/"a.o").read_bytes(), ".text")[5]
        require(size % 8, "no padding")
        bad(flipped(data, at+size), "section contents")
        bad(flipped(data, span(data, ".rodata")[0]+1), "section contents")
        bad(written(data, section(data, ".note.GNU-stack")[10]+8, "<Q", 4), "stack note")
        # Groups: only one copy, with its name and its members.
        group = span(data, ".group")[0]
        bad(written(data, group+4, "<I", 0), "")
        bad(written(data, group, "<I", 0), "section groups")
        bad(written(data, section(data, ".group")[10]+44, "<I", one), "")
        lost = symbols(data, "only_b")
        # GNU ld forgets a name of a dropped copy, and LLD keeps it without a definition.
        require(who not in ("gnu", "lld") or len(lost) == (who == "lld"), lost)
        for n in lost:
            winner, = struct.unpack_from("<H", data, table+24*symbols(data, "pick")[0]+6)
            bad(written(data, table+24*n+6, "<H", winner), "symbol table")
        # Bytes everywhere. The alignments 0 and 1 mean the same, and so do all
        # places of an empty section. A section symbol can have its section's name.
        spare = {p for p in range(table, table_end) if (p-table) % 24 < 4 and data[p-(p-table) % 24+4] == 3}
        for r in rows(data):
            spare.update((r[10]+48,) if r[8] < 2 else ())
            spare.update(range(r[10]+24, r[10]+32) if r[1] == 8 or r[5] == 0 else ())
        places = [p for p in range(turn, len(data), 5) if p not in spare]

        # With the 2.44 stack marker layout the scan can hit st_name=1
        # of an STT_FILE. Clearing it is legal. Change it to a nonempty
        # suffix of the filename to test actual damage at the same byte.
        files = {p for p in range(table, table_end, 24) if struct.unpack_from("<IB", data, p) == (1, 4)}
        copies = []
        for p in places:
            if p in files:
                good(flipped(data, p))
                copies.append((p, flipped(data, p, 2), "no input has the file name"))
            else:
                copies.append((p, flipped(data, p), ""))
        (where/"same.o").write_bytes(data)
        missed = check.missed(where/"same.o", copies, [*flavor, *argv], style)
        require(not missed, (who, missed))
        # An archive in front of its user, and a member that changed after the link.
        library = where/"lib.a"
        library.unlink(missing_ok=True)
        run("ar", "crs", str(library), b)
        early, late = ["-r", str(library), a], ["-r", a, str(library)]
        data = join(*early)
        good(data, early)
        other = join(*late)
        good(other, late)
        alone = join("-r", a)
        bad(other if "lld" not in who else alone, "", early)
        bad(alone, "", late)
        old = Path(b).read_bytes()
        Path(b).write_bytes(flipped(old, span(old, ".data")[0]+8))
        library.unlink()
        run("ar", "crs", str(library), b)
        bad(other, "section contents", late)
        Path(b).write_bytes(old)
        for flag in ("--gc-sections", "--strip-all", "--icf=all", "--shared", "--build-id=sha1", "-Map=map"):
            (where/"same.o").write_bytes(other)
            check(where/"same.o", [*flavor, "-r", flag, a, b], style, unsupported="")
        # Without a stack note, GNU ld asks for an executable stack.
        plain = assembled(where, "plain", ".text\nret\n")
        both = ["-r", a, plain, b]
        data = join(*both)
        good(data, both)
        marks = [r for r in rows(data) if r[0] == ".note.GNU-stack"]
        if "lld" in who:
            bad(written(data, marks[0][10]+8, "<Q", 4), "stack note", both)


def abi_tags(check, where):
    """The GNU -r script can leave the location counter on .note.ABI-tag."""
    style = check.style("gnu")
    path = where/"abi.out"
    text = ".text; .globl entry; entry: .space 5\n"
    stack = '.section .note.GNU-stack,"",@progbits\n'
    tag = """
.section .note.ABI-tag,"a",@note
.balign 4
.long 4,16,1
.asciz "GNU"
.long 0,3,2,0
"""
    placement = "invalid .note.ABI-tag placement"

    def properties(extra=""):
        return f"""
.section .note.gnu.property,"a",@note
.balign 8
.long 4,{32 if extra else 16},5
.asciz "GNU"
{extra}
.long 0xc0008002,4,1,0
"""

    for prop, size in ((properties(), 32), (properties(".long 0xc0000002,4,1,0"), 48)):
        args = ["-r", assembled(where, "abi", text+prop+tag)]
        data = link(check, "gnu", path, *args)
        check(path, args, style)
        note = section(data, ".note.gnu.property")
        abi = section(data, ".note.ABI-tag")
        end, at = note[5], abi[10]
        require(end == size and abi[3] in (0, end), (note, abi))
        # Exercise both GNU placements even with only one version installed.
        for address in (0, end):
            path.write_bytes(written(data, at+16, "<Q", address))
            check(path, args, style)
        placed = path.read_bytes()

        def bad(pos, form, value, wrong):
            check.damaged(written(placed, pos, form, value), args, style, wrong=wrong)

        for address in (end-1, end+4, abi[4]):
            bad(at+16, "<Q", address, placement)
        bad(note[10]+48, "<Q", 4, placement)
        unrelated = placed.replace(b".note.gnu.property\0", b".note.xyz.property\0")
        check.damaged(unrelated, args, style, wrong=placement)
        for offset, form, value in ((4, "<I", 1), (8, "<Q", 3), (8, "<Q", 6),
                                    (32, "<Q", 28), (44, "<I", 1), (48, "<Q", 8), (56, "<Q", 4)):
            bad(at+offset, form, value, "invalid .note.ABI-tag header")
        for offset in (0, 4, 8, 12, 15, 16):
            check.damaged(flipped(placed, abi[4]+offset), args, style, wrong="expected a GNU Linux ABI tag")
        bad(abi[4]+20, "<I", 4, "changed bytes in .note.ABI-tag")
        bad(note[4]+8, "<I", 1, "property note")
        for who in ("bald", "lld"):
            check.damaged(placed, args, check.style(who), wrong=".note.ABI-tag has an address")

    # Identical note bytes under another name never inherit the address.
    prop, end = properties(), 32
    args = ["-r", assembled(where, "other", text+prop+tag.replace("ABI-tag", "ABC-xyz"))]
    data = link(check, "gnu", path, *args)
    check(path, args, style)
    at = section(data, ".note.ABC-xyz")[10]
    check.damaged(written(data, at+16, "<Q", end), args, style, wrong=".note.ABC-xyz has an address")

    # Even a no-op relocation disqualifies a nonzero tag.
    args = ["-r", assembled(where, "relabi", text+prop+tag+".reloc .-4, R_X86_64_NONE, entry\n")]
    data = link(check, "gnu", path, *args)
    at = section(data, ".note.ABI-tag")[10]
    check.damaged(written(data, at+16, "<Q", end), args, style, wrong="relocations on .note.ABI-tag")

    # Without a property, 2.44 rounds the end of .text up to four.
    # Older scripts can put the tag first, where only zero is possible.
    for code in ("", ".quad other\n"+stack):
        args = ["-r", assembled(where, "plain", text+code+tag)]
        data = link(check, "gnu", path, *args)
        check(path, args, style)
        base = section(data, ".text")
        abi = section(data, ".note.ABI-tag")
        end = (base[5]+3) & ~3
        first = abi[10] < base[10]
        require(abi[3] == 0 or (not first and abi[3] == end), abi)
        for address in (base[5], end if first else end+4):
            check.damaged(written(data, abi[10]+16, "<Q", address), args, style, wrong=placement)


def orders(check, where):
    """Which archive members `-r` combines, and in what order, for random references."""
    abi_tags(check, where)
    (where/"bin").mkdir()
    for name in ("ld.bfd", "ld.lld"):
        (where/"bin"/name).symlink_to(Path(check.bench.linkers["bald"]).resolve())

    def project(seed):
        r = random.Random(seed)
        here = where/str(seed)
        here.mkdir()
        count = r.randint(3, 7)
        names = [f"s{i}" for i in range(r.randint(3, 8))]
        for i in range(count):
            defined = [n for n in names if r.random() < .25]
            source = ".text\n"
            for n in defined:
                source += f"{r.choice(['.globl', '.globl', '.weak'])} {n}\n{n}: .byte {i}\n"
            for n in names:
                if n not in defined and r.random() < .35:
                    source += f"{r.choice(['.globl', '.globl', '.weak'])} {n}\n.quad {n}\n"
            assembled(here, i, source+f".byte {i+100}\n"+STACK)
        rest, inputs = list(range(count)), []
        r.shuffle(rest)
        while rest:
            if r.random() < .35:
                inputs.append(f"{rest.pop()}.o")
                continue
            members = [f"{rest.pop()}.o" for _ in range(min(len(rest), r.randint(1, 3)))]
            inputs.append(f"l{len(inputs)}.a")
            subprocess.run(["ar", "crs", inputs[-1], *members], cwd=here, check=True)
        if not any(i.endswith(".o") for i in inputs):
            return 0
        if r.random() < .2:
            inputs = ["--start-group", *inputs, "--end-group"]
        done = 0
        for who in ("gnu", "lld", "ld.bfd", "ld.lld"):
            tool = [str(where/"bin"/who), "--no-incremental", "--no-fork"] if who.startswith("ld") else [check.bench.linkers[who]]
            p = subprocess.run([*tool, "-r", *inputs, "-o", "out"], cwd=here, capture_output=True)
            # Two definitions of one name are an error.
            if p.returncode == 0:
                flavor = ["--flavor=ld.lld"] if who == "ld.lld" else []
                check("out", [*flavor, "-r", *inputs], check.style(who), cwd=here)
                done += 1
        return done

    # Members that need each other. LLD keeps the weak definition of the one that it reads first.
    cycle = where/"cycle"
    cycle.mkdir()
    for i, (name, needed) in enumerate((("start", "last"), ("first", "last"), ("last", "first"))):
        weak = "" if name == "start" else f".weak shared\nshared: .byte {i}\n"
        assembled(cycle, i, f".text\n.globl {name}\n{name}: .byte {i+100}\n{weak}.quad {needed}\n"+STACK)
    subprocess.run(["ar", "crs", "cycle.a", "1.o", "2.o"], cwd=cycle, check=True)
    for who in ("gnu", "lld", "ld.bfd", "ld.lld"):
        tool = [str(where/"bin"/who), "--no-incremental", "--no-fork"] if who.startswith("ld") else [check.bench.linkers[who]]
        run(*tool, "-r", str(cycle/"0.o"), str(cycle/"cycle.a"), "-o", str(cycle/who))
        check(cycle/who, [*(["--flavor=ld.lld"] if who == "ld.lld" else []), "-r", str(cycle/"0.o"), str(cycle/"cycle.a")], check.style(who))

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        require(sum(pool.map(project, range(60))) > 80, "few links")
        # A C program with everything it needs from libc.a.
        (where/"main.c").write_text('#include <stdio.h>\nint main(int n, char **v) {return printf("%d %s", n, *v);}')
        run("gcc", "-g", "-c", str(where/"main.c"), "-o", str(where/"main.o"))
        inputs = [str(where/"main.o"), *(run("gcc", f"-print-file-name={n}").strip() for n in ("crt1.o", "libc.a"))]

        def program(who):
            tool = [str(where/"bin"/who), "--no-incremental", "--no-fork"] if who.startswith("ld") else [check.bench.linkers[who]]
            run(*tool, "-r", *inputs, "-o", str(where/f"{who}.o"))
            check(where/f"{who}.o", [*(["--flavor=ld.lld"] if who == "ld.lld" else []), "-r", *inputs], check.style(who))

        list(pool.map(program, ("gnu", "lld", "ld.bfd", "ld.lld")))


LIBRARY = """
__thread int open_ = 3; static __thread int own = 4; int data = 5; static int hidden = 6;
extern int ext(int);
int pub(int x) { return x+data+hidden+open_+own; }
__attribute__((visibility("hidden"))) int hid(int x) { return pub(x)+ext(x); }
int (*table[])(int) = {pub, hid, ext};
int go(int x) { return hid(table[x](x)); }
"""
THROWS = """
#include <cstdio>
#include <map>
#include <stdexcept>
#include <string>
static thread_local int own = 3;
static int counter;
__attribute__((noinline)) static int choose(int x) {
  switch (x) { case 0: return 3; case 1: return 7; case 2: return counter; case 3: return 9; case 4: return 11; default: return own; }
}
int main(int n, char **) {
  std::map<std::string, int> m;
  m["one"] = n;
  try {
    if (n > 5) throw std::runtime_error("bad");
    printf("%d %d\\n", choose(n), m["one"]);
  } catch (std::exception &e) { puts(e.what()); }
}
"""


def numbered(data):
    """The number of each global name in the symbol table."""
    start, stop = span(data, ".symtab")
    names, _ = span(data, ".strtab")
    out = {}
    for n, p in enumerate(range(start, stop, 24)):
        name, info = struct.unpack_from("<IB", data, p)
        if info >> 4:
            out[data[names+name:data.index(0, names+name)].decode()] = n
    return out


RETAINED = """.text
.globl _start,other
.type _start,@function
_start: .cfi_startproc
 .cfi_personality 0x1b,judge
 .cfi_lsda 0x1b,table
 call one
 call two
 mov c@gottpoff(%rip),%rax
 mov a@GOTPCREL(%rip),%rax
 mov a@GOTPCREL(%rip),%ecx
 mov text(%rip),%eax
 ret
 .cfi_endproc
.size _start,.-_start
other: ret
.globl judge
.type judge,@function
judge: ret
.macro fn name,target
 .section .text.\\name,"ax"
 .global \\name
 .type \\name,@function
 \\name: .cfi_startproc
 mov \\target(%rip),%eax
 ret
 .cfi_endproc
 .size \\name,.-\\name
.endm
fn one,a
fn two,b
fn unused,b
.globl alias
.set alias,one
.data
.globl a,b
a: .long 4
b: .long 4
.quad one,alias,near+4,.rodata+1
.local near
near: .quad 7
.section .tdata,"awT"
.globl c
c: .long 3
.section .rodata,"a"
.byte 5,6,7,8
.section .rodata.str1.1,"aMS",@progbits,1
text: .asciz "text"
.section .gcc_except_table,"a"
table: .long 1
.section .debug_addr,"",@progbits
.long 20
.short 5
.byte 8,0
.quad _start,one
"""+STACK
RETAINED_MORE = """.section .text.more,"ax"
.globl more
more: .cfi_startproc
 call one
 .cfi_endproc
.size more,.-more
.data
.local near
near: .quad more,near+8,b+2
"""+STACK


STRIPPED = """.text
.globl _start,one,alias,unused
_start: mov one(%rip),%eax
 ret
unused: nop
.data
one:
alias: .quad one,alias,.data+3,.text+1
.section .debug_addr,"",@progbits
.quad _start
"""


def stripped_records(check, where):
    """GNU-style links keep just the names needed by records. LLD refuses the pair."""
    linkers = check.bench.linkers
    obj = assembled(where, "names", STRIPPED)
    local = assembled(where, "local", ".text\n.globl _start\n_start: ret\n.data\n.quad .text+1\n")
    more = assembled(where, "more", ".data\n.quad .text\n.text\nnop\n")
    out = where/"app"
    lld = where/"ld.lld"
    lld.symlink_to(Path(linkers["bald"]).resolve())
    for linker in (linkers["lld"], str(lld)):
        run(linker, "--emit-relocs", "--strip-all", obj, "-o", str(out), failure="--strip-all and --emit-relocs")
    for who in ("gnu", "bald"):
        style = check.style(who)
        cmd = [linkers[who], *(["--no-incremental", "--no-fork"] if who == "bald" else []), "-o", str(out)]
        for mode in (["-static"], ["-pie", "--no-dynamic-linker"]):
            args = [*mode, "--emit-relocs", "--strip-all", obj]
            run(*cmd, *args)
            data = out.read_bytes()
            rank = numbered(data)
            require(set(rank) == {"one", "alias"}, (who, mode, rank))
            require("Matched 5 retained relocations" in check(out, args, style), (who, mode))
            if who == "gnu":
                # Neither option needs a writer when comparing a stripped file.
                both = [*args, "--compress-debug-sections=zstd"]
                run(*cmd, *both)
                require("Matched 5 retained relocations" in check(out, both, style), (who, both))
                out.write_bytes(data)
            start, end = span(data, ".rela.data")
            first = next(p for p in range(start, end, 24) if struct.unpack_from("<I", data, p+12)[0] == rank["one"])
            copies = [(i, flipped(data, first+i), "retained relocations") for i in (0, 7, 8, 11, 12, 15, 16, 23)]
            copies.append(("same address", written(data, first+12, "<I", rank["alias"]), "retained relocations"))
            copies.append(("duplicate", data[:start]+data[start+24:start+48]+data[start+24:], "retained relocations"))
            copies.append(("missing", written(data, first+8, "<I", 0), "retained relocations"))
            copies.append(("field", flipped(data, span(data, ".text")[0]+2), ""))
            if "-pie" in mode:
                copies.append(("dynamic addend", flipped(data, span(data, ".rela.dyn")[0]+16), "retained relocations"))
            missed = check.missed(out, copies, args, style)
            require(not missed, (who, mode, missed))
        args = ["-static", "-s", "-q", local]
        run(*cmd, *args)
        data = out.read_bytes()
        require(not numbered(data), who)
        check(out, args, style)
        record = span(data, ".rela.data")[0]
        check.damaged(flipped(data, record+16), args, style, wrong="retained relocations")
        run(*cmd, "-static", "-q", local)
        check(out, args, style, wrong="symbol table")
        # A record cannot locate its own contribution in a concatenation.
        run(*cmd, *args, more)
        check(out, [*args, more], style, unsupported="no independent")
        run(*cmd, "-static", "-s", local)
        check(out, args, style, unsupported="without a symbol table")
        run(*cmd, "-r", local)
        check(out, ["-r", "-s", "-q", local], style, unsupported="--strip-all with -r")


def retained_comdat(check, where):
    """Only the first copy contributes a function and an unwind relocation."""
    source = """.section .text.f,"axG",@progbits,f,comdat
.weak f
.type f,@function
f: .cfi_startproc
.rept {count}
nop
.endr
ret
.cfi_endproc
.size f,.-f
""" + STACK
    copies = [assembled(where, f"group{n}", source.format(count=n)) for n in (1, 2)]
    out = where/"comdat"
    style = check.style("gnu")
    for order in (copies, copies[::-1]):
        args = ["-static", "-e", "f", "--emit-relocs", *order]
        run(check.bench.linkers["gnu"], *args, "-o", str(out))
        check(out, args, style)
        data = out.read_bytes()
        start, stop = span(data, ".rela.eh_frame")
        require(stop-start == 24, "expected one retained FDE relocation")
        check.damaged(written(data, start+8, "<I", 0), args, style, wrong="retained relocations")
        check.damaged(flipped(data, start+16), args, style, wrong="retained relocations")
        # The discarded copy cannot justify a second record for the winner.
        header = section(data, ".rela.eh_frame")[-1]
        extra = bytearray(data + data[start:stop]*2)
        struct.pack_into("<QQ", extra, header+24, len(data), 48)
        check.damaged(extra, args, style, wrong="retained relocations: one of no input")
        # GNU ld 2.44 retains an empty marker where 2.42 emits none.
        for row in rows(data):
            if row[0] == ".note.GNU-stack" and row[3]:
                frame = section(data, ".eh_frame")
                require(row[3] == frame[3]+frame[5], row)
                for offset in (8, 16):
                    check.damaged(flipped(data, row[-1]+offset), args, style, wrong="section headers")
                check.damaged(flipped(data, row[-1]+32), args, style, wrong=".note.GNU-stack comes from no input")


def retained(check, where):
    """The records of `--emit-relocs`. Every byte of them has a meaning."""
    retained_comdat(check, where)
    lld = where/"ld.lld"
    lld.symlink_to(Path(check.bench.linkers["bald"]).resolve())
    objects = [assembled(where, "first", RETAINED), assembled(where, "second", RETAINED_MORE)]
    linkers = {**check.bench.linkers, "bald as lld": str(lld)}
    names = "gnu", "lld", "bald", "bald as lld"
    for who, mode in itertools.product(names, (["-static"], ["-pie", "--no-dynamic-linker"])):
        out = where/f"{who}{mode[0]}"
        argv = [*(["--flavor=ld.lld"] if who == "bald as lld" else []), *mode, "--no-gc-sections", "-e", "_start", "--emit-relocs", *objects]
        own = ["--no-incremental", "--no-fork"] if who.startswith("bald") else []
        run(linkers[who], *own, *[a for a in argv if not a.startswith("--flavor")], "-o", str(out))
        check(out, argv, check.style(who))
        data = out.read_bytes()
        copies = []
        wrong = lambda what, bad, part, copies=copies: copies.append((what, bad, part))
        tables = [r for r in rows(data) if r[1] == 4 and not r[2] & 2]
        require(len(tables) >= 4 or who == "lld", (who, mode, tables))
        kept = "retained relocations"
        for row in tables:
            start, size = row[4], row[5]
            for at in range(start, start+size, 24):
                if struct.unpack_from("<I", data, at+8)[0] == 0:
                    continue
                # The first and last byte of each field.
                for i in (0, 7, 8, 11, 12, 15, 16, 23):
                    wrong((row[0], (at-start)//24, i), flipped(data, at+i), kept)
                # A repeated record hides a missing one.
                if size > 24:
                    other = start+(at-start+24) % size
                    if data[at:at+24] != data[other:other+24]:
                        wrong((row[0], (at-start)//24, "repeated"), data[:at]+data[other:other+24]+data[at+24:], kept)
        # Two names of one address, a name and its section, and names in debug information.
        rank = numbered(data)
        for table, old, new in ((".rela.data", "one", "alias"), (".rela.data", "alias", "one"), (".rela.debug_addr", "one", "alias"),
                                (".rela.debug_addr", "_start", "other"), (".rela.text", "one", "alias"),
                                (".rela.eh_frame", "judge", "other")):
            at = [p for p in range(*span(data, table), 24) if struct.unpack_from("<I", data, p+12)[0] == rank[old]]
            require(at, (who, table, old))
            wrong((table, old, new), written(data, at[0]+12, "<I", rank[new]), kept)
        # The bytes at a record's place.
        for name, offset in ((".debug_addr", 8), (".data", 8)) if mode == ["-static"] else ((".debug_addr", 8),):
            wrong((name, offset), flipped(data, span(data, name)[0]+offset), "")
        missed = check.missed(out, copies, argv, check.style(who))
        require(not missed, (who, mode, missed))
        # Nothing vouches for the dynamic records but the program.
        plain = where/f"{out.name} plain"
        run(linkers[who], *own, *[a for a in argv if a != "--emit-relocs" and not a.startswith("--flavor")], "-o", str(plain))
        check(plain, argv, check.style(who), wrong=kept)
        check(out, [a for a in argv if a != "--emit-relocs"], check.style(who), wrong=kept)
        if "lld" in who:
            check(out, [*argv, "--strip-all"], check.style(who), unsupported="--emit-relocs")
        else:
            check(out, [*argv, "--strip-all"], check.style(who), wrong="debug information")
        # Nothing here is folded, which the option allows.
        check(out, [*argv, "--icf=all"], check.style(who))

    (where/"library.c").write_text(LIBRARY)
    (where/"program.cc").write_text(THROWS)
    run("gcc", "-g", "-O1", "-fPIC", "-c", str(where/"library.c"), "-o", str(where/"library.o"))
    run("g++", "-g", "-O1", "-ffunction-sections", "-c", str(where/"program.cc"), "-o", str(where/"program.o"))

    def real(job):
        who, flags = job
        file = "library.o" if "-shared" in flags else "program.o"
        out = where/f"{who}{''.join(flags)}"
        argv = driver_arguments("g++", *flags, str(where/file), "-Wl,--emit-relocs,--build-id=none", "-o", str(out))
        own = ["--no-incremental", "--no-fork"] if who.startswith("bald") else []
        run(linkers[who], *own, *argv)
        # Only GNU ld keeps what the notes for probes name.
        check(out, [*(["--flavor=ld.lld"] if "lld" in who else []), *argv], check.style(who))
        out.unlink()
    modes = (["-shared"], ["-pie"], ["-static"], ["-static", "-Wl,--gc-sections"])
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(real, itertools.product(names, modes)))


FOLDED = """
extern const int source;
__attribute__((noinline)) static int hidden(int x) {{__asm__ volatile(""); return x*{factor}+source;}}
__attribute__((noinline)) int leaf_{name}(int x) {{__asm__ volatile(""); return hidden(x)+1;}}
int top_{name}(int x) {{return leaf_{name}(x)+2;}}
"""
FOLDS = """
extern int top_a(int), top_b(int), other(int);
int (*volatile pointer)(int) = other;
const int source = 42;
int other(int x) {return x-source;}
void _start(void) {long rc=top_a(1)+top_b(2)+pointer(3); __asm__ volatile ("syscall"::"a"(60L),"D"(rc):"rcx","r11","memory");}
"""


def folded(check, where, clang):
    """Functions that `--icf` has given one address. Their names, debug information and kept records still
    have to say which is which."""
    lld = where/"ld.lld"
    lld.symlink_to(Path(check.bench.linkers["bald"]).resolve())
    linkers = {**check.bench.linkers, "bald as lld": str(lld)}

    def compile_(name, text):
        (where/f"{name}.c").write_text(text)
        run(clang, "-c", "-g", "-gdwarf-5", "-O1", "-ffreestanding", "-fPIE", "-ffunction-sections", "-fno-stack-protector",
            "-fasynchronous-unwind-tables", str(where/f"{name}.c"), "-o", str(where/f"{name}.o"))
        return str(where/f"{name}.o")
    start, one, two = compile_("start", FOLDS), compile_("a", FOLDED.format(name="a", factor=7)), compile_("b", FOLDED.format(name="b", factor=7))
    # The same sizes and names, but another function.
    changed = compile_("changed", FOLDED.format(name="b", factor=9))
    for who, mode, more in itertools.product(("lld", "bald", "bald as lld"), (["-static"], ["-pie", "--no-dynamic-linker"]),
                                             ([], ["--emit-relocs"], ["--gc-sections"])):
        what = who, mode[0], *more
        out = where/"".join(what)
        table = where/f"{out.name}.map"
        flavor = ["--flavor=ld.lld"] if who == "bald as lld" else []
        common = [*flavor, *mode, *more, "-e", "_start", "--build-id=none", "--eh-frame-hdr", f"-Map={table}"]
        argv = [*common, "--icf=all", start, one, two]
        own = ["--no-incremental", "--no-fork"] if who.startswith("bald") else []
        run(linkers[who], *own, *[a for a in argv if not a.startswith("--flavor")], "-o", str(out))
        style = check.style(who)
        check(out, argv, style)
        data = out.read_bytes()
        value = {n: symbol(data, n)[0] for n in ("top_a", "top_b", "leaf_a", "leaf_b", "other", "_start")}
        require(value["top_a"] == value["top_b"] and value["leaf_a"] == value["leaf_b"], (what, value))
        # Only the option allows it, and only for equal functions.
        check(out, [a for a in argv if a != "--icf=all"], style, wrong="")
        check(out, [*common, "--icf=all", start, one, changed], style, wrong="")
        # A file without folding is right too.
        plain = where/f"{out.name}plain"
        apart = [a.replace(str(table), f"{plain}.map") for a in argv]
        run(linkers[who], *own, *[a for a in apart if a != "--icf=all" and not a.startswith("--flavor")], "-o", str(plain))
        check(plain, apart, style)
        copies = []
        wrong = lambda name, bad, part, copies=copies: copies.append((name, bad, part))
        for name in value:
            at = symbol(data, name)[1]
            # The first and last byte of the name, value and size, the type and the section.
            for i in (0, 4, 6, 8, 11, 15, 16, 23):
                wrong((name, i), flipped(data, at+i), "")
        # The names of folded functions stay on their own function.
        for a, b in (("top_a", "leaf_a"), ("top_b", "leaf_b"), ("top_b", "other")):
            wrong((a, "as", b), written(data, symbol(data, a)[1]+8, "<Q", value[b]), "")
        at, to = symbol(data, "top_a")[1], symbol(data, "leaf_b")[1]
        wrong("swapped names", written(written(data, at, "<I", struct.unpack_from("<I", data, to)[0]), to, "<I",
                                       struct.unpack_from("<I", data, at)[0]), "")
        # A folded function can be gone from the debug information, but not every one at the address.
        first, stop = span(data, ".debug_addr")
        for name in ("top_a", "leaf_a", "other"):
            word = struct.pack("<Q", value[name])
            bad = bytearray(data)
            spots = [p for p in range(first, stop-7) if data[p:p+8] == word]
            require(spots, (what, name))
            for p in spots:
                bad[p:p+8] = bytes(8)
            wrong((name, "gone"), bytes(bad), "debug information")
            wrong((name, "elsewhere"), written(data, spots[0], "<Q", value["_start"]), "")
        if more == ["--emit-relocs"]:
            rank = numbered(data)
            # The one call to a leaf is in a folded function, so its record can come from either copy.
            twin = {rank["leaf_a"], rank["leaf_b"]}
            for row in [r for r in rows(data) if r[1] == 4 and not r[2] & 2]:
                begin, size = row[4], row[5]
                for at in range(begin, begin+size, 24):
                    if struct.unpack_from("<I", data, at+8)[0] == 0:
                        continue
                    target, = struct.unpack_from("<I", data, at+12)
                    for i in (0, 7, 8, 11, 12, 15, 16, 23):
                        if i != 12 or {target, target ^ 1} != twin:
                            wrong((row[0], (at-begin)//24, i), flipped(data, at+i), "retained relocations")
                    other = begin+(at-begin+24) % size
                    if data[at:at+24] != data[other:other+24]:
                        wrong((row[0], (at-begin)//24, "repeated"), data[:at]+data[other:other+24]+data[at+24:], "retained relocations")
            # Both names have the same address, but the call names one of them.
            for old, new in (("top_a", "top_b"), ("top_b", "top_a")):
                at = [p for p in range(*span(data, ".rela.text"), 24) if struct.unpack_from("<I", data, p+12)[0] == rank[old]]
                require(at, (what, old))
                wrong((old, "called", new), written(data, at[0]+12, "<I", rank[new]), "retained relocations")
        missed = check.missed(out, copies, argv, style)
        require(not missed, (what, len(missed), missed[:20]))


def twins(check, where, clang):
    """Two local functions share a section and a line table, but not a name."""
    (where/"multi.c").write_text(MULTI)
    run(clang, "-ffreestanding", "-fno-pie", "-gdwarf-5", "-O1", "-c", str(where/"multi.c"), "-o", str(where/"multi.o"))
    argv = [*PLAIN, str(where/"multi.o")]
    data = link(check, "bald", where/"app", *argv)
    check(where/"app", argv)
    start, stop = span(data, ".debug_addr")
    one, two = (data.index(struct.pack("<Q", symbol(data, n)[0]), start, stop) for n in ("first", "second"))
    changed = bytearray(data)
    changed[two:two+8] = changed[one:one+8]
    check.damaged(bytes(changed), argv, wrong="debug information")
    # Exchange their names in the symbol table.
    a, b = symbol(data, "first")[1], symbol(data, "second")[1]
    changed = bytearray(data)
    changed[a:a+4], changed[b:b+4] = data[b:b+4], data[a:a+4]
    check.damaged(bytes(changed), argv, wrong="")


def packages(check, where, clang):
    """A program that can be anywhere, and a library, before and after `strip`."""
    for name, flags in (("_start", ["-pie", "--no-dynamic-linker", "-e", "_start"]), ("exported", ["-shared", "-soname", "libtest.so"])):
        here = where/name
        here.mkdir(parents=True)
        argv = ["--hash-style=both", *flags, "main.o", "--separate-debug-file=app.debug"]

        def build(number):
            (here/"main.c").write_text(("\n" if number == 7 else "")+f"int {name}(int x) {{return x + {number};}}")
            run(clang, "-ffreestanding", "-fPIC", "-gdwarf-5", "-O1", "-c", str(here/"main.c"), "-o", str(here/"main.o"))
            subprocess.run([check.bench.linkers["bald"], "--no-incremental", "--no-fork", *argv, "-o", "app"], cwd=here, check=True)
            subprocess.run(["objcopy", "--strip-all", "app", "stripped"], cwd=here, check=True)
            return [(here/n).read_bytes() for n in ("app", "stripped", "app.debug")]

        _, old, old_debug = build(7)
        app, stripped, debug = build(8)
        check("app", argv, cwd=here)
        check("app", argv, "--stripped=stripped", cwd=here)
        (here/"old").write_bytes(old)
        check("app", argv, "--stripped=old", wrong="", cwd=here)
        changed = refresh(old, debug)
        (here/"old").write_bytes(changed)
        check("app", argv, "--stripped=old", wrong="stripped file", cwd=here)
        for companion in (flipped(debug, span(debug, ".debug_info")[0]), old_debug):
            (here/"bad.debug").write_bytes(companion)
            (here/"bad.stripped").write_bytes(refresh(stripped, companion))
            check.damaged(refresh(app, companion), argv, "--debug-file=bad.debug", "--stripped=bad.stripped", wrong="", cwd=here)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("reference")
    parser.add_argument("--bald", required=True)
    parser.add_argument("--clang", default="clang")
    parser.add_argument("--only", help="run only this part")
    args = parser.parse_args()
    # Bald chooses its options and map format by this name.
    with tempfile.TemporaryDirectory(prefix="system-link-debug-") as d:
        where = Path(d)
        (where/"bin").mkdir()
        bald = where/"bin/ld.bfd"
        bald.symlink_to(Path(args.bald).resolve())
        tool = str(Path(args.reference).resolve().with_name("SystemLinkCompareDebugMain"))
        bench = Bench(args.reference, str(bald))
        clang = args.clang
        parts = {
            "stripped-records": stripped_records,
            "compression": compression, "digests": digests, "identities": identities, "notes": notes,
            "gcc": lambda c, w: separate(c, w, "gcc"), "clang": lambda c, w: separate(c, w, clang), "tables": tables,
            "units": lambda c, w: split_units(c, w, clang), "twins": lambda c, w: twins(c, w, clang),
            "folded": lambda c, w: folded(c, w, clang),
            "packages": lambda c, w: packages(c, w, clang), "objects": objects, "orders": orders, "retained": retained,
        }
        # These two fill every processor by themselves.
        wide = {"scan": scan, "everything": lambda c, w: everything(c, w, clang)}
        checkers = []

        def part(item):
            name, action = item
            if args.only in (None, name):
                (where/name).mkdir()
                checkers.append(Checker(tool, bench, where/name))
                action(checkers[-1], where/name)

        with ThreadPoolExecutor(os.cpu_count()) as pool:
            list(pool.map(part, parts.items()))
        for item in wide.items():
            part(item)
        print(f"accepted {sum(c.accepted for c in checkers)} files and rejected {sum(c.rejected for c in checkers)} damaged ones")


if __name__ == "__main__":
    main()
