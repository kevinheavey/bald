#!/usr/bin/env python3
"""Check the Mach-O tables that MachoLinkTables*.lean read and write.

Links small programs with ld64.lld and Bald. For each image, the Lean
readers must find what LLVM's tools and hashlib find in every table. The
Lean writers then make each table again from those contents. A new image
with the new tables in place of the old must mean the same to LLVM's
tools, and must run the same under scripts/macho_dyld_emulator.py.

Run this with `scripts/check-lean-formats.py --format macho`, which says
where the Lean commands and both linkers are.
"""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent
CHECKER = Path(os.environ["LEAN_PATH"].split(":")[0]) / "MachoLinkTablesMain"
CLANG = os.environ.get("CLANG", "clang")
LC_SEGMENT_64, LC_SYMTAB, LC_DYSYMTAB, LC_CODE_SIGNATURE = 0x19, 2, 0xB, 0x1D
LC_EXPORTS, LC_FIXUPS = 0x80000033, 0x80000034

EMULATOR = [sys.executable]
if not importlib.util.find_spec("unicorn"):
    EMULATOR = ["uv", "run", "--quiet", "--no-project", "--with", "unicorn==2.1.4", "python"]
EMULATOR.append(ROOT / "scripts/macho_dyld_emulator.py")

LIBSYSTEM = """--- !tapi-tbd
tbd-version: 4
targets: [ arm64-macos, arm64e-macos, x86_64-macos ]
install-name: '/usr/lib/libSystem.B.dylib'
exports:
  - targets: [ arm64-macos, arm64e-macos, x86_64-macos ]
    symbols: [ _printf, _puts, __tlv_bootstrap, dyld_stub_binder, ___gxx_personality_v0, __Unwind_Resume,
               ___cxa_begin_catch, ___cxa_end_catch, ___cxa_allocate_exception, ___cxa_free_exception,
               ___cxa_throw, __ZSt9terminatev, __ZTIi ]
...
"""

SOURCES = {
    # Exceptions, thread-locals, imports and weak definitions.
    "main.cc": """
extern "C" int printf(const char *, ...);
int thrower(int);
extern int table[], (*handlers[])(int);
thread_local int counter = 5;
struct Guard { int *p; ~Guard() { ++*p; } };
__attribute__((weak)) int weakling(int x) { return x + 1; }
int guarded(int x, int *p) { Guard g{p}; return thrower(x); }
int main() {
  int n = 0, s = 0;
  for (int i = 0; i < 4; i++) {
    try { s += guarded(i, &n) + handlers[i % 2](i); } catch (int e) { s += 100 * e; }
  }
  counter += n;
  printf("%d %d %d %d\\n", s, n, counter, weakling(table[2]));
  return s & 63;
}
""",
    "other.cc": """
extern "C" int printf(const char *, ...);
int thrower(int x) { if (x & 1) throw x; return x * 3; }
int table[] = {1, 2, 3};
static int one(int x) { return x + 10; }
int two(int x) { return x + 20; }
int (*handlers[])(int) = {one, two};
int *inside = &table[1];
int (*out)(const char *, ...) = printf;
""",
    # Addends that need the second import format, an optional import, an
    # absolute export, and pointers on several pages.
    "addends.s": """
.data
.p2align 3
.globl _pointers
_pointers: .quad _printf+0x12345
.quad _printf-8
.quad _printf+200
.quad _puts
.weak_reference _optional
.quad _optional
.globl _absolute
.set _absolute, 0x1234
.space 40000
.quad _pointers+16
.subsections_via_symbols
""",
    # An addend that needs the third format, a tagged pointer, and an
    # exported thread-local.
    "wide.s": """
.data
.p2align 3
.globl _far
_far: .quad _printf+0x123456789
.quad _far+0xab00000000000000
.section __DATA,__thread_vars,thread_local_variables
.globl _local
_local: .quad __tlv_bootstrap
.quad 0
.quad _local$tlv$init
.section __DATA,__thread_data,thread_local_regular
_local$tlv$init: .long 7
.subsections_via_symbols
""",
    # The first three become signed pointers, which only arm64e has.
    "signed.s": """
.data
.p2align 3
.globl _signed
_signed: .quad _printf
.quad _signed
.quad _printf
.quad _printf-8
.quad _signed
.subsections_via_symbols
""",
}
# The pointers of signed.s, where {} is the address of _signed.
SIGNED = [
    "bind library 0 _printf 0 key 0 diversity 42 address",
    "rebase {} key 3 diversity 65535",
    "bind library 0 _printf 0 key 1 diversity 0",
    "bind library 0 _printf -8",
    "rebase {}",
]
# Space for the new unwind info, which must stay in the text segment.
SOURCES["room.s"] = ".section __TEXT,__room\n.p2align 3\n.space 48000\n"
# Enough functions with different frames for several pages of unwind info.
SOURCES["many.c"] = "int use(int *);\n" + "".join(
    f"int f{i}(int x) {{ int a[{1 + i % 97 * 4}]; a[0] = x; {'return x;' if i % 3 else 'return use(a) + 1;'} }}\n"
    for i in range(1500))


def run(*command, ok=True):
    result = subprocess.run([str(c) for c in command], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if ok and result.returncode:
        raise RuntimeError(f"{' '.join(map(str, command))}\n{result.stdout}")
    return result.stdout if ok else result


def tool(*names):
    for name in names:
        if found := shutil.which(name):
            return found
    sys.exit(f"missing {names[0]}")


class MachO:
    def __init__(self, data):
        self.data = data
        cpu, subtype = struct.unpack_from("<II", data, 4)
        self.arch = {0x01000007: "x86_64", 0x0100000C: "arm64e" if subtype & 0xFF == 2 else "arm64"}[cpu]
        self.commands, self.segments, self.sections, self.places = {}, [], {}, {}
        at = 32
        for _ in range(struct.unpack_from("<I", data, 16)[0]):
            command, size = struct.unpack_from("<II", data, at)
            self.commands.setdefault(command, at)
            if command == LC_SEGMENT_64:
                address, memory, offset, stored = struct.unpack_from("<4Q", data, at + 24)
                self.segments.append((address, memory, offset, stored))
                if data[at + 8:at + 24].rstrip(b"\0") == b"__LINKEDIT":
                    self.linkedit = at
                for i in range(struct.unpack_from("<I", data, at + 64)[0]):
                    self.sections[data[at + 72 + 80 * i:][:16].rstrip(b"\0").decode()] = at + 72 + 80 * i
            at += size
        self.base = next((a for a, _, offset, stored in self.segments if offset == 0 and stored), None)
        for command, kind in ((LC_EXPORTS, "exports"), (LC_FIXUPS, "fixups"), (LC_CODE_SIGNATURE, "signature")):
            if command in self.commands:
                self.places[kind] = struct.unpack_from("<II", data, self.commands[command] + 8)
        if "__unwind_info" in self.sections:
            _, size, offset = self.section("__unwind_info")
            self.places["unwind"] = offset, size
        name = next((n for n in ("__stubs", "__auth_stubs") if n in self.sections), None)
        if name:
            address, size, offset = self.section(name)
            self.places["stubs"] = offset, address, size // {"x86_64": 6}.get(self.arch, 16 if name == "__auth_stubs" else 12)
            self.stubs = name

    def section(self, name):
        return struct.unpack_from("<QQI", self.data, self.sections[name] + 32)

    def resize(self, data, size):
        """Let the last segment cover a file of `size` bytes."""
        stored = size - self.segments[-1][2]
        struct.pack_into("<Q", data, self.linkedit + 32, -(-stored // 0x4000) * 0x4000)
        struct.pack_into("<Q", data, self.linkedit + 48, stored)

    def stub_names(self):
        """What the indirect symbol table says that each stub calls."""
        first = struct.unpack_from("<I", self.data, self.sections[self.stubs] + 68)[0]
        symbols, _, strings, _ = struct.unpack_from("<4I", self.data, self.commands[LC_SYMTAB] + 8)
        indirect = struct.unpack_from("<I", self.data, self.commands[LC_DYSYMTAB] + 56)[0]
        names = []
        for i in range(self.places["stubs"][2]):
            symbol = struct.unpack_from("<I", self.data, indirect + 4 * (first + i))[0]
            at = strings + struct.unpack_from("<I", self.data, symbols + 16 * symbol)[0]
            names.append(self.data[at:self.data.index(b"\0", at)].decode())
        return names


def file_word(data, address):
    start, _, offset, _ = next(s for s in MachO(data).segments if s[0] <= address < s[0] + s[3])
    return struct.unpack_from("<Q", data, offset + address - start)[0]


def sign_pointers(path):
    """Clang 18 has no syntax for the pointers that SIGNED starts with."""
    data = bytearray(path.read_bytes())
    _, _, offset, _, relocations, count = struct.unpack_from("<QQ4I", data, MachO(data).sections["__data"] + 32)
    for key, diversity, address, place in (0, 42, 1, 0), (3, 65535, 0, 8), (1, 0, 0, 16):
        struct.pack_into("<Q", data, offset + place, 1 << 63 | key << 49 | address << 48 | diversity << 32)
        for i in range(count):
            where, info = struct.unpack_from("<II", data, relocations + 8 * i)
            if where == place:
                # ARM64_RELOC_AUTHENTICATED_POINTER.
                struct.pack_into("<I", data, relocations + 8 * i + 4, info & 0xFFFFFFF | 11 << 28)
    path.write_bytes(data)


class Tools:
    def __init__(self, work):
        self.objdump = tool("llvm-objdump", "llvm-objdump-18")
        self.linkers = {name: Path(os.environ[f"{name.upper()}_DIR"], "ld64.lld") for name in ("lld", "bald")}
        self.sdk = work / "libSystem.tbd"
        self.sdk.write_text(LIBSYSTEM)

    def exports(self, path):
        """Every export as LLVM prints it, without the order."""
        text = run(self.objdump, "--macho", "--exports-trie", path)
        return sorted(line for line in text.splitlines() if re.match(r"0x|\[re-export\]", line))

    def fixups(self, path):
        """Every pointer as LLVM prints it, except for the stored word."""
        text = run(self.objdump, "--macho", "--dyld-info", path)
        lines = [re.sub(r"(0x\w+\s+)0x\w+", r"\1", line, count=1).split()
                 for line in text.splitlines() if re.match(r"__\w+\s+__\w+\s+0x", line)]
        data = path.read_bytes()
        table, _ = MachO(data).places.get("fixups", (None, 0))
        if table is not None and struct.unpack_from("<I", data, table + 20)[0] == 3:
            # Up to version 22, LLVM reads the name and the flag of an import
            # with a 64-bit addend from the wrong bits.
            imports, names, count = struct.unpack_from("<3I", data, table + 8)
            words = struct.iter_unpack("<QQ", data[table + imports:table + imports + 16 * count])
            known = []
            for word, _ in words:
                at = table + names + (word >> 32)
                known.append([data[at:data.index(b"\0", at)].decode(), *["(weak", "import)"] * (word >> 16 & 1)])
            for line in lines:
                if line[3] == "bind":
                    stored = file_word(data, int(line[2], 16))
                    line[6:] = known[stored & 0xFFFFFF]
        return lines

    def unwind(self, path):
        """Start, encoding, personality and LSDA of each row, and the end."""
        text = run(self.objdump, "--macho", "--unwind-info", path)
        personality = {int(n): int(a, 16) for n, a in re.findall(r"personality\[(\d+)\]: (0x\w+)", text)}
        lsda = {int(f, 16): int(a, 16) for f, a in re.findall(r"function offset=(0x\w+), LSDA offset=(0x\w+)\n", text)}
        rows = []
        for start, code in re.findall(r"function offset=(0x\w+), encoding(?:\[\d+\])?=(0x\w+)", text):
            start, code = int(start, 16), int(code, 16)
            assert bool(code >> 30 & 1) == (start in lsda), (path, hex(start))
            rows.append((start, code & ~0x70000000, personality.get(code >> 28 & 3), lsda.get(start)))
        end = re.findall(r"function offset=(0x\w+), 2nd level page offset=0x0+,", text)
        return rows, int(end[0], 16) if end else None


def signature_contents(data):
    """The fields and page hashes of an ad-hoc signature with one blob."""
    magic, _, count, slot, at = struct.unpack_from(">5I", data)
    assert (magic, count, slot) == (0xFADE0CC0, 1, 0)
    magic, _, _, flags, hashes, name, _, pages, limit, size, kind, _, page = struct.unpack_from(">9I4B", data, at)
    assert (magic, size, kind) == (0xFADE0C02, 32, 2)
    executable = struct.unpack_from(">3Q", data, at + 64)
    name = data[at + name:data.index(b"\0", at + name)].decode()
    hashes = [data[at + hashes + 32 * i:][:32].hex() for i in range(pages)]
    return (name, flags, limit, 1 << page, *executable), hashes


def tables(image, path, out):
    """Read and write every table. Returns the printed contents by kind."""
    out.mkdir()
    segments = ":".join(",".join(map(str, s)) for s in image.segments)
    places = [f"{kind}={','.join(map(str, place))}" for kind, place in image.places.items()]
    lines = {}
    for line in run(CHECKER, "tables", path, out, image.arch, image.base, segments, *places).splitlines():
        kind, *rest = line.split()
        lines.setdefault(kind, []).append(rest)
    return lines


def check_contents(tools, image, path, lines):
    """Compare what Lean read with what other tools read."""
    base = image.base
    found = []
    for name, kind, value, *weak in lines.get("export", []):
        # LLVM leaves out the image's address in dylibs, whose base is zero.
        note = {"thread-local": " [per-thread]", "absolute": " [absolute]"}.get(kind, "")
        found.append((int(value), f"{name}{' [weak_def]' if weak else ''}{note}"))
    listed = [line.split("  ", 1) for line in tools.exports(path)]
    assert sorted(found) == sorted((int(a, 16), n) for a, n in listed), (path, found, listed)

    pointers = {}
    if image.arch == "arm64e":
        # LLVM cannot list these, so compare them with the source.
        assert [line[1:] for line in lines["pointer"]] == [
            f"high 0 {line}".format(int(lines["pointer"][0][0])).split() for line in SIGNED], (path, lines["pointer"])
    elif "fixups" in image.places:
        wanted = tools.fixups(path)
        assert len(wanted) == len(lines.get("pointer", [])), path
        for (address, _, high, kind, *rest), (_, _, place, type_, *other) in zip(lines.get("pointer", []), wanted):
            assert int(address) == int(place, 16) and kind == type_, (path, address, place)
            pointers[int(address)] = kind, rest
            if kind == "rebase":
                assert int(rest[0]) + (int(high) << 56) == int(other[0], 16), (path, rest, other)
            else:
                library = " ".join(rest[:rest.index(next(r for r in rest if r.startswith("_")))])
                name, addend = rest[len(library.split())], int(rest[len(library.split()) + 1])
                assert addend % 2**64 == int(other[0], 16), (path, rest, other)
                assert {"library 0": "libSystem", "flat": "flat-namespace"}.get(library, library) == other[1], (rest, other)
                assert name == other[2] and ("optional" in rest) == ("(weak" in other), (path, rest, other)

    if "stubs" in image.places:
        for (slot,), name in zip(lines["stub"], image.stub_names(), strict=True):
            kind, rest = pointers[int(slot)]
            assert name in (rest if kind == "bind" else [name]), (path, name, rest)

    if "unwind" in image.places:
        *rows, (_, end) = lines["unwind"]
        number = lambda s: None if s == "none" else int(s) - base
        rows = [(int(s) - base, int(c), number(p), number(l)) for s, c, p, l in rows]
        assert (rows, int(end) - base) == tools.unwind(path), path

    if "signature" in image.places:
        place, size = image.places["signature"]
        fields, hashes = signature_contents(image.data[place:place + size])
        assert lines["signature"][0] == [str(f) for f in fields] and [h for h, in lines["page"]] == hashes, path
        limit, page = fields[2:4]
        assert limit == place, path
        assert hashes == [hashlib.sha256(image.data[i:min(i + page, limit)]).hexdigest()
                          for i in range(0, limit, page)], path


def rebuild(image, lines, path, out):
    """The image with every table replaced by the one that Lean wrote."""
    data = bytearray((out / "image").read_bytes() if (out / "image").exists() else image.data)
    del data[image.places["signature"][0]:]
    for kind, command in ("exports", LC_EXPORTS), ("fixups", LC_FIXUPS), ("unwind", None):
        if kind not in image.places:
            continue
        new = (out / kind).read_bytes()
        if command:
            data += bytes(-len(data) % 8)
            struct.pack_into("<II", data, image.commands[command] + 8, len(data), len(new))
            data += new
        else:
            room, space, place = image.section("__room")
            assert len(new) <= space, path
            struct.pack_into("<QQI", data, image.sections["__room"] + 32, *image.section("__unwind_info"))
            struct.pack_into("<QQI", data, image.sections["__unwind_info"] + 32, room, len(new), place)
            data[place:place + len(new)] = new
    if "stubs" in image.places:
        place = image.places["stubs"][0]
        new = (out / "stubs").read_bytes()
        assert data[place:place + len(new)] == new, "the stubs changed"
    data += bytes(-len(data) % 16)
    name, flags, _, _, *executable = lines["signature"][0]
    size = 20 + 88 + len(name) + 1 + 32 * -(-len(data) // 4096)
    struct.pack_into("<II", data, image.commands[LC_CODE_SIGNATURE] + 8, len(data), size)
    image.resize(data, len(data) + size)
    path = out / "unsigned"
    path.write_bytes(data)
    run(CHECKER, "sign", path, out / "sign", name, flags, *executable)
    signature = (out / "sign").read_bytes()
    assert len(signature) == size
    return bytes(data) + signature


def refused(image, data, out, *kinds):
    """Whether the Lean reader rejects a damaged table."""
    path = out / "damaged"
    path.write_bytes(data)
    segments = ":".join(",".join(map(str, s)) for s in image.segments)
    places = [f"{k}={','.join(map(str, image.places[k]))}" for k in kinds]
    (out / "scrap").mkdir(exist_ok=True)
    return run(CHECKER, "tables", path, out / "scrap", image.arch, image.base, segments, *places, ok=False).returncode != 0


def check(tools, work, linker, arch, name, objects, options):
    path = work / f"{name}.{arch}.{linker}"
    run(tools.linkers[linker], "-arch", arch, "-platform_version", "macos", "13.0", "13.0", "-fixup_chains",
        "-adhoc_codesign", *options, tools.sdk, *objects, "-o", path)
    original = path.read_bytes()
    image = MachO(original)
    out = work / f"{path.name}.out"
    lines = tables(image, path, out)
    check_contents(tools, image, path, lines)
    place, size = image.places["signature"]
    assert signature_contents(original[place:place + size]) == signature_contents((out / "signature").read_bytes()), path

    again = work / f"{path.name}.again"
    again.write_bytes(rebuild(image, lines, path, out))
    assert tools.exports(path) == tools.exports(again), path
    if arch != "arm64e":
        assert tools.fixups(path) == tools.fixups(again), path
    if "unwind" in image.places:
        assert tools.unwind(path) == tools.unwind(again), path
    # Read the new tables as well, which also checks every page hash.
    fresh = MachO(again.read_bytes())
    second = tables(fresh, again, work / f"{again.name}.out")
    for kind in "pointer", "stub", "unwind":
        assert lines.get(kind) == second.get(kind), (path, kind)
    assert sorted(lines.get("export", [])) == sorted(second.get("export", [])), path

    if name == "program":
        before, after = (json.loads(run(*EMULATOR, arch, p)) for p in (path, again))
        assert before == after and before["out"] == "428 4 9 4\n", (path, before, after)

    # A changed byte in the program must show in the signature. A trie
    # whose root leads to itself must not loop.
    damaged = bytearray(original)
    damaged[image.places["signature"][0] - 1] ^= 1
    assert refused(image, damaged, out, "signature"), path
    if image.places.get("exports", (0, 0))[1] > 8:
        damaged = bytearray(original)
        damaged[image.places["exports"][0]:image.places["exports"][0] + 5] = b"\0\1a\0\0"
        assert refused(image, damaged, out, "exports"), path


def check_samples(tools, work, objects):
    """LLVM must understand every kind of export."""
    path = work / "samples.image"
    run(tools.linkers["lld"], "-arch", "arm64", "-platform_version", "macos", "13.0", "13.0", "-fixup_chains",
        tools.sdk, objects["arm64", "main.cc"], objects["arm64", "other.cc"], "-o", path)
    data = bytearray(path.read_bytes())
    image = MachO(data)
    run(CHECKER, "samples", work / "samples", image.base)
    new = (work / "samples").read_bytes()
    struct.pack_into("<II", data, image.commands[LC_EXPORTS] + 8, len(data), len(new))
    data += new
    image.resize(data, len(data))
    path.write_bytes(data)
    # LLVM adds the image's address to absolute values, though dyld does not.
    value = 0xFEDCBA9876543210 + image.base
    assert tools.exports(path) == [
        "0x100000000  other", "0x100001000  _name", "0x100002000  _local [per-thread]",
        "0x100003000  _chosen [resolver=0x00003010]", "0x100004000  _names [weak_def]",
        f"0x{value:X}  _na [absolute]", "[re-export] _lo (from libSystem)",
        "[re-export] _lone [per-thread] (_alone from libSystem)", "[re-export] _long [weak_def] (_puts from libSystem)"], tools.exports(path)


def main():
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        tools = Tools(work)
        for name, source in SOURCES.items():
            (work / name).write_text(source)
        objects = {}

        def compile_(job):
            arch, name = job
            out = work / f"{name}.{arch}.o"
            run(CLANG, "-target", f"{arch}-apple-macos13", "-O1", "-c", work / name, "-o", out)
            objects[job] = out

        arches = ["arm64", "x86_64"]
        jobs = []
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            list(pool.map(compile_, [("arm64e", "signed.s"), ("arm64e", "room.s"),
                                     *((a, n) for a in arches for n in SOURCES if n != "signed.s")]))
            sign_pointers(objects["arm64e", "signed.s"])
            jobs.append(("bald", "arm64e", "signed", [objects["arm64e", n] for n in ("signed.s", "room.s")], ["-dylib"]))
            for arch in arches:
                object_ = lambda name: objects[arch, name]
                for linker in tools.linkers:
                    lookup = ["-undefined", "dynamic_lookup"]
                    for name, files, options in (
                            ("program", ["main.cc", "other.cc"], []),
                            ("library", ["other.cc"], ["-dylib"]),
                            ("addends", ["addends.s"], ["-dylib", *lookup]),
                            ("wide", ["wide.s"], ["-dylib"]),
                            ("many", ["many.c"], ["-dylib", *lookup])):
                        jobs.append((linker, arch, name, [object_(f) for f in [*files, "room.s"]], options))
            samples = pool.submit(check_samples, tools, work, objects)
            list(pool.map(lambda j: check(tools, work, *j), jobs))
            samples.result()
    print(f"checked and rewrote the tables of {len(jobs)} images")


if __name__ == "__main__":
    main()
