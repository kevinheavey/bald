#!/usr/bin/env python3
"""Compare the Lean rules for Mach-O relocations with ld64.lld and Bald.

Each object is linked by both. The test reads from the finished image where
the linker put every symbol, stub and cell, asks MachoLinkRelocReplay what
the relocations then make of the input sections, and compares all bytes and
all pointers that dyld fills in. Refusals are compared on damaged objects.

scripts/check-lean-formats.py runs this.
"""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

REPLAY = Path(os.environ["LEAN_PATH"]) / "MachoLinkRelocReplay"
LINKERS = {name: Path(os.environ[f"{name.upper()}_DIR"], "ld64.lld") for name in ("lld", "bald")}
CLANG = os.environ.get("CLANG", "clang")
TRIPLES = {"arm64": "arm64-apple-macos13", "arm64e": "arm64e-apple-macos13", "x64": "x86_64-apple-macos13"}
NAMES = {"arm64": "arm64", "arm64e": "arm64e", "x64": "x86_64"}

LITERALS = {2: None, 3: 4, 4: 8, 14: 16}
ZEROFILL = (1, 12, 18)
THREAD_REGULAR, THREAD_ZEROFILL, THREAD_VARIABLES, THREAD_POINTERS = 17, 18, 19, 20


class Image:
    """A Mach-O object or linked image."""

    def __init__(self, path):
        self.data = data = Path(path).read_bytes()
        assert data[:4] == b"\xcf\xfa\xed\xfe", path
        self.sections, self.symbols, self.segments, self.indirect = [], [], [], []
        self.chains = None
        at = 32
        for _ in range(struct.unpack_from("<I", data, 16)[0]):
            command, size = struct.unpack_from("<II", data, at)
            if command == 0x19:
                address, _, offset, _ = struct.unpack_from("<4Q", data, at + 24)
                self.segments.append((address, offset))
                for i in range(struct.unpack_from("<I", data, at + 64)[0]):
                    p = at + 72 + 80 * i
                    name, segment = (data[p + q:p + q + 16].rstrip(b"\0").decode() for q in (0, 16))
                    address, size_, offset, align, reloff, nreloc, flags, r1, r2 = struct.unpack_from("<QQ7I", data, p + 32)
                    self.sections.append(dict(name=name, segment=segment, address=address, size=size_, offset=offset,
                                              kind=flags & 255, r1=r1, r2=r2, table=data[reloff:reloff + 8 * nreloc],
                                              tableat=reloff))
            elif command == 2:
                symoff, count, stroff, _ = struct.unpack_from("<4I", data, at + 8)
                for i in range(count):
                    name, type_, section, desc, value = struct.unpack_from("<IBBHQ", data, symoff + 16 * i)
                    end = data.index(b"\0", stroff + name)
                    self.symbols.append((data[stroff + name:end].decode(), type_, section, desc, value))
            elif command == 0xb:
                offset, count = struct.unpack_from("<II", data, at + 56)
                self.indirect = struct.unpack_from(f"<{count}I", data, offset)
            elif command == 0x80000034:
                self.chains = struct.unpack_from("<I", data, at + 8)[0]
            at += size

    def read(self, address, size):
        for s in self.sections:
            if s["address"] <= address and address + size <= s["address"] + s["size"]:
                if s["kind"] in ZEROFILL:
                    return bytes(size)
                p = s["offset"] + address - s["address"]
                return self.data[p:p + size]
        raise AssertionError(f"{address:#x} is in no section")

    def pointers(self):
        """The words that dyld fills in: address -> a line as the replay prints it."""
        if self.chains is None:
            return {}
        data, base = self.data, self.chains
        _, starts, imports, names, _, format_, _ = struct.unpack_from("<7I", data, base)

        def imported(ordinal):
            if format_ == 3:
                name = struct.unpack_from("<Q", data, base + imports + 16 * ordinal)[0] >> 32
                addend = struct.unpack_from("<q", data, base + imports + 16 * ordinal + 8)[0]
            else:
                width = 4 * format_
                name = struct.unpack_from("<I", data, base + imports + width * ordinal)[0] >> 9
                addend = struct.unpack_from("<i", data, base + imports + 8 * ordinal + 4)[0] if format_ == 2 else 0
            p = base + names + name
            return data[p:data.index(b"\0", p)].decode(), addend

        found = {}
        first = self.segments[0][0]
        for i in range(struct.unpack_from("<I", data, base + starts)[0]):
            if not (info := struct.unpack_from("<I", data, base + starts + 4 + 4 * i)[0]):
                continue
            p = base + starts + info
            _, page, kind, _, _, pages = struct.unpack_from("<IHHQIH", data, p)
            address, offset = self.segments[i]
            for n, start in enumerate(struct.unpack_from(f"<{pages}H", data, p + 22)):
                if start == 0xffff:
                    continue
                at = n * page + start
                while True:
                    word = struct.unpack_from("<Q", data, offset + at)[0]
                    auth = ""
                    if kind in (2, 6):
                        step = (word >> 51 & 0xfff) * 4
                        if word >> 63:
                            name, addend = imported(word & 0xffffff)
                            to = f"bound {name} {addend + (word >> 24 & 255)}"
                        else:
                            target = (word & 0xfffffffff) + (first if kind == 6 else 0)
                            to = f"here {target + ((word >> 36 & 255) << 56)}"
                    else:
                        assert kind in (1, 9, 12), f"pointer format {kind}"
                        step = (word >> 51 & 0x7ff) * 8
                        signed = word >> 63
                        if word >> 62 & 1:
                            name, addend = imported(word & (0xffffff if kind == 12 else 0xffff))
                            if not signed:
                                addend += (word >> 32 & 0x7ffff ^ 0x40000) - 0x40000
                            to = f"bound {name} {addend}"
                        elif signed:
                            to = f"here {(word & 0xffffffff) + first}"
                        else:
                            to = f"here {(word & 0x7ffffffffff) + (0 if kind == 1 else first)}"
                        if signed:
                            auth = f" key {word >> 49 & 3} {word >> 32 & 0xffff} {word >> 48 & 1}"
                    found[address + at] = to + auth
                    if not step:
                        break
                    at += step
        return found


def tool(command, **kw):
    return subprocess.run([str(c) for c in command], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kw)


def assemble(directory, arch, name, source, flags=()):
    suffix = name if "." in name else name + ".s"
    path = directory / suffix
    path.write_text(source)
    output = path.with_suffix(".o")
    done = tool([CLANG, "-target", TRIPLES[arch], *flags, "-c", path, "-o", output])
    assert done.returncode == 0, done.stdout
    return output


def link(linker, arch, output, objects, flags=("-dylib",)):
    return tool([linker, "-arch", NAMES[arch], "-platform_version", "macos", "13", "13", *flags,
                 "-undefined", "dynamic_lookup", *(() if "-static" in flags else ("-fixup_chains",)),
                 "-o", output, *objects])


def replay(lines, path):
    path.write_text("\n".join(lines) + "\n")
    done = tool([REPLAY, path])
    assert done.returncode == 0, done.stdout
    return done.stdout.splitlines()


def describe(image):
    """Where the linker put each name, its stub and its cells."""
    names = {}
    for name, type_, section, desc, value in image.symbols:
        if type_ & 0xe0 or type_ & 0xe in (0, 0xa, 0xc):
            continue
        kind = image.sections[section - 1]["kind"] if type_ & 0xe == 0xe else None
        names[name] = ("constant" if kind is None else "image", value,
                       int(bool(desc & 0x80 and type_ & 1 and not type_ & 0x10)), int(kind == THREAD_VARIABLES))
    stubs, slots, threads = {}, {}, {}
    pointers = image.pointers()
    for s in image.sections:
        if s["kind"] == 8:
            for i in range(s["size"] // s["r2"]):
                stubs[image.symbols[image.indirect[s["r1"] + i]][0]] = s["address"] + i * s["r2"]
        elif s["name"] == "__got" or s["kind"] == THREAD_POINTERS:
            cells = threads if s["kind"] == THREAD_POINTERS else slots
            for at in range(s["address"], s["address"] + s["size"], 8):
                to = pointers.get(at, "").split(" key ")[0].split()
                if to and to[0] == "bound":
                    cells[to[1]] = at
                elif image.chains is not None or image.read(at, 8) != bytes(8):
                    value = int(to[1]) if to else struct.unpack("<q", image.read(at, 8))[0]
                    for name, (home, address, _, _) in names.items():
                        if address == value and (home == "image") == (bool(to) or image.chains is None):
                            cells[name] = at
    return names, stubs, slots, threads, pointers


def pieces(obj, index, section, image, names):
    """Input ranges that stay together, and their output addresses."""
    first, last = section["address"], section["address"] + section["size"]
    if section["kind"] in LITERALS:
        data = obj.read(first, section["size"])
        width, at, rows = LITERALS[section["kind"]], 0, []
        while at < len(data):
            end = at + width if width else data.index(b"\0", at) + 1
            for s in image.sections:
                if not s["name"].startswith("__literal" if width else section["name"]):
                    continue
                body, p = image.read(s["address"], s["size"]), -1
                while (p := body.find(data[at:end], p + 1)) >= 0:
                    if p % width == 0 if width else p == 0 or body[p - 1] == 0:
                        rows.append((first + at, first + end, s["address"] + p))
                        break
            at = end
        return rows
    marks = {}
    for name, type_, number, desc, value in obj.symbols:
        if type_ & 0xee == 0xe and number == index + 1 and name in names and not desc & 0x200:
            marks.setdefault(value, names[name][1])
    if first not in marks:
        # An unnamed start keeps its place only if this is the one input.
        for s in image.sections:
            if (s["segment"].replace("_CONST", ""), s["name"]) == (section["segment"], section["name"]):
                low = min([a - s["address"] for v, a in marks.items()], default=s["size"])
                if low >= min([v - first for v in marks], default=section["size"]):
                    marks[first] = s["address"]
    cuts = sorted(marks)
    return [(a, b, marks[a]) for a, b in zip(cuts, [*cuts[1:], last]) if a < b or section["size"] == 0]


def compare(work, arch, tag, objects, image, slides=True):
    """Check every section of every object against the linked image."""
    names, stubs, slots, threads, pointers = describe(image)
    problems, seen, codes = [], 0, set()
    template = [s for s in image.sections if s["kind"] in (THREAD_REGULAR, THREAD_ZEROFILL)]
    for number, path in enumerate(objects):
        obj = Image(path)
        lines = [f"arch {arch}", f"slides {int(slides)}"]
        rows = [pieces(obj, i, s, image, names) for i, s in enumerate(obj.sections)]
        for i, (name, type_, section, desc, value) in enumerate(obj.symbols):
            home, address, coalesced, descriptor = names.get(name, ("outside", 0, 0, 0))
            if name not in names and type_ & 0xe == 0xe:
                # Linkers drop the names of literals and of `ltmp0`, which starts a section.
                for a, b, out in rows[section - 1]:
                    if a <= value < b:
                        home, address = "image", out + value - a
            cell = [str(t.get(name, "-")) for t in (stubs, slots, threads)]
            lines.append(f"symbol {i} {home} {address} {coalesced} {descriptor} {' '.join(cell)}")
        for i, s in enumerate(obj.sections):
            lines.append(f"start {i} {s['address']}")
            lines += [f"piece {i} {a} {b} {out}" for a, b, out in rows[i]]
        if template:
            lines.append(f"template {min(s['address'] for s in template)} "
                         f"{max(s['address'] + s['size'] for s in template)}")
        # A linker drops the frames that compact unwind information replaces.
        chosen = [i for i, s in enumerate(obj.sections)
                  if (rows[i] or s["name"] != "__eh_frame" or path.name.startswith("frames")) and s["segment"] != "__LD" and s["kind"] not in ZEROFILL and s["size"]]
        for i in chosen:
            s = obj.sections[i]
            data = obj.data[s["offset"]:s["offset"] + s["size"]]
            lines.append(f"section {i} {int(s['kind'] == THREAD_VARIABLES)} 0x{s['table'].hex()} 0x{data.hex()}")
            codes |= {(arch, s["table"][p + 7] >> 4) for p in range(0, len(s["table"]), 8)}
        wanted, fixed = {}, {}
        for line in replay(lines, work / f"{tag}-{number}.job"):
            word, i, *rest = line.split(" ", 3)
            i = int(i)
            if word in ("refused", "missed"):
                problems.append(f"{path.name}: {obj.sections[i]['name']}: {word} {' '.join(rest)}")
            elif word == "bytes":
                wanted[i] = bytes.fromhex(rest[0][2:])
            else:
                to = rest[1].split(" ")
                if to[0] == "bound":
                    to[1] = obj.symbols[int(to[1])][0]
                fixed[i, int(rest[0])] = " ".join(to)
        for i, data in wanted.items():
            s = obj.sections[i]
            if not rows[i]:
                problems.append(f"{path.name}: {s['name']} is not in the output")
            for first, last, out in rows[i]:
                expect, got = bytearray(data[first - s["address"]:last - s["address"]]), bytearray(image.read(out, last - first))
                for at in range(len(expect)):
                    want, have = fixed.get((i, first - s["address"] + at)), pointers.get(out + at)
                    if want or have:
                        seen += 1
                        expect[at:at + 8] = got[at:at + 8] = bytes(8)
                        if want != have:
                            problems.append(f"{path.name}: {s['name']}+{first - s['address'] + at:#x}: "
                                            f"Lean has pointer {want}, the image {have}")
                if s["name"] == "__eh_frame":
                    # Linkers also move distances that have no relocation.
                    # Those belong to the reader of frames.
                    fields = set()
                    for p in range(0, len(s["table"]), 8):
                        offset, info = struct.unpack_from("<II", s["table"], p)
                        fields |= set(range(offset, offset + (1 << (info >> 25 & 3))))
                    for at in set(range(len(expect))) - {f + s["address"] - first for f in fields}:
                        expect[at] = got[at]
                    seen -= len(got) - len(fields)
                if expect != got:
                    at = next(n for n in range(len(got)) if expect[n] != got[n])
                    problems.append(f"{path.name}: {s['name']}+{first - s['address'] + at:#x}: Lean has "
                                    f"{expect[at:at + 8].hex()}, the image {got[at:at + 8].hex()}")
                seen += len(got)
    return problems, seen, codes


DESCRIPTOR = """
.section __DATA,__thread_data,thread_local_regular
.p2align 3
{0}$first: .quad 1
{0}$init: .long 5
.section __DATA,__thread_vars,thread_local_variables
.globl {0}
{0}: .quad __tlv_bootstrap
.quad 0
.quad {0}$init
"""

ARM64 = """
.section __TEXT,__text,regular,pure_instructions
.globl _start_
.p2align 2
_start_:
  bl _ext
  bl _far
  b _far+4
  bl _weak
  adrp x0, _far@PAGE
  add x0, x0, _far@PAGEOFF
  adrp x1, _table@PAGE+16
  add x1, x1, _table@PAGEOFF+16
  ldrb w2, [x1, _table@PAGEOFF+1]
  strh w2, [x1, _table@PAGEOFF+2]
  ldr w2, [x1, _table@PAGEOFF+4]
  ldr x2, [x1, _table@PAGEOFF+8]
  ldr s2, [x1, _table@PAGEOFF+4]
  ldr q2, [x1, _table@PAGEOFF+16]
  ldrsw x2, [x1, _table@PAGEOFF+4]
  prfm pldl1keep, [x1, _table@PAGEOFF+24]
  adrp x3, _ext@GOTPAGE
  ldr x3, [x3, _ext@GOTPAGEOFF]
  adrp x4, _table@GOTPAGE
  ldr x5, [x4, _table@GOTPAGEOFF]
  adrp x4, _weak@GOTPAGE
  ldr x4, [x4, _weak@GOTPAGEOFF]
  adrp x4, _celled@GOTPAGE
  ldr x4, [x4, _celled@GOTPAGEOFF]
  adrp x6, _tv@TLVPPAGE
  ldr x6, [x6, _tv@TLVPPAGEOFF]
  adrp x6, _other_tv@TLVPPAGE
  ldr x6, [x6, _other_tv@TLVPPAGEOFF]
  ret
.globl _weak
.weak_definition _weak
_weak: ret
_celled: ret
.section __TEXT,__const
.p2align 3
_relative: .long _ext@GOT-.
.long _celled@GOT-.
.long _far-_relative
.long _start_-.
.quad _far-_relative-8
.section __TEXT,__cstring,cstring_literals
L_a: .asciz "first"
L_b: .asciz "second"
.section __TEXT,__literal8,8byte_literals
.p2align 3
L_c: .quad 0x3ff8000000000000
.section __DATA,__data
.p2align 4
.long 0
.long 0
.quad 0
.globl _table
_table: .quad _ext, _far, _far+12, _ext+5, _weak
.quad L_a, L_b, L_c, L_local, L_local+4
.quad _far-_table, 0x1234
.long _far-_table, _table-_far-7
.quad _table+0x4500000000000000
L_local: .quad 7
""" + DESCRIPTOR.format("_tv") + ".subsections_via_symbols\n"

X64 = """
.section __TEXT,__text,regular,pure_instructions
.globl _start_
_start_:
  callq _ext
  callq _far
  jmp _far+1
  callq _weak
  leaq _far(%rip), %rax
  movq _table+16(%rip), %rax
  leaq L_a(%rip), %rdi
  leaq L_b(%rip), %rdi
  movsd L_c(%rip), %xmm0
  cmpb $1, _table(%rip)
  cmpw $300, _table(%rip)
  cmpl $300000, _table(%rip)
  cmpb $1, _table-1(%rip)
  cmpw $300, _table+2(%rip)
  cmpl $300000, _table+4(%rip)
  cmpb $1, L_local(%rip)
  cmpw $300, L_local+2(%rip)
  cmpl $300000, L_local+4(%rip)
  movq _ext@GOTPCREL(%rip), %rax
  movq _table@GOTPCREL(%rip), %rax
  movq _table@GOTPCREL(%rip), %r11
  movq _weak@GOTPCREL(%rip), %rax
  leaq _celled@GOTPCREL(%rip), %rax
  movq _celled@GOTPCREL(%rip), %rax
  cmpq $1, _celled@GOTPCREL(%rip)
  pushq _celled@GOTPCREL(%rip)
  movq _tv@TLVP(%rip), %rdi
  movq _other_tv@TLVP(%rip), %rdi
  ret
.globl _weak
.weak_definition _weak
_weak: ret
_celled: ret
.section __TEXT,__const
.p2align 3
_relative: .long _ext@GOTPCREL+4
.long _celled@GOTPCREL+4
.long _start_-_relative
.long _start_-.
.quad _start_-_relative-8
.section __TEXT,__cstring,cstring_literals
L_a: .asciz "first"
L_b: .asciz "second"
.section __TEXT,__literal8,8byte_literals
.p2align 3
L_c: .quad 0x3ff8000000000000
.section __DATA,__data
.p2align 4
.long 0
.long 0
.quad 0
.globl _table
_table: .quad _ext, _far, _far+12, _ext+5, _weak
.quad L_a, L_b, L_c, L_local, L_local+4
.quad _start_-_table, 0x1234
.long _start_-_table, _table-_start_-7
.quad L_local-_table
L_local: .quad 7
""" + DESCRIPTOR.format("_tv") + ".subsections_via_symbols\n"

# Another object, so that some names are undefined where they are used.
OTHER = """
.section __TEXT,__text,regular,pure_instructions
.p2align 2
_filler: ret
.globl _far
.p2align 2
_far: {nop}
{nop}
ret
.section __DATA,__data
.globl _filled
_filled: .quad _filler
""" + DESCRIPTOR.format("_other_tv") + ".subsections_via_symbols\n"

# lld relaxes the load of an absolute symbol and has dyld move pointers to
# one, so only Bald links this.
ABSOLUTE = {
    "arm64": "adrp x4, _fixed@GOTPAGE\nldr x4, [x4, _fixed@GOTPAGEOFF]\nret\n",
    "x64": "movq _fixed@GOTPCREL(%rip), %rax\nret\n",
}
ABSOLUTE_DATA = ".data\n.p2align 3\n_d: .quad _fixed, _fixed+1, _less\n"

# An assembler that only knows arm64 cannot write the last relocation type.
SIGNED = """
.section __TEXT,__text,regular,pure_instructions
.p2align 2
.globl _f
_f: nop
ret
.section __DATA,__const
.p2align 3
.quad 0
.globl _c
_c: .quad 5
.section __DATA,__data
.p2align 3
_d: .quad _c, _f+4, _ext, _f
.subsections_via_symbols
"""

# The escape has no compact form, so linkers must keep the DWARF frame.
FRAMES = """
.section __TEXT,__text,regular,pure_instructions
.p2align 2
.globl _framed
_framed:
.cfi_startproc
.cfi_personality 155, _personality
.cfi_lsda 16, {0}lsda
.cfi_escape 0x16, 0x07, 0x02, 0x70, 0x00
nop
nop
ret
.cfi_endproc
.section __TEXT,__gcc_except_tab
.p2align 2
.long 5
{0}lsda: .long 6
.subsections_via_symbols
"""

# Without subsections every section moves as one piece.
WHOLE = {
    "arm64": ".text\n.p2align 2\n.globl _w\n_w: bl _v\nadrp x0, _d@PAGE\nldr x0, [x0, _d@PAGEOFF]\nret\n_v: ret\n"
             ".data\n.p2align 3\n_d: .quad _v, _d+8\n.long _v-_d\n.long 0\n",
    "x64": ".text\n.globl _w\n_w: callq _v\nmovq _d(%rip), %rax\nmovl $1, L_d(%rip)\nret\n_v: ret\n"
           ".data\n.p2align 3\n_d: .quad _v, _d+8\nL_d: .long _v-_d\n.long 0\n",
}

# The compilers' own choice of relocations. No header is needed.
C = r"""
extern int ext(const char *, ...); extern int ext_data; extern __thread int ext_tv;
static int counter = 3; int exported[40]; __thread int tv = 9; static __thread long hidden_tv;
struct S { const char *s; int (*f)(int); struct S *next; double d; };
static int twice(int x) { return 2 * x + counter++; }
static struct S list[] = {{"one", twice, &list[1], 1.5}, {"two", 0, &list[0], 2.5}};
struct S *head = &list[1]; int *middle = &exported[17]; int (*fp)(const char *, ...) = ext;
__attribute__((weak)) int weak_function(int x) { return x ^ 5; }
int run(int n, double d) {
  static const char *const names[] = {"zero", "un", "deux", "trois"};
  tv += n; hidden_tv++;
  switch (n) {
    case 0: return ext("a%d", ext_data); case 1: return twice(n); case 2: return weak_function(n);
    case 3: return exported[n] + tv; case 4: return (int)(d * 3.25 + list[0].d); case 5: return ext(names[n & 3]);
    case 6: return ext_tv; case 7: exported[3] = 1; return 0; default: return (int)hidden_tv; }
}
float wide(int i) { static float t[4] = {1, 2, 3, 4}; t[i & 3] += 1; return t[0] + t[3]; }
"""
CXX = r"""
struct Base { virtual ~Base(); virtual int f() { return 1; } int b = 0; };
struct Derived : Base { int f() override; static int made; Derived() { made++; } };
int Derived::made; int Derived::f() { return 2; }
template <class T> struct Holder { static T value; T get() { return value; } };
template <class T> T Holder<T>::value = 7;
inline int shared() { static int n = 4; return ++n; }
extern "C" void use(Base *);
int go(int n) {
  try { Derived d; use(&d); if (n) throw n; } catch (int i) { return i + shared(); }
  return Holder<int>().get() + Derived::made;
}
Base::~Base() {}
"""


def set_record(path, output, section, index, data=None, **fields):
    """Copy an object with one relocation record changed."""
    obj = Image(path)
    s = next(s for s in obj.sections if s["name"] == section)
    raw = bytearray(obj.data)
    p = s["tableat"] + 8 * (index % (len(s["table"]) // 8))
    offset, info = struct.unpack_from("<II", raw, p)
    now = dict(offset=offset, number=info & 0xffffff, pcrel=info >> 24 & 1, length=info >> 25 & 3,
               external=info >> 27 & 1, code=info >> 28)
    now |= fields
    info = now["number"] | now["pcrel"] << 24 | now["length"] << 25 | now["external"] << 27 | now["code"] << 28
    struct.pack_into("<II", raw, p, now["offset"], info)
    if data is not None:
        at, body = data
        raw[s["offset"] + at:s["offset"] + at + len(body)] = body
    output.write_bytes(raw)
    return output


def verdict(path, arch, work):
    """What the rules say about an object laid out as it is, with a cell and
    a stub for each symbol of another image."""
    obj, base = Image(path), 0x100000000
    lines = [f"arch {arch}"]
    for i, (_, type_, section, desc, value) in enumerate(obj.symbols):
        tv = int(type_ & 0xe == 0xe and obj.sections[section - 1]["kind"] == THREAD_VARIABLES)
        cell = str(base - 0x1000 + 8 * i) if type_ & 0xe == 0 else "-"
        home = {0: "outside", 2: "constant"}.get(type_ & 0xe, "image")
        lines.append(f"symbol {i} {home} {base * (home == 'image') + value} 0 {tv} {cell} {cell} {cell}")
    for i, s in enumerate(obj.sections):
        lines += [f"start {i} {s['address']}",
                  f"piece {i} {s['address']} {s['address'] + s['size']} {base + s['address']}"]
    for i, s in enumerate(obj.sections):
        if s["kind"] not in ZEROFILL:
            lines.append(f"section {i} 0 0x{s['table'].hex()} 0x{obj.data[s['offset']:s['offset'] + s['size']].hex()}")
    return [l for l in replay(lines, work / f"{path.name}.job") if l.startswith("refused")]


TEXT = ".section __TEXT,__text,regular,pure_instructions\n.p2align 2\n.globl _f\n_f: "
CALLEE = "\nret\n.p2align 2\n.globl _g\n_g: nop\nnop\nret\n"
DATA = "\n.section __DATA,__data\n.p2align 3\n.globl _d\n_d: .quad 0, 0\n"
FAR = "\n.globl _z\n.zerofill __DATA,__bss,_z,{},4\n"

# Lean refuses all of these. The columns are a name, the architecture, the
# source, a change to one record, and the linkers that link it anyway.
# lld checks few of these and mostly writes a wrong image.
REFUSED = [
    # lld checks two bits too many of an ADRP distance. Bald puts the small
    # variable first, where both instructions reach it.
    ("reach", "arm64", TEXT + "adrp x0, _z@PAGE\nret" + FAR.replace("_z", "_y").format(0x120000000) + FAR.format(8), None, {"lld", "bald"}),
    ("reach-x64", "x64", TEXT + "leaq _z(%rip), %rax" + FAR.replace("_z", "_y").format(0x90000000) + FAR.format(8), None, {"bald"}),
    ("branch-odd", "arm64", TEXT + "b _g+4" + CALLEE, ("__text", 0, dict(number=2)), {"lld"}),
    ("load-odd", "arm64", TEXT + "ldr x0, [x0, _d@PAGEOFF+4]" + DATA, None, ()),
    ("type", "arm64", TEXT + "bl _g" + CALLEE, ("__text", 0, dict(code=14)), ()),
    ("type-x64", "x64", TEXT + "callq _g" + CALLEE, ("__text", 0, dict(code=12)), ()),
    ("pcrel", "arm64", TEXT + "bl _g" + CALLEE, ("__text", 0, dict(pcrel=0)), ()),
    ("pcrel-x64", "x64", TEXT + "callq _g" + CALLEE, ("__text", 0, dict(pcrel=0)), ()),
    ("width", "arm64", TEXT + "bl _g" + CALLEE, ("__text", 0, dict(length=3)), ()),
    ("width-x64", "x64", TEXT + "callq _g" + CALLEE, ("__text", 0, dict(length=3)), ()),
    ("narrow", "arm64", TEXT + "ret\n.data\n_d: .quad _f", ("__data", 0, dict(length=1)), ()),
    ("local-branch", "arm64", TEXT + "bl _g" + CALLEE, ("__text", 0, dict(external=0, number=1)), ()),
    ("local-got", "x64", TEXT + "movq _g@GOTPCREL(%rip), %rax" + CALLEE, ("__text", 0, dict(external=0, number=1)), ()),
    ("addend-alone", "arm64", TEXT + "b _g+4" + CALLEE, ("__text", 0, dict(offset=4)), {"lld"}),
    ("minus-alone", "arm64", TEXT + "ret\n.data\n_d: .quad _f-_d", ("__data", 1, dict(code=1)), {"lld"}),
    ("minus-alone-x64", "x64", TEXT + "ret\n.data\n_d: .quad _f-_d", ("__data", 1, dict(code=5)), {"lld"}),
    ("minus-width", "x64", TEXT + "ret\n.data\n_d: .quad _f-_d", ("__data", 0, dict(length=2)), {"lld"}),
    ("outside-field", "x64", TEXT + "callq _g" + CALLEE, ("__text", 0, dict(offset=0x1000)), {"lld"}),
    ("short-pointer", "x64", TEXT + "ret\n.data\n_d: .long _f", None, {"lld"}),
    ("short-import", "x64", TEXT + "ret\n.data\n_d: .long _ext", None, {"lld"}),
    ("lea-of-cell", "x64", TEXT + "leaq _g@GOTPCREL(%rip), %rax" + CALLEE, ("__text", 0, dict(code=3)), ()),
    ("not-a-load", "arm64", TEXT + "ldr x0, [x0, _d@GOTPAGEOFF]" + DATA, ("__text", 0, dict(), (0, bytes.fromhex("00000091"))), ()),
    ("thread-of-data", "arm64", TEXT + "adrp x0, _d@TLVPPAGE\nldr x0, [x0, _d@TLVPPAGEOFF]" + DATA, None, ()),
    ("data-of-thread", "x64", TEXT + "leaq _tv(%rip), %rax" + DESCRIPTOR.format("_tv"), None, ()),
    ("direct-import", "arm64", TEXT + "adrp x0, _ext@PAGE\nadd x0, x0, _ext@PAGEOFF", None, {"lld"}),
    ("direct-import-x64", "x64", TEXT + "leaq _ext(%rip), %rax", None, {"lld"}),
    ("into-a-stub", "x64", TEXT + "callq _ext+4", None, {"lld"}),
    ("into-a-stub-arm64", "arm64", TEXT + "bl _ext+4", None, {"lld"}),
    ("difference-reach", "x64", TEXT + "ret" + DATA + ".long _d-_f+0x7ffffffc\n", None, ()),
    # Both make this the address plus eight. The cell had something else there.
    ("load-with-addend", "x64", TEXT + "movq _d@GOTPCREL+8(%rip), %rax" + DATA, None, {"lld", "bald"}),
    # Neither looks at the instruction.
    ("branch-on-data", "arm64", TEXT + "bl _g" + CALLEE, ("__text", 0, dict(), (0, bytes(4))), {"lld", "bald"}),
    ("page-on-adr", "arm64", TEXT + "adrp x0, _g@PAGE" + CALLEE, ("__text", 0, dict(), (0, bytes.fromhex("00000010"))), {"lld", "bald"}),
]


def main():
    problems, codes = [], set()
    with tempfile.TemporaryDirectory() as directory, ThreadPoolExecutor(os.cpu_count()) as pool:
        work = Path(directory)
        jobs = []

        def check(arch, tag, objects, linker, flags=("-dylib",), slides=True):
            output = work / f"{tag}-{arch}.{linker}"
            done = link(LINKERS[linker], arch, output, objects, flags)
            if done.returncode:
                return tag, linker, arch, [f"does not link: {done.stdout}"], 0, set()
            return tag, linker, arch, *compare(work, arch, output.name, objects, Image(output), slides)

        def refuse(name, arch, source, change, accepts):
            path = assemble(work, arch, name, source + "\n.subsections_via_symbols\n")
            if change:
                section, index, fields, *data = change
                path = set_record(path, path.with_suffix(".bad.o"), section, index, *data, **fields)
            found = []
            if not (said := verdict(path, arch, work)):
                found.append("Lean accepts it")
            for linker, command in LINKERS.items():
                done = link(command, arch, work / f"{name}.{linker}", [path])
                if (done.returncode == 0) != (linker in accepts):
                    found.append(f"{linker} {'refuses' if done.returncode else 'accepts'} it: {said} {done.stdout}")
            return name, "all", arch, found, 1, set()

        for arch, source, nop in (("arm64", ARM64, "nop"), ("x64", X64, "nop")):
            sets = {
                "types": [assemble(work, arch, f"types-{arch}", source),
                          assemble(work, arch, f"other-{arch}", OTHER.replace("{nop}", nop))],
                "frames": [assemble(work, arch, f"frames-{arch}", FRAMES.format("_"))],
                "whole": [assemble(work, arch, f"whole-{arch}", WHOLE[arch]),
                          assemble(work, arch, f"whole2-{arch}", WHOLE[arch].replace("_w", "_w2").replace("_v", "_v2").replace("_d", "_d2"))],
            }
            # Optimization hints rewrite finished instructions, which is a separate step.
            hints = ("-mllvm", "-aarch64-enable-collect-loh=0") if arch == "arm64" else ()
            for level in ("-O0", "-O2"):
                sets[f"c{level}"] = [assemble(work, arch, f"c{level}-{arch}.c", C, (level, *hints))]
                sets[f"cxx{level}"] = [assemble(work, arch, f"cxx{level}-{arch}.cc", CXX, (level, *hints))]
            # The compilers ask for a thread-local variable of a library.
            provider = assemble(work, arch, f"provider-{arch}", DESCRIPTOR.format("_ext_tv"))
            library = work / f"libprovider-{arch}.dylib"
            done = link(LINKERS["lld"], arch, library, [provider], ("-dylib", "-install_name", "/libprovider.dylib"))
            assert done.returncode == 0, done.stdout
            absolute = [assemble(work, arch, f"absolute-{arch}", TEXT + ABSOLUTE[arch] + ABSOLUTE_DATA),
                        assemble(work, arch, f"numbers-{arch}", ".globl _fixed, _less\n_fixed = 0x321\n_less = -5\n")]
            jobs.append(pool.submit(check, arch, "absolute", absolute, "bald"))
            # lld takes the table's nearest symbol for the function's own table.
            inside = [assemble(work, arch, f"frames-inside-{arch}", FRAMES.format("L_"))]
            jobs.append(pool.submit(check, arch, "frames-inside", inside, "bald"))
            # Without dyld, pointers are plain numbers. lld has no such images.
            jobs.append(pool.submit(check, arch, "fixed", sets["whole"], "bald", ("-static", "-e", "_w"), False))
            for tag, objects in sets.items():
                for linker in LINKERS:
                    jobs.append(pool.submit(check, arch, tag, objects, linker, ("-dylib", library)))
        # LLVM 18 writes a negative ADDEND over the other parts of its record.
        path = assemble(work, "arm64", "negative", TEXT + "adrp x0, _d@PAGE+4096\nldr w0, [x0, _d@PAGEOFF+4]\nret" + DATA)
        for index, number in ((0, 0xfffffc), (2, 0xfff000)):
            path = set_record(path, path.with_suffix(f".{index}.o"), "__text", index, number=number)
        jobs += [pool.submit(check, "arm64", "negative", [path], linker) for linker in LINKERS]

        path = assemble(work, "arm64e", "signed", SIGNED)
        obj = Image(path)
        target = next(i for i, s in enumerate(obj.sections) if s["name"] == "__const")
        start = obj.sections[target]["address"]
        # The records are in reverse order. The last field stays an ordinary pointer.
        for index, at, scheme, fields in (
                (3, 0, 0x8003000000000000 | 0x1234 << 32 | start + 8, dict(external=0, number=target + 1)),
                (2, 8, 0x8000000000000004 | 0xbeef << 32, {}), (1, 16, 0x8004000000000000, {})):
            path = set_record(path, path.with_suffix(f".{index}.o"), "__data", index, (at, struct.pack("<Q", scheme)),
                              code=11, **fields)
        jobs.append(pool.submit(check, "arm64e", "signed", [path], "bald"))

        for row in REFUSED:
            jobs.append(pool.submit(refuse, *row))
        for job in jobs:
            if job.exception():
                problems.append(f"{type(job.exception()).__name__}: {job.exception()}")
                continue
            tag, linker, arch, found, seen, kinds = job.result()
            assert seen or found, f"{tag}: nothing was compared"
            print(f"{tag} {arch} {linker}: {'FAILED' if found else 'ok'} ({seen})")
            problems += [f"{tag} {arch} {linker}: {p}" for p in found]
            codes |= kinds
    expected = {("arm64e", 11)} | {("arm64", c) for c in range(11)} | {("x64", c) for c in range(10)}
    if missing := expected - codes:
        problems.append(f"no fixture has relocation types {sorted(missing)}")
    if problems:
        sys.exit("\n".join(problems))


if __name__ == "__main__":
    main()
