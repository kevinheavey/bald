"""Compare static programs of GNU ld, LLD and Bald with the plan of the Lean linker.

Nothing in these files says where the startup code finds its tables, so the
comparison follows the names that linkers define. The damaged files include
those of the Rust validator's tests for musl, glibc, C++, exceptions and scripts.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import struct
import subprocess
import tempfile

from link_reference_tools import require, run, verdicts
from system_link import Bench, CXX, SORT, START, WORK, compile_all, programs
from system_link_scripts import ASSIGN, KINDS, SEGMENTS, SPAN, VALUES, default, like_gnu


class Image:
    """A linked file with its sections and symbols."""

    def __init__(self, path):
        self.data = data = path.read_bytes()
        table, = struct.unpack_from("<Q", data, 40)
        count, names = struct.unpack_from("<HH", data, 60)
        rows = [struct.unpack_from("<IIQQQQIIQQ", data, table+64*i) for i in range(count)]
        text = lambda at: data[at:data.index(0, at)].decode()
        self.sections = {text(rows[names][4]+r[0]): (r[3], r[4], r[5]) for r in rows if r[2] & 2}
        self.kinds = {text(rows[names][4]+r[0]): r[1] for r in rows if r[2] & 2}
        self.symbols = {}
        for r in rows:
            if r[1] == 2:
                for p in range(r[4], r[4]+r[5], 24):
                    name, info, _, section, value, size = struct.unpack_from("<IBBHQQ", data, p)
                    if section:
                        self.symbols.setdefault(text(rows[r[6]][4]+name), (value, size, info & 15))
        start, = struct.unpack_from("<Q", data, 32)
        self.headers = [start+56*i for i in range(struct.unpack_from("<H", data, 56)[0])]

    def header(self, kind):
        [at] = [p for p in self.headers if self.word(p, 4) == kind]
        return at

    def at(self, address):
        """The file position of an address."""
        for p in self.headers:
            kind, _, off, low, _, size = struct.unpack_from("<II4Q", self.data, p)
            if kind == 1 and low <= address < low+size:
                return off+address-low
        raise AssertionError(hex(address))

    def value(self, name):
        return self.symbols[name][0]

    def word(self, pos, size=8):
        return int.from_bytes(self.data[pos:pos+size], "little")

    def signed(self, pos):
        return struct.unpack_from("<i", self.data, pos)[0]

    def code(self, name):
        value, size, _ = self.symbols[name]
        return range(self.at(value), self.at(value)+size)

    def uses(self, target, within=None):
        """Fields of the code that hold an address or lead to it."""
        low, off, size = self.sections[".text"]
        for p in within or range(off, off+size-4):
            here = low+p-off
            if self.data[p-1] & 0xc7 == 5 and here+4+self.signed(p) == target:
                yield p
            # A move or comparison with the address as its operand.
            elif target < 2**31 and self.word(p, 4) == target and (0xb8 <= self.data[p-1] < 0xc0 or self.data[p-2] in (0xc7, 0x81)):
                yield p

    def frames(self):
        """The position of the record for each function that has one."""
        low, off, size = self.sections[".eh_frame"]
        found, p = {}, off
        while p < off+size and self.word(p, 4):
            if self.word(p+4, 4):
                found[low+p-off+8+self.signed(p+8)] = p
            p += 4+self.word(p, 4)
        return found, p

    def exceptions(self, name):
        """The field of a frame record with the exception table, and the table's address."""
        at = self.frames()[0][self.value(name)]
        header = at+4-self.word(at+4, 4)
        require(self.data[header+9:header+14] == b"zPLR\0", name)
        low, off, _ = self.sections[".eh_frame"]
        base = low+at+17-off if self.data[header+23] & 0x70 == 0x10 else 0
        return at+17, base+self.signed(at+17)


class Damage:
    """One good file, and changed copies that the comparison must reject."""

    pool = ThreadPoolExecutor(4)
    results = []
    made = []
    tool = None

    def __init__(self, check, path, args, who):
        self.image, self.check, self.args, self.who, self.path = Image(path), check, args, who, path
        check(path, args)
        self.waiting = []
        self.made.append(self)

    def reject(self, what, changes, reason="link-reference: "):
        data = bytearray(self.image.data)
        for at, new in changes:
            data[at:at+len(new)] = new
        require(data != self.image.data, (self.who, what, "no damage"))
        self.waiting.append((what, data, reason))
        if len(self.waiting) == 16:
            self.submit()

    def submit(self):
        """Compare the copies so far with one plan."""
        if self.waiting:
            self.results.append(self.pool.submit(self.rejected, self.waiting))
            self.waiting = []

    def rejected(self, copies):
        found = verdicts(self.tool, self.path, self.image.data, [data for _, data, _ in copies], self.check(None, self.args, command=True))
        for (what, _, reason), text in zip(copies, found, strict=True):
            require(text is not None and reason in text and "unsupported" not in text, (str(self.path), what, reason, text))
        return len(copies)

    def flip(self, what, at, reason="link-reference: "):
        self.reject(what, [(at, bytes([self.image.data[at] ^ 1]))], reason)

    def shift(self, what, at, delta, reason="link-reference: "):
        self.reject(what, [(at, struct.pack("<i", self.image.signed(at)+delta))], reason)

    def words(self, name, but=()):
        """Flip a bit in each word of a section, but not at the addresses `but`."""
        low, off, size = self.image.sections[name]
        for p in range(0, size, 8):
            if low+p not in but:
                self.flip(f"word {p//8} of {name}", off+p)

    def calls(self, name, callee):
        """The call in one function to another."""
        i = self.image
        code = i.code(name)
        start = i.value(name)
        [at, *_] = [p+1 for p in code if i.data[p] == 0xe8 and start+p-code[0]+5+i.signed(p+1) == i.value(callee)]
        return at


HEAP = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern void missing(void) __attribute__((weak));
_Thread_local volatile int count = 7;
_Thread_local volatile long later[3];
int (*volatile order)(const char *, const char *) = strcmp;
__attribute__((constructor)) static void up(void) { puts("up"); }
__attribute__((destructor)) static void down(void) { puts("down"); }
int main(int argc, char **argv) {
    char *volatile p = malloc(16);
    if (!p || missing) return 1;
    strcpy(p, argv[argc-1]);
    count++;
    later[1] = strlen(p);
    int result = count;
    free(p);
    return result != 8 || later[1] == 0 || order("a", "a");
}
"""
# Names that startup code depends on, with what the change would do.
NAMES = ["__init_array_start", "__init_array_end", "__fini_array_start", "__fini_array_end", "__preinit_array_start",
         "__rela_iplt_start", "__rela_iplt_end", "__ehdr_start", "_end", "_dl_relocate_static_pie",
         "__start___libc_IO_vtables", "__stop___libc_IO_vtables", "__start___libc_atexit", "__stop___libc_atexit"]


def glibc(who, bench, check, where):
    [obj] = compile_all("gcc", [HEAP], ["-O1", "-fno-pie", "-fno-builtin"], where)
    args = link(bench, who, where/who, "gcc", "-static", obj)
    d = Damage(check, where/who, args, who)
    i = d.image
    template, _, _ = i.sections[".tdata"]
    d.flip("initial value of a thread-local variable", i.at(template+i.value("count")), "changed contents")
    d.flip("first instruction", i.at(i.value("main")), "changed caller instructions")

    # The relocations that the startup code applies.
    low, high = i.at(i.value("__rela_iplt_start")), i.at(i.value("__rela_iplt_end")-1)+1
    rows = [struct.unpack_from("<QIIQ", i.data, p) for p in range(low, high, 24)]
    require(len(rows) > 5 and all(r[1] == 37 for r in rows), rows)
    d.flip("code of a resolver", i.at(rows[0][3]), "changed caller instructions")
    other = next(n for n, r in enumerate(rows) if r[3] != rows[0][3])
    d.reject("two resolvers exchanged", [(low+16, i.data[low+24*other+16:low+24*other+24]),
                                         (low+24*other+16, i.data[low+16:low+24])])
    d.reject("address of another resolver", [(low+16, i.data[low+24*other+16:low+24*other+24]),
                                             (i.at(rows[0][0]), struct.pack("<Q", rows[other][3]))])
    d.reject("another relocation type", [(low+8, b"\x08")])
    d.reject("place of a relocation", [(low, struct.pack("<Q", rows[0][0]+8))])
    d.words(".got", slots := {r[0] for r in rows})
    # Follow a call from main to its PLT entry and slot.
    main = i.code("main")
    entries = []
    for p in main:
        if i.data[p] == 0xe8:
            entry = i.value("main")+p-main[0]+5+i.signed(p+1)
            if not any(low <= entry < low+size for low, _, size in i.sections.values()):
                continue
            q = i.at(entry)
            q += 4*(i.data[q:q+4] == b"\xf3\x0f\x1e\xfa")
            q += i.data[q] == 0xf2
            if i.data[q:q+2] == b"\xff\x25" and entry+q-i.at(entry)+6+i.signed(q+2) in slots:
                entries.append((p+1, entry, q))
    require(len({e for _, e, _ in entries}) == 2, (who, "expected calls to two PLT entries", entries))
    first, second = entries[0], next(e for e in entries if e[1] != entries[0][1])
    for what, at in (("start", i.at(first[1])), ("opcode", first[2]), ("slot", first[2]+2)):
        d.flip(f"PLT entry: {what}", at)
    d.shift("call to another PLT entry", first[0], second[1]-first[1])

    # Everyone has to see the same address for a function that is chosen at run time.
    cell = i.value("order")
    if cell not in slots:
        d.reject("pointer to another PLT entry", [(i.at(cell), struct.pack("<Q", i.word(i.at(cell))+16))])

    frames, end = i.frames()
    d.flip("size in a frame record", frames[i.value("main")]+12, "different frame record")
    d.flip("frame instruction", frames[i.value("main")]+17, "different frame record")
    d.reject("end of the frame records", [(end, b"\x01")])
    found = 0
    for name in NAMES:
        if name not in i.symbols:
            continue
        for at in list(i.uses(i.value(name)))[:2]:
            d.shift(f"use of {name}", at, 8)
            found += 1
    require(found >= 10, (who, found, "uses of boundary names"))
    # crtbeginT.o passes on the address of the frame records.
    [begin, *_] = i.uses(i.value("__EH_FRAME_BEGIN__"), i.code("frame_dummy"))
    d.shift("registered frame records", begin, 4)
    # A missing weak function is a null pointer.
    [test, *_] = [p for p in main if i.data[p-3:p-1] in (b"\x48\xc7", b"\x48\x81", b"\x49\xc7") and not i.word(p, 4)] or [None]
    if test:
        d.flip("null pointer", test, "`missing' differs")

    relro, stack, tls = i.header(0x6474e552), i.header(0x6474e551), i.header(7)
    d.reject("RELRO over other data", [(relro+40, struct.pack("<Q", i.word(relro+40)+0x2000))])
    d.reject("RELRO outside the file", [(relro+16, struct.pack("<Q", 0x1000))], "program headers")
    d.reject("executable stack", [(stack+4, b"\x07")], "program headers")
    d.reject("size of thread-local storage", [(tls+40, struct.pack("<Q", i.word(tls+40)+64))])
    d.reject("entry point", [(24, struct.pack("<Q", i.value("main")))])
    code = next(p for p in i.headers if struct.unpack_from("<II", i.data, p) == (1, 5))
    data = next(p for p in i.headers if struct.unpack_from("<II", i.data, p) == (1, 6))
    d.reject("executable data", [(data+4, b"\x07")], "a segment is writable and executable")
    meta = next(p for p in i.headers if struct.unpack_from("<II", i.data, p) == (1, 4))
    d.reject("unreadable segment", [(meta+4, b"\x01")])
    d.reject("writable code", [(code+4, b"\x07")], "unmapped or writable code")

    # The whole of puts and stdio after the collection of unused sections.
    (where/"gc").mkdir()
    [obj] = compile_all("gcc", ['#include <stdio.h>\nint main(void) { puts("Hello"); }'], ["-O1"], where/"gc")
    args = link(bench, who, where/"gc"/who, "gcc", "-static", "-Wl,--gc-sections", obj)
    d = Damage(check, where/"gc"/who, args, who)
    d.flip("library function", d.image.at(d.image.value("puts")), "changed caller instructions")


PRINT = r"""
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) { printf("number %d %s %.2f\n", argc, "from musl", 1.25); return atoi("0"); }
"""


def musl(who, bench, check, where):
    [obj] = compile_all("musl-gcc", [PRINT], ["-O0"], where)
    # musl-gcc always names its loader, which LLD then puts into static programs too.
    plain = ["-Wl,--no-dynamic-linker"] if who == "lld" else []
    for flags in ([], ["-Wl,--gc-sections", "-Wl,--eh-frame-hdr"]):
        args = link(bench, who, where/who, "musl-gcc", "-static", obj, *plain, *flags)
        require(run(where/who) == "number 1 from musl 1.25\n", who)
        d = Damage(check, where/who, args, who)
    i = d.image
    low, off, size = i.sections[".rodata"]
    text = i.data.index(b"number %d %s %.2f\n\0")
    number = i.data.index(struct.pack("<d", 1.25), off, off+size)
    for what, at in (("constant", number), ("string", text), ("callee", i.at(i.value("printf"))),
                     ("entry", i.at(i.word(24)))):
        d.flip(what, at)
    entry = i.word(24)
    d.shift("call to a valid function", d.calls("main", "printf"), entry-i.value("printf"))
    d.words(".got")
    starter = next(n for n in ("libc_start_init", "__libc_start_init") if n in i.symbols)
    d.shift("end of the constructors", next(i.uses(i.value("__init_array_end"), i.code(starter))), 8)
    if who == "lld":
        args = link(bench, who, where/"loader", "musl-gcc", "-static", obj)
        check(where/"loader", args, failure="different interpreter")


SHARED = """
template<typename T> __attribute__((noinline)) T bump(T n) { return n+1; }
extern int count;
int call(int n);
int run(int n);
"""
UNITS = [SHARED+text for text in ("""
int count;
struct Boot { Boot() { count = bump(4); } };
Boot boot;
int main() {
    int a = run(0);
    int b = run(11);
    int c = run(-1);
    return count != 8 || a != 1 || b != 12 || c != 23;
}
""", """
struct Guard { ~Guard(){ count = bump(count); } };
int call(int n) {
    Guard guard;
    if (n > 0) throw n;
    if (n < 0) throw 'x';
    return bump(n);
}
""", """
int run(int n) {
    try { return call(n); }
    catch (int caught) { return bump(caught); }
    catch (...) { return 23; }
}
""")]


def cxx(who, bench, check, where):
    """Constructors, cleanups and handlers, in static and dynamic programs."""
    for mode, pic in (("-static", "-fPIE"), ("-pie", "-fPIC"), ("-pie", "-fPIE")):
        here = where/(mode+pic)
        here.mkdir()
        objects = compile_all("g++", UNITS, ["-O0", pic], here)
        args = link(bench, who, here/who, "g++", mode, *objects)
        run(here/who)
        d = Damage(check, here/who, args, who)
        i = d.image
        d.flip("template", i.at(i.value("_Z4bumpIiET_S0_")), "changed caller instructions")
        table = {}
        if mode == "-pie":
            low, off, size = i.sections[".rela.dyn"]
            table = {i.word(p): p for p in range(off, off+size, 24)}
        # A pointer is in the file, in its relocation or in both.
        boot = next(v for n, (v, _, _) in i.symbols.items() if n.startswith("_GLOBAL__sub_I_"))
        low, off, size = i.sections[".init_array"]
        cells = [low+p for p in range(0, size, 8) if boot in (i.word(off+p), low+p in table and i.word(table[low+p]+16))]
        for cell in [*cells, i.value("DW.ref.__gxx_personality_v0"), i.value("DW.ref._ZTIi")]:
            d.flip(f"pointer at {cell:#x}", table[cell]+16 if cell in table else i.at(cell))
        if pic == "-fPIC":
            info, person = table[i.value("DW.ref._ZTIi")], table[i.value("DW.ref.__gxx_personality_v0")]
            if i.word(info+8, 4) == i.word(person+8, 4) == 1:
                d.reject("place of an imported pointer", [(person, i.data[info:info+8])])
                jump = i.sections[".rela.plt"][1]
                d.reject("loader's write to another pointer", [(jump, i.data[person:person+8])])
                d.reject("name of an imported pointer", [(person+12, i.data[info+12:info+16])])
                d.flip("version of a name", i.sections[".gnu.version"][1]+2*i.word(info+12, 4))
        elif mode == "-pie":
            copies = [p for p in table.values() if i.word(p+8, 4) == 5]
            require(len(copies) == 2, (who, "expected two copies"))
            for copy in copies:
                symbol = i.sections[".dynsym"][1]+24*i.word(copy+12, 4)
                d.flip("size of a copied symbol", symbol+16)
                d.flip("version of a copy", i.sections[".gnu.version"][1]+2*i.word(copy+12, 4))
                d.reject("missing copy", [(copy+8, bytes(8))])
            first, second = copies
            d.reject("symbols of two copies", [(first+12, i.data[second+12:second+16]), (second+12, i.data[first+12:first+16])])
            # The typeinfo of char instead of int.
            cell = i.value("DW.ref._ZTIi")
            char = next(v for n, (v, _, _) in i.symbols.items() if n.startswith("_ZTIc"))
            if char and cell in table and i.word(table[cell]+8, 4) == 8:
                d.reject("another typeinfo", [(table[cell]+16, struct.pack("<Q", char)), (i.at(cell), struct.pack("<Q", char))])
        handlers(d, "_Z3runi", "_Z4calli")


def handlers(d, typed, cleanup):
    """Exchange the exception tables of two functions, and change one."""
    i = d.image
    (at, first), (_, second) = i.exceptions(typed), i.exceptions(cleanup)
    require(first != second, "expected two exception tables")
    d.flip("exception table", i.at(first))
    d.shift("handlers of another function", at, second-first)


HANDLER = """
extern void may_throw(int);
extern "C" int run(int input) {
    try { may_throw(input); return 47; }
    catch (int x) { return x; }
    catch (...) { return 73; }
}
"""
UNUSED = """
extern "C" int unused(int x) {
    try { may_throw(x); return 6; }
    catch (...) { return 7; }
}
"""
STUB = """
extern "C" int run(int);
void may_throw(int) {}
extern "C" { int _ZTIi = 1; }
extern "C" int __gxx_personality_v0(...) { return 0; }
extern "C" void* __cxa_begin_catch(void *arg) { return arg; }
extern "C" void __cxa_end_catch() {}
extern "C" void _start() {
    __asm__ volatile ("syscall" : : "a"(60), "D"(run(1)) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
"""
SPECIFIED = """
extern void may_throw(int);
struct Guard { ~Guard(); };
extern "C" __attribute__((noinline)) int guarded(int x) throw(int,double) {
    may_throw(x);
    return x;
}
extern "C" int run(int x) {
    try { Guard g; return guarded(x); }
    catch (int) { return 42; }
    catch (...) { return -1; }
}
"""
SPECIFIED_STUB = STUB + """
struct Guard { ~Guard(); };
Guard::~Guard() {}
extern "C" { int _ZTId = 2; }
extern "C" void __cxa_call_unexpected(void*) { __builtin_trap(); }
extern "C" void _Unwind_Resume(void*) { __builtin_trap(); }
"""
CLEANUP = ["""
extern void may_throw(int);
extern void release(int *);
int run(int x) {
    int temp __attribute__((cleanup(release))) = x;
    may_throw(temp);
    return x;
}
""", """
extern int run(int);
void may_throw(int x) {}
void release(int *x) {}
int __gcc_personality_v0(void) { return 0; }
void _Unwind_Resume(void *unused) { __builtin_trap(); }
void _start(void) {
    __asm__ volatile ("syscall" : : "a"(60), "D"(run(19)) : "rcx", "r11", "memory");
    __builtin_unreachable();
}
"""]
BARE = ["-fno-stack-protector", "-fcf-protection=none", "-fno-ident"]


def exceptions(who, bench, check, clang, where):
    """Programs without a C library, whose tables no run reads."""
    split = ["-O2", "-fPIC", "-freorder-blocks-and-partition", *BARE]
    parts = ["-ffunction-sections", "-fdata-sections"]
    options = ["-static", "--gc-sections", "--eh-frame-hdr", "--build-id=none"]

    def linked(name, cc, sources, flags, status):
        here = where/name
        here.mkdir()
        objects = compile_all(cc, sources, flags, here)
        args = [*options, *objects, "-o", str(here/who)]
        run(bench.linkers[who], *args)
        found = subprocess.run([here/who], timeout=60).returncode
        require(found == status, (who, name, found))
        return Damage(check, here/who, args, who)

    for cc in ("g++", clang):
        for mode in ("-fno-pie", "-fpic"):
            d = linked(f"{Path(cc).name}{mode}", cc, [HANDLER+UNUSED, STUB], ["-x", "c++", "-O0", mode, *parts, *BARE], 47)
            i = d.image
            require("unused" not in i.symbols, (who, "unused function"))
            frames, _ = i.frames()
            record = frames[i.value("run")]
            header = record+4-i.word(record+4, 4)
            table = i.at(i.exceptions("run")[1])
            sites = {"personality": header+19, "exception table": record+17, "search table": i.sections[".eh_frame_hdr"][1]+16,
                     "landing pad": table+7, "action": table+8,
                     # Types are at the end, the first one last.
                     "type": table+3+i.data[table+2]-4, "any type": table+3+i.data[table+2]-8}
            if mode == "-fpic":
                sites["pointer to the personality"] = i.at(i.value("DW.ref.__gxx_personality_v0"))
            for what, at in sites.items():
                d.flip(what, at)
    # The unlikely part of a function has a table of its own.
    for name, cc, sources in (("cold", "g++", [HANDLER, STUB]), ("cleanup", "gcc", CLEANUP)):
        d = linked(name, cc, sources, [*split, "-fexceptions", *(["-x", "c++", *parts] if cc == "g++" else [])],
                   47 if cc == "g++" else 19)
        handlers(d, "run.cold", "run")
    # An exception specification lists types by number.
    for order in (1, -1):
        d = linked(f"specified{order}", "g++", [SPECIFIED, SPECIFIED_STUB][::order], ["-x", "c++", "-std=c++14", "-Wno-deprecated", "-O2", "-fno-pie", *parts, *BARE], 1)
        handlers(d, "guarded", "run")
        i = d.image
        table = i.at(i.exceptions("guarded")[1])
        spec = table+3+i.data[table+2]
        require(i.data[spec:spec+3] == b"\1\2\0", (who, i.data[table:spec+8]))
        d.reject("type in a specification", [(spec+1, b"\1")], "changed contents")


RELAXED = """
.globl _start, value, other
_start: mov value@GOTPCREL(%rip), %rcx
add other@GOTPCREL(%rip), %rcx
test value@GOTPCREL(%rip), %rdx
cmp other@GOTPCREL(%rip), %r9
mov $60, %eax
xor %edi, %edi
syscall
.data
value: .quad 1
other: .quad 2
.section .note.GNU-stack, "", @progbits
"""


def relaxed(who, bench, check, where):
    """Linkers replace loads of addresses, but keep the operation and the register."""
    source, obj = where/"s.s", where/"s.o"
    source.write_text(RELAXED)
    run("as", "-o", str(obj), str(source))
    args = ["-static", str(obj), "-o", str(where/who)]
    run(bench.linkers[who], *args)
    run(where/who)
    d = Damage(check, where/who, args, who)
    start = d.image.at(d.image.word(24))
    for p in range(start, start+28, 7):
        for at, bit in ((p, 1), (p, 4), (p+1, 2), (p+2, 1), (p+2, 8), (p+3, 8)):
            d.reject(f"byte {at-start} of the code", [(at, bytes([d.image.data[at] ^ bit]))])


def searches(who, bench, check, where):
    """A new archive beside a script wins over the one that was linked."""
    [start, chain, early, late] = compile_all("gcc", [
        '__asm__(".globl _start\\n_start: call choose\\nret");', '__asm__(".globl choose\\nchoose: call finish\\nret");',
        '__asm__(".globl finish\\nfinish: mov $1,%eax\\nret");', '__asm__(".globl finish\\nfinish: mov $2,%eax\\nret");'], [], where)
    scripts, base = where/"scripts", where/"base"
    scripts.mkdir()
    base.mkdir()
    for archive, member in ((scripts/"chain.a", chain), (base/"tail.a", late), (where/"early.a", early)):
        run("ar", "rcs", str(archive), member)
    (scripts/"libwrap.a").write_text("OUTPUT_FORMAT(elf64-x86-64)\nGROUP(inner.ld chain.a)\n")
    (scripts/"inner.ld").write_text("INPUT(AS_NEEDED(tail.a))\n")
    args = ["-static", "-s", "--build-id=none", start, f"-L{base}", f"-L{scripts}", "-lwrap", str(where/"early.a"),
            "-o", str(where/who)]
    run(bench.linkers[who], *args)
    check(where/who, args)
    shutil.copy(where/"early.a", scripts/"tail.a")
    check(where/who, args, failure="changed caller instructions")
    run(bench.linkers[who], *args)
    check(where/who, args)


def stacks(who, bench, check, where):
    """GNU ld takes the stack from notes in the objects, or leaves out its header."""
    for n, note in enumerate(("", '.section .note.GNU-stack, "", @progbits', '.section .note.GNU-stack, "x", @progbits')):
        if "x" in note and who != "gnu":
            continue  # The others refuse such notes, or ignore them.
        out, obj = where/f"{who}{n}", where/f"{n}.o"
        run("as", "-o", str(obj), "-", source=f".globl _start\n_start: ret\n{note}\n")
        args = ["-static", str(obj), "-o", str(out)]
        run(bench.linkers[who], *args)
        check(out, args)
        i = Image(out)
        if "x" in note:
            Damage(check, out, args, who).flip("no executable stack for an object that asks", i.header(0x6474e551)+4, "program headers")
            # An option wins over the notes.
            run(bench.linkers[who], *args, "-z", "noexecstack")
            check(out, args, failure="program headers")
            check(out, [*args, "-z", "noexecstack"])
        if "x" in note or not any(i.word(p, 4) == 0x6474e551 for p in i.headers):
            continue
        d = Damage(check, out, args, who)
        at = i.header(0x6474e551)
        if note:
            d.flip("executable stack without a note that asks", at+4, "program headers")
            d.reject("no header for the stack", [(at, bytes(4))], "program headers")


def placed(who, bench, check, where):
    """Names of a placement script, which code reads through."""
    [obj] = compile_all("gcc", [VALUES], ["-O1", "-fno-toplevel-reorder", "-fno-pie"], where)
    script = where/"extra.ld"
    script.write_text("fixed = 0x1230 + 4;\n" + ASSIGN.replace("last = ABSOLUTE(.) - 0;", "last = .;")
                      .replace("  forward", "  length = SIZEOF(.extra);\n  forward"))
    args = link(bench, who, where/who, "gcc", "-static", obj, f"-Wl,-T,{script}")
    d = Damage(check, where/who, args, who)
    i = d.image
    for name in ("first", "last", "beyond", "words", "forward", "fixed", "length"):
        at = next(iter(i.uses(i.value(name), i.code("main"))), None)
        require(at or name in ("beyond", "last", "length"), (who, name))
        if at:
            d.shift(f"use of {name}", at, 4)
    d.flip("data statement", i.at(i.value("words")))
    d.flip("contents of a range", i.at(i.value("first"))+4)


def flavor(who):
    # The order of archive members, and so of constructors, is not the same.
    return ["--flavor=ld.lld"] if who in ("lld", "bald") else []


def link(bench, who, out, *driver):
    args = bench.argv(*driver, "-o", str(out))
    run(bench.linkers[who], *args)
    return args


def scripted():
    """The usual script of GNU ld, and one with PHDRS of its own."""
    for kind in ("static", "static-pie"):
        pic, mode = KINDS[kind]
        for name, cc, sources in (("stdio", "gcc", [SORT, WORK]), ("start", "gcc", [START]), ("cxx", "g++", [CXX])):
            yield f"script-{kind}-{name}", cc, sources, ["-O1", "-fcommon", pic], [mode, "-lm", "-pthread"], default(kind)
        text = re.sub(r"  (table|interp) PT.*\n", "", SEGMENTS % ("0" if kind == "static-pie" else "0x400000")).replace(" :interp", "")
        if kind == "static":
            text = re.sub(r"  (dynamic PT_DYNAMIC|frames PT_GNU_EH_FRAME);\n", "", text).replace(" :dynamic", "").replace(" :frames", "")
        yield f"script-{kind}-phdrs", "gcc", [SPAN], ["-O2", pic], [mode], text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference", type=Path)
    parser.add_argument("--bald", type=Path, required=True)
    parser.add_argument("--clang", default=shutil.which("clang-22") or "clang")
    parser.add_argument("--only", default="", help="run the cases with this text in their name")
    options = parser.parse_args()
    bench = Bench(str(options.reference.resolve()), str(options.bald.resolve()))
    tool = Damage.tool = options.reference.resolve().with_name("LinkReferenceCompare")

    def program(where, who, cc, sources, flags, ld, script=None):
        ours = bench
        if script:
            ours = like_gnu(bench, where)
            (where/"script.ld").write_text(script)
            ld = [*ld, f"-Wl,-T,{where/'script.ld'}"]
        args = link(ours, who, where/who, cc, *compile_all(cc, sources, flags, where), *ld)
        text = checker("gnu" if script else who)(where/who, args)
        require("Compared 0 dynamic and" in text and " 0 local" not in text, (who, text))

    def checker(who):
        def check(path, args, failure=None, command=False):
            line = [*args, *flavor(who)]
            return line if command else run(tool, path, *line, failure=failure, timeout=180)
        return check

    cases = [(name, program, case, ()) for name, *case, _ in programs(options.clang) if "static" in name]
    # LLD 18 cannot read the usual script, and leaves the resolvers out of these PHDRS.
    cases += [(name, program, case, ("lld",)) for name, *case in scripted()]
    named = [(f.__name__, f, [bench], ()) for f in (glibc, musl, cxx, exceptions, relaxed, searches, stacks, placed)]
    with tempfile.TemporaryDirectory(prefix="link-static-") as root, ThreadPoolExecutor(4) as pool:
        jobs = []
        for name, f, case, skip in [*named, *cases]:
            for who in bench.linkers:
                if who in skip or options.only not in f"{name}-{who}":
                    continue
                where = Path(root)/f"{name}-{who}"
                where.mkdir()
                if f is program:
                    jobs.append(pool.submit(f, where, who, *case))
                else:
                    extra = [options.clang] if f is exceptions else []
                    jobs.append(pool.submit(f, who, bench, checker(who), *extra, where))
        for job in jobs:
            job.result()
        for damage in Damage.made:
            damage.submit()
        damaged = sum(result.result() for result in Damage.results)
    print(f"compared {len(jobs)} static programs or groups, and rejected {damaged} damaged files")


if __name__ == "__main__":
    main()
