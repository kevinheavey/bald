"""Parts of short_program.py for programs with a loader and shared libraries."""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import ctypes
import os
import random
import re
from pathlib import Path
import shlex
import shutil
import signal
import struct
import subprocess
import sys

from link_reference_tools import driver_arguments
from short_program import access_of, headers, position, ptrace, run, segments_of, symbols, within

# The library has each kind of name that a program can use, and uses some of the program's.
PROVIDER = """
#include <stddef.h>
int copied_first[4] = {1, 2, 3, 4}; extern int copied[4] __attribute__((alias("copied_first"), weak));
extern int copied_weak[4] __attribute__((alias("copied_first"), weak));
extern const int constant[2]; const int constant[2] = {5, 6};
int aligned __attribute__((aligned(64))) = 9; int common_storage[6];
int *inside = &copied_first[2]; int log_[8], logged;
__thread int thread_one = 11; static __thread int thread_own = 12; __thread int thread_zero[3];
int f_old(void) { return 1; } int f_new(void) { return 2; }
__asm__(".symver f_old,f@P1\\n.symver f_new,f@@P2");
int plain(void) { return 3; } int taken(void) { return 4; }
int preempted(void) { return 5; } int ask_preempted(void) { return preempted(); }
__attribute__((visibility("protected"))) int guarded(void) { return 6; }
__attribute__((visibility("hidden"))) int secret(void) { return 7; }
int ask_guarded(void) { return guarded() + secret(); }
int same_taken(int (*p)(void)) { return p == taken; }
int *same_copied(void) { return copied_first; } int *same_inside(void) { return inside; }
int *threads(void) { thread_own++; thread_zero[1] += thread_own; return &thread_one; }
extern int hook(void) __attribute__((weak)); extern int no_hook(void) __attribute__((weak));
int hooks(void) { return (hook ? hook() : 0) + (no_hook ? 100 : 0); }
static int chosen(void) { return 8; } static void *choose(void) { return chosen; }
int resolved(void) __attribute__((ifunc("choose")));
int (*pointers[])(void) = {preempted, guarded, secret, resolved, f_new};
__attribute__((constructor)) static void c1(void) { log_[logged++] = 2; }
__attribute__((constructor(300))) static void c2(void) { log_[logged++] = 1; }
extern void farewell(int) __attribute__((weak));
__attribute__((destructor)) static void d1(void) { if (farewell) farewell(3); }
__attribute__((destructor(300))) static void d2(void) { if (farewell) farewell(4); }
"""
SCRIPT = "P1 { global: f; copied*; constant; aligned; common_storage; log?; logged; thread_*; local: *; };\n" \
    "P2 { global: f; plain; taken; preempted; ask_*; guarded; same_*; threads; hooks; resolved; } P1; /* the rest */\n"
PROGRAM = """
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <link.h>
#include <stdio.h>
#include <string.h>
#include <unistd.h>
extern int copied[4], common_storage[6], aligned, log_[8], logged; extern const int constant[2];
extern __thread int thread_one, thread_zero[3];
int f(void), f1(void), plain(void), taken(void), ask_preempted(void), ask_guarded(void), hooks(void), resolved(void), same_taken(int (*)(void));
#ifdef OLD
__asm__(".symver f1,f@P1");
#endif
int *same_copied(void), *same_inside(void), *threads(void);
int preempted(void) { return 50; } int hook(void) { return 60; }
extern int missing(void) __attribute__((weak));
static int own = 1; int (*volatile pointers[])(void) = {taken, resolved, plain, preempted}; int *data = &own;
int (*volatile compare)(const char *, const char *) = strcmp;
static int chosen(void) { return 9; } static void *choose(void) { return chosen; } int local_choice(void) __attribute__((ifunc("choose")));
__thread int mine = 13;
__attribute__((constructor)) static void c1(void) { log_[logged++] = 4; }
__attribute__((constructor(200))) static void c2(void) { log_[logged++] = 3; }
void farewell(int n) { static int seen; seen = seen * 10 + n; if (seen == 1234) _exit(status() == 0 ? 7 : status()); }
__attribute__((destructor)) static void d1(void) { farewell(1); } __attribute__((destructor(300))) static void d2(void) { farewell(2); }
"""
PROGRAM = PROGRAM.replace("void farewell", "int status(void);\nvoid farewell") + """
int status(void) {
  if (copied[1] != 2 || same_copied() != copied || same_inside() != &copied[2]) return 10;
  if (constant[1] != 6 || aligned != 9 || (long)&aligned % 64 || common_storage[5]) return 11;
  if (f() != 2 || plain() != 3 || taken() != 4 || !same_taken(taken) || !same_taken(pointers[0])) return 12;
  if (ask_preempted() != 50 || ask_guarded() != 13 || hooks() != 60 || (missing && missing())) return 13;
  if (resolved() != 8 || pointers[1]() != 8 || pointers[2]() != 3 || local_choice() != 9) return 14;
  if (threads() != &thread_one || thread_one != 11 || thread_zero[1] < 13 || mine != 13) return 15;
  if (logged != 4 || log_[0] != 1 || log_[1] != 2 || log_[2] != 3 || log_[3] != 4) return 16;
  if (compare("a", "a") || *data != 1 || errno) return 17;
#ifdef OLD
  if (f1() != 1) return 18;
#endif
  return 0;
}
static int show(struct dl_phdr_info *i, size_t n, void *data) {
  char *tp; __asm__("mov %%fs:0, %0" : "=r"(tp));
  dprintf(1, "%s@%lu@%lu@%lu\\n", i->dlpi_name, (long)i->dlpi_addr, (long)i->dlpi_tls_modid, i->dlpi_tls_data ? tp - (char *)i->dlpi_tls_data : 0);
  return 0;
}
__attribute__((noinline)) void stop(void) { __asm__("nop"); }
int main(int argc, char **argv) {
  if (argc > 2 && !dlopen(argv[2], RTLD_NOW)) return 20;
  if (argc > 1) { dl_iterate_phdr(show, 0); stop(); }
  return 0;
}
"""


RUST = """
use std::{cell::Cell, collections::HashMap};
#[no_mangle] pub extern "C" fn hello(n: i32) -> i32 {
    let mut m = HashMap::new(); m.insert(n, "x");
    let r = std::panic::catch_unwind(|| { if m.len() == 1 { panic!("a") } 1 });
    std::thread::spawn(move || n + 3).join().unwrap() + r.unwrap_or(4)
}
thread_local! { static X: Cell<i32> = Cell::new(5); }
pub fn other() -> i32 { X.with(|x| { x.set(x.get() + 1); x.get() }) }
pub fn main() { std::process::exit(hello(1) + other()); }
"""
MUSL = """
#define _GNU_SOURCE
#include <errno.h>
#include <link.h>
#include <stdio.h>
#include <string.h>
extern char **environ; static __thread int mine = 5; int *where; int (*volatile compare)(const char *, const char *) = strcmp;
static int show(struct dl_phdr_info *i, size_t n, void *data) {
  char *tp; __asm__("mov %%fs:0, %0" : "=r"(tp));
  dprintf(1, "%s@%lu@%lu@%lu\\n", i->dlpi_name, (long)i->dlpi_addr, (long)i->dlpi_tls_modid, i->dlpi_tls_data ? tp - (char *)i->dlpi_tls_data : 0);
  return 0;
}
__attribute__((noinline)) void stop(void) { __asm__("nop"); }
int main(int argc, char **argv) {
  where = &mine;
  if (argc > 1) { dl_iterate_phdr(show, 0); stop(); }
  return !environ || errno || compare("a", "a") || *where != 5 ? 1 : 7;
}
"""


class Links:
    """The library and programs of all linkers. A program runs with the library of the same linker."""

    def __init__(self, test, d):
        self.test, self.d, self.answers = test, d, Counter()
        (d / "provider.c").write_text(PROVIDER)
        (d / "provider.map").write_text(SCRIPT)
        (d / "program.c").write_text(PROGRAM)

    def compile(self, name, source, *options, compiler="gcc"):
        run(compiler, "-O1", "-c", source, "-o", name, *options, cwd=self.d)

    def make(self, name, *command, each=None, linkers=None):
        """Link with each linker, or with `linkers`, and check the file for the words of the command. `each` gives more words for a linker."""
        def one(linker):
            path = self.d / f"{name}.{linker}"
            words = [*command, *(each(linker) if each else [])]
            run(words[0], f"-B{self.d / linker}", *words[1:], "-o", path, cwd=self.d)
            words = self.test.words(*words)
            p = run(self.test.main, "--command", path, *words, cwd=self.d, ok=False)
            assert p.returncode == 0, (path, p.stdout, p.stderr)
            self.agree(path, words)
            return linker, (path, words)
        with ThreadPoolExecutor(4) as pool:
            return dict(pool.map(one, [linker for linker in self.test.linkers if linker in (linkers or self.test.linkers)]))

    def agree(self, path, words):
        """What the proof about requests assumes of the inputs holds for the file, if the checker of the detailed description finds places in it."""
        if self.test.agree and words[0] == "ld.bfd":
            answer = run(self.test.agree, "--file", path, *words, cwd=self.d, ok=False).stdout.strip()
            # The description has the names of --defsym in a file of their own, and the Lean linker the note of --package-metadata. The proof leaves these out.
            assert (answer.startswith("otherwise: objects") if any("defsym" in w or "package-metadata" in w for w in words) else answer == "alike") or answer.startswith("unknown"), (path, answer, words)
            self.answers[answer.split(":")[0]] += 1

    def provider(self, *options, directory="lib", flags=()):
        """The library, in a directory for each linker."""
        name = f"{directory}.o"
        self.compile(name, "provider.c", "-fPIC", "-fcommon", *flags)
        made = self.make(directory, "gcc", "-shared", name, "-Wl,-soname,libprovider.so.1,--version-script=provider.map", *options)
        for linker, (path, _) in made.items():
            place = self.d / f"{directory}-{linker}"
            place.mkdir()
            (place / "libprovider.so.1").write_bytes(path.read_bytes())
            (place / "libprovider.so").symlink_to("libprovider.so.1")
        return made

    def program(self, name, *options, flags=(), directory="lib", linkers=None):
        """A program for the library. It returns 7 if all is as it should be."""
        self.compile(f"{name}.o", "program.c", *flags)
        def each(linker):
            place = self.d / f"{directory}-{linker}"
            return [f"-L{place}", "-lprovider", f"-Wl,-rpath,{place}"]
        made = self.make(name, "gcc", *options, f"{name}.o", each=each, linkers=linkers)
        for path, _ in made.values():
            for environment in ({}, {"LD_BIND_NOW": "1"}):
                status = run(path, ok=False, env={**os.environ, **environment}).returncode
                assert status == 7, (path, environment, status)
        return made


def process(main, path, *arguments, environment=None):
    """Stop a program at `stop`, and compare every word that the loader fills in, in all files, with the model."""
    b = path.read_bytes()
    stop = symbols(path)["stop"]
    reader, writer = os.pipe()
    pid = os.fork()
    if not pid:
        try:
            ptrace(0, 0)
            os.dup2(writer, 1)
            os.execve(path, [str(path), "stop", *map(str, arguments)], {**os.environ, "LD_BIND_NOW": "1", **(environment or {})})
        finally:
            os._exit(1)
    os.close(writer)
    try:
        assert os.WIFSTOPPED(os.waitpid(pid, 0)[1])
        moves = struct.unpack_from("<H", b, 16)[0] == 3
        bias = min(int(line.split("-")[0], 16) for line in Path(f"/proc/{pid}/maps").read_text().splitlines()
                   if line.endswith(str(path)))-segments_of(b)[0][4]//4096*4096
        with open(f"/proc/{pid}/mem", "r+b", buffering=0) as memory:
            def read(a, n):
                memory.seek(a)
                return memory.read(n)
            memory.seek(bias+stop)
            memory.write(b"\xcc")
            ptrace(7, pid)
            status = os.waitpid(pid, 0)[1]
            assert os.WIFSTOPPED(status) and os.WSTOPSIG(status) == signal.SIGTRAP, (path, status)
            rows = [line.split("@") for line in os.read(reader, 65536).decode().splitlines()]
            # The kernel's own library has no file.
            rows = [[os.path.realpath(row[0] or path), *row[1:]] for i, row in enumerate(rows) if not i or row[0] and "vdso" not in row[0]]
            assert moves or rows[0][1] == "0"
            # The model says where the block of a program is.
            template = next((h for h in headers(b) if h[1] == 7), None)
            if template:
                size, align = template[7], max(1, template[8])
                assert rows[0][2:] == ["1", str((template[4]+size+align-1)//align*align-template[4])], rows[0]
            files = ["@".join(row) for row in rows]
            access, counts = access_of(pid), {}
            for k, row in enumerate(rows):
                c = Path(row[0]).read_bytes()
                sealed = [(int(row[1])+h[4], int(row[1])+h[4]+h[7]) for h in headers(c) if h[1] == 0x6474e552]
                same = other = 0
                for line in run(main, "--process", k, *files).stdout.splitlines():
                    kind, site, *values = line.split()
                    site = int(site)
                    fixed = any(p <= site < q for p, q in sealed)
                    if kind == "copy":
                        size, source = map(int, values)
                        good = read(site, size) == read(source, size) or any(n != 0 for n in read(site, size))
                        fixed = True
                    elif kind == "number":
                        good = struct.unpack("<Q", read(site, 8))[0] == int(values[0])
                    elif kind == "chosen":
                        chosen, = struct.unpack("<Q", read(site, 8))
                        # Some resolvers of glibc return nothing on this processor.
                        good = chosen != int(values[0]) and access.get(chosen//4096*4096, 0) & 1 or not chosen and "libc" in row[0]
                    elif kind == "descriptor":
                        # For a block at a fixed distance, the second word is the offset from the thread pointer.
                        function, offset = struct.unpack("<Qq", read(site, 16))
                        good = access.get(function//4096*4096, 0) & 1 and offset == int(values[0])
                    else:
                        raise AssertionError((path, row[0], line))
                    # The files can have changed their own data since.
                    assert good or not fixed or "ld-" in row[0], (path, row[0], line, read(site, 16).hex())
                    same, other = same+bool(good), other+(not good)
                assert same >= 9*other, (path, row[0], same, other)
                counts[Path(row[0]).name] = f"{same} of {same+other}"
        print(f"  the process of {path.name} has the words of the model: {', '.join(f'{v} in {k}' for k, v in counts.items())}")
    finally:
        os.close(reader)
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)


class Dynamic:
    """The tables of a file, to damage them. An address is that in the file."""

    def __init__(self, path):
        self.b, self.at = path.read_bytes(), {}
        self.header = next(h for h in headers(self.b) if h[1] == 2)
        for p in range(self.header[3], self.header[3]+self.header[6], 16):
            tag, _ = struct.unpack_from("<QQ", self.b, p)
            if tag == 0:
                break
            self.at.setdefault(tag, []).append(p)
        self.names = [self.row(i)[0] for i in range(self.count())]

    def tag(self, tag):
        return struct.unpack_from("<Q", self.b, self.at[tag][0]+8)[0]

    def text(self, i):
        p = position(self.b, self.tag(5))+i
        return self.b[p:self.b.index(b"\0", p)].decode()

    def count(self):
        start, count = struct.unpack_from("<Q", self.b, 40)[0], struct.unpack_from("<H", self.b, 60)[0]
        return next(struct.unpack_from("<Q", self.b, start+64*i+32)[0]//24 for i in range(count) if struct.unpack_from("<I", self.b, start+64*i+4)[0] == 11)

    def symbol(self, i):
        """The place of row `i` in the file."""
        return position(self.b, self.tag(6))+24*i

    def row(self, i):
        name, info, other, place, value, size = struct.unpack_from("<IBBHQQ", self.b, self.symbol(i))
        return self.text(name), info, other, place, value, size

    def entries(self, table=7, size=8):
        """The places of the entries in the file, with their fields."""
        if table not in self.at:
            return []
        first = position(self.b, self.tag(table))
        return [(first+i, *struct.unpack_from("<QIIq", self.b, first+i)) for i in range(0, self.tag(size), 24)]

    def entry(self, kind, name=None):
        return next(e for e in self.entries()+self.entries(23, 2) if e[2] == kind and (name is None or self.names[e[3]] == name))

    def change(self, *parts):
        """A copy with other bytes at some places in the file."""
        c = bytearray(self.b)
        for p, new in parts:
            c[p:p+len(new)] = new
        return bytes(c)

    def number(self, p, value, code="<Q"):
        return p, struct.pack(code, value)

    def retag(self, old, new, value):
        """The entry for tag `old` gets another meaning."""
        p = self.at[old][0]
        return self.change(self.number(p, new), self.number(p+8, value))

    def free_bucket(self):
        """A bucket of DT_GNU_HASH without names."""
        t = position(self.b, self.tag(0x6ffffef5))
        buckets, _, blooms = struct.unpack_from("<III", self.b, t)
        return next((k for k in range(buckets) if struct.unpack_from("<I", self.b, t+16+8*blooms+4*k)[0] == 0), None)

    def hidden_from(self, name):
        """The table of the kind DT_GNU_HASH no longer has the row of the name."""
        t = position(self.b, self.tag(0x6ffffef5))
        buckets, first, blooms = struct.unpack_from("<III", self.b, t)
        p = t+16+8*blooms+4*buckets+4*(self.names.index(name)-first)
        return p, struct.pack("<I", struct.unpack_from("<I", self.b, p)[0] ^ 2)


def program_damage(path):
    """Copies of the program at a fixed address with one fault each."""
    d = Dynamic(path)
    b = d.b
    version = position(d.b, d.tag(0x6ffffff0))+2*d.names.index("aligned")+1
    yield "a hidden version for a copied variable", d.change((version, bytes([d.b[version] ^ 0x80])))
    yield "another machine", d.change((18, b"\x03"))
    end = len(b)+-len(b) % 4096
    table, count = struct.unpack_from("<Q", b, 32)[0], struct.unpack_from("<H", b, 56)[0]
    moved = bytearray(b+bytes(end-len(b))+b[table:table+56*count])
    struct.pack_into("<Q", moved, 32, end)
    # Without a header for the headers themselves.
    struct.pack_into("<I", moved, end+next(h[0] for h in headers(b) if h[1] == 6)-table, 0)
    yield "program headers outside of memory", bytes(moved)
    yield "another loader", d.change((b.index(b"/lib64/ld-linux"), b"/lib32"))
    own = next(h for h in headers(b) if h[1] == 6)
    yield "program headers at another address", d.change(d.number(own[0]+8, own[3]+56), d.number(own[0]+16, own[4]+56), d.number(own[0]+32, own[6]-56))
    p, q = d.at[1][:2]
    yield "two libraries swapped", d.change((p, b[q:q+16]), (q, b[p:p+16]))
    jump = d.entry(7, "plain")
    yield "a first name that isn't empty", d.change((d.symbol(0)+4, b"\x10"))
    yield "an addend for a function", d.change(d.number(jump[0]+16, 8))
    yield "a binding at the start", d.retag(21, 24, 0)
    yield "a table without an end", d.change(d.number(d.at[8][0]+8, 1 << 40))
    note = next(h for h in headers(b) if h[1] == 4)
    yield "a note at another address", d.change(d.number(note[0]+16, note[4]+4))
    block = next(h for h in headers(b) if h[1] == 7)
    yield "more first values than thread-local variables", d.change(d.number(block[0]+32, block[7]+4))
    yield "a tag twice", d.retag(21, 11, 24)
    yield "a filter", d.retag(21, 0x7fffffff, d.tag(1))
    yield "another size of symbols", d.change(d.number(d.at[11][0]+8, 32))
    yield "another first function", d.change(d.number(d.at[12][0]+8, d.tag(12)+4))
    yield "a constructor too few", d.change(d.number(d.at[27][0]+8, d.tag(27)-8))
    # The first value of the word is the address of the code that asks for the function.
    late = position(b, struct.unpack_from("<Q", b, position(b, jump[1]))[0])
    late += 4*(b[late:late+4] == b"\xf3\x0f\x1e\xfa")
    yield "another number in a late call", d.change(d.number(late+1, struct.unpack_from("<I", b, late+1)[0] ^ 1, "<I"))
    copy = d.entry(5, None)
    name = "copied_first"
    yield "a name less for a copy", d.change(d.hidden_from(name))
    yield "a copy that is too short", d.change(d.number(d.symbol(d.names.index(name))+16, 8))
    yield "a copy of another variable", d.change(d.number(copy[0]+12, d.names.index("aligned" if d.names[copy[3]] != "aligned" else "constant"), "<I"))
    yield from address_damage(path)
    row = d.symbol(jump[3])
    yield "a request for another name", d.change(d.number(row, struct.unpack_from("<I", b, d.symbol(d.names.index("hook")))[0], "<I"))
    yield "another format of versions", d.change(d.number(position(b, d.tag(0x6ffffffe)), 2, "<H"))
    yield "versions behind the last library", d.change(d.number(d.at[0x6fffffff][0]+8, d.tag(0x6fffffff)-1))
    versions = position(b, d.tag(0x6ffffff0))
    yield "a request for another version", d.change((versions+2*jump[3], b[versions+2*d.names.index("__libc_start_main"):][:2]))


def library_damage(path):
    """Copies of the library with one fault each."""
    d = Dynamic(path)
    b = d.b
    relative = d.entry(8)
    yield "a moved word with a name", d.change(d.number(relative[0]+12, d.names.index("plain"), "<I"))
    yield "another address in a moved word", d.change(d.number(relative[0]+16, relative[4]+8))
    if 0x6ffffff9 in d.at:
        yield "too many moved words", d.change(d.number(d.at[0x6ffffff9][0]+8, d.tag(0x6ffffff9)+1))
        yield "a search in itself first", d.retag(0x6ffffff9, 16, 0)
        yield "a library that stays", d.retag(0x6ffffff9, 0x6ffffffb, 8)
    if d.tag(23) == d.tag(7)+d.tag(8):
        yield "entries that count twice", d.change(d.number(d.at[8][0]+8, d.tag(8)+24))
    address = d.entry(6, "taken")
    yield "an address from an entry for calls", d.change(d.number(address[0]+8, 7, "<I"))
    yield "another name for itself", d.change(d.number(d.at[14][0]+8, d.tag(14)+3))
    optional = d.symbol(d.names.index("no_hook"))
    yield "a name that it insists on", d.change((optional+4, bytes([0x10 | b[optional+4] & 15])))
    t = position(b, d.tag(0x6ffffef5))
    blooms, = struct.unpack_from("<I", b, t+8)
    yield "an empty filter", d.change((t+16, bytes(8*blooms)))
    if d.free_bucket() is not None:
        yield "a bucket that leads out of memory", d.change((t+16+8*blooms+4*d.free_bucket()+3, b"\x10"))
    yield "a function that nobody finds", d.change(d.hidden_from("plain"))
    versions = position(b, d.tag(0x6ffffff0))
    plain = d.names.index("plain")
    yield "a hidden version", d.change((versions+2*plain+1, b"\x80"))
    if "farewell" in d.names and "__tls_get_addr" in d.names:
        other = b[versions+2*d.names.index("__tls_get_addr"):][:2]
        yield "a hidden version for a name that it asks for", d.change((versions+2*d.names.index("farewell"), bytes([other[0], other[1] | 0x80])))
    yield "another version", d.change((versions+2*plain, b[versions+2*d.names.index("constant"):][:2]))
    yield "another address for others", d.change(d.number(d.symbol(plain)+8, d.row(plain)[4]+4))
    yield "a variable for others that is too long", d.change(d.number(d.symbol(d.names.index("aligned"))+16, 8))
    yield "a protected function that isn't", d.change((d.symbol(d.names.index("guarded"))+5, b"\0"))
    yield "a thread-local variable at another place", d.change(d.number(d.symbol(d.names.index("thread_one"))+8, 8))
    one = d.entry(7, "preempted")
    yield "a function that others can't replace", d.change(d.number(one[0]+8, 8, "<I"), d.number(one[0]+12, 0, "<I"), d.number(one[0]+16, d.row(d.names.index("preempted"))[4]))
    if "P1" in d.names:
        # Nothing asks for the name of the version itself.
        row = position(b, d.tag(0x6ffffff0))+2*d.names.index("P1")
        yield "a version that isn't there", d.change(d.number(row, 99, "<H"))
        yield "a version with an address", d.change(d.number(d.symbol(d.names.index("P1"))+6, 1, "<H"))
    module = next(e for e in d.entries() if e[2] == 17)
    yield "another offset in the block", d.change(d.number(module[0]+16, module[4]+4))


def other_damage(path):
    """Faults that need a file with more tables."""
    d = Dynamic(path)
    b = d.b
    if 4 in d.at:
        t, i = position(b, d.tag(4)), d.names.index("plain")
        buckets, = struct.unpack_from("<I", b, t)
        # The row before it in its bucket, or the bucket, no longer leads to the row.
        links = [t+8+4*k for k in range(buckets+d.count())]
        yield "a name less in one of two tables", d.change(*((p, b[t+8+4*(buckets+i):][:4]) for p in links if struct.unpack_from("<I", b, p)[0] == i))
        ends = [t+8+4*(buckets+k) for k in range(1, d.count()) if struct.unpack_from("<I", b, t+8+4*(buckets+k))[0] == 0]
        yield "a circle in a table", d.change(d.number(ends[-1], (ends[-1]-t-8)//4-buckets, "<I"))
    if any(e[2] == 18 for e in d.entries()):
        yield "no word about its thread-local variables", d.change(d.number(d.at[30][0]+8, d.tag(30) & ~16))


def packed_damage(path):
    d = Dynamic(path)
    b = d.b
    # The loader has to know packed relocations. No name goes with this version.
    p = position(b, d.tag(0x6ffffffe))
    while d.text(struct.unpack_from("<I", b, p+4)[0]) != "libc.so.6":
        p += struct.unpack_from("<I", b, p+12)[0]
    q = other = p+struct.unpack_from("<I", b, p+8)[0]
    while d.text(struct.unpack_from("<I", b, other+8)[0]) == "GLIBC_ABI_DT_RELR":
        other += struct.unpack_from("<I", b, other+12)[0]
    while d.text(struct.unpack_from("<I", b, q+8)[0]) != "GLIBC_ABI_DT_RELR":
        q += struct.unpack_from("<I", b, q+12)[0]
    yield "a version that no library has", d.change(d.number(q, 7, "<I"))
    yield "two versions with one number", d.change((q+6, b[other+6:other+8]))
    # The second record: the first one is what the others share.
    table = next(h for h in headers(b) if h[1] == 0x6474e550)[3]
    first = table+4+struct.unpack_from("<i", b, table+4)[0]
    second = first+4+struct.unpack_from("<I", b, first)[0]
    yield "an unwind record of a gigabyte", d.change(d.number(second+3, b[second+3] ^ 0x40, "<B"))
    yield "packed relocations that glibc doesn't accept", d.change((q, b[other:other+4]), (q+8, b[other+8:other+12]))


def address_damage(path):
    """The code at the address that the program gives a function goes on through another word."""
    d = Dynamic(path)
    taken = position(d.b, d.row(d.names.index("taken"))[4])
    taken += 4*(d.b[taken:taken+4] == b"\xf3\x0f\x1e\xfa")
    assert d.b[taken:taken+2] == b"\xff\x25"
    version = position(d.b, d.tag(0x6ffffff0))+2*d.names.index("taken")+1
    yield "a hidden version for a function with an address", d.change((version, bytes([d.b[version] ^ 0x80])))
    yield "an address that runs another function", d.change(d.number(taken+2, struct.unpack_from("<i", d.b, taken+2)[0]+8, "<i"))


def writable_damage(path):
    """The call of an optional name that is missing never runs, so only the loader sees its word."""
    d = Dynamic(path)
    if "missing" in d.names:
        e = d.entry(7, "missing")
        code = next(h for h in segments_of(d.b) if h[2] & 1)
        yield "a word in the code", d.change(d.number(e[0], code[4]+code[6]))


# Each way to compile and link the program, with what its name stands for.
WAYS = {
    "pie": (["-fPIE"], []),
    "fixed": (["-fno-pic"], ["-no-pie", "-Wl,-z,lazy"]),
    "large": (["-fPIC", "-fno-plt", "-DOLD"], ["-Wl,-z,lazy,--hash-style=both"]),
    "packed": (["-fPIC", "-mtls-dialect=gnu2"], ["-Wl,-z,pack-relative-relocs,--hash-style=sysv,-E,--gc-sections"]),
}


def part_loader(test, d):
    """Programs with a library, in each way that code can find its names."""
    links = Links(test, d)
    links.provider()
    for name, (flags, options) in WAYS.items():
        made = links.program(name, *options, flags=flags)
        for path, _ in made.values():
            process(test.main, path)
    # A file that comes before the library and has some of its names, and one that is opened later.
    (d / "early.c").write_text("int plain(void) { return 3; } int preempted(void) { return 1; } int thread_zero_; __thread int thread_one = 11; int no_hook(void) { return 0; }\n")
    (d / "plugin.c").write_text("""extern int plain(void), preempted(void), copied[4], hook(void); extern __thread int thread_one; int also(void) { return preempted(); }
      static __thread int own = 3; int *addresses[] = {copied, 0}; int (*functions[])(void) = {plain, hook, also};
      int sum(void) { return plain() + hook() + thread_one + ++own + also(); }\n""")
    for name in ("early", "plugin"):
        links.compile(f"{name}.o", f"{name}.c", "-fPIC")
        links.make(name, "gcc", "-shared", f"{name}.o", f"-Wl,-soname,{name}.so")
    for linker, (path, _) in made.items():
        process(test.main, path, d / f"plugin.{linker}", environment={"LD_PRELOAD": str(d / f"early.{linker}")})


# What is about the file. The others are about the command, or about the choices that the search makes.
CLAUSES = set("""fits visible orders.known orders.unnamed orders.plain orders.apart orders.writable orders.counted orders.sizes orders.understood orders.inside orders.searchable orders.headers orders.directory
requests.loader requests.located requests.needed requests.named requests.names requests.versions requests.records requests.numbered requests.packed requests.symbolic requests.eager requests.flags requests.threads requests.unique
starts.functions starts.rows exports.alike exports.complete exports.honest exports.hidden copied late runs.program runs.addresses""".split())


def part_options(test, d):
    """Options for libraries and programs that change which names others find or replace."""
    links = Links(test, d)
    (d / "names.list").write_text("{ preempted; copied*; threads; };\n")
    links.compile("lib.o", "provider.c", "-fPIC", "-fcommon")
    script = "-Wl,--version-script=provider.map"
    for i, options in enumerate((["-Wl,-Bsymbolic"], ["-Wl,-Bsymbolic-functions,-z,now"], ["-Wl,--dynamic-list=names.list"],
                                 ["-Wl,-z,nodelete,-z,origin,-soname,x.so", "-Wl,-rpath,$ORIGIN,-rpath,/opt", "-Wl,-z,norelro"],
                                 ["-Wl,--disable-new-dtags,-rpath,/opt,--gc-sections"])):
        # With a list, LLD takes the file of a thread-local variable from the loader, but the offset from this file. If another file has the name too,
        # that is another variable.
        linkers = test.linkers
        test.linkers = {k: v for k, v in linkers.items() if k != "lld" or "dynamic-list" not in options[0]}
        links.make(f"library{i}", "gcc", "-shared", "lib.o", script, *options)
        test.linkers = linkers
    links.compile("dialect.o", "provider.c", "-fPIC", "-mtls-dialect=gnu2", "-fvisibility=protected")
    links.make("dialect", "gcc", "-shared", "dialect.o", script, "-Wl,-soname,x.so")
    links.provider()
    links.program("exporting", "-rdynamic", "-Wl,--defsym=also=hook,--defsym=five=5")
    links.program("listing", "-Wl,--dynamic-list=names.list,--gc-sections", "-no-pie", flags=["-ffunction-sections"])
    # Without a use of the library, a program can do without it.
    (d / "small.c").write_text("int main(void) { return 0; }\n")
    links.compile("small.o", "small.c")
    for option in ("--as-needed", "--no-as-needed"):
        made = links.make(f"small{option}", "gcc", "small.o", f"-Wl,{option}", each=lambda k: [f"-L{d / f'lib-{k}'}", "-lprovider"])
        for path, _ in made.values():
            assert ("libprovider" in run("readelf", "-d", path).stdout) == (option == "--no-as-needed"), path
    # Code takes the address of one name of an indirect function, and a library could ask for the other. GNU ld and LLD give each name its own address.
    (d / "names.c").write_text("""static int chosen(int n) { return n+6; } static void *choose(void) { return chosen; }
int one(int) __attribute__((ifunc("choose"))); extern int other(int) __attribute__((alias("one")));
""")
    (d / "caller.c").write_text("int one(int); int (*volatile p)(int); int main(void) { p = one; return p(1); }\n")
    links.compile("names.o", "names.c")
    links.compile("caller.o", "caller.c", "-fno-pic")
    command = ["gcc", "-no-pie", "-Wl,-E", "caller.o", "names.o"]
    links.make("caller", *command, linkers=["bald"])
    for linker in {"bfd", "lld"} & set(test.linkers):
        run("gcc", f"-B{d / linker}", *command[1:], "-o", "two-addresses", cwd=d)
        p = run(test.main, "--command", "two-addresses", *test.words(*command), cwd=d, ok=False)
        assert p.returncode and "[exports.complete] others can't find other" in p.stdout, (linker, p.stdout)
    # A library with a third name from --defsym, and a word of data that nothing refers to.
    (d / "word.c").write_text("int one(int); __attribute__((used)) static int (*word)(int) = one; int again(int); int use(void) { return again(1); }\n")
    links.compile("word.o", "word.c", "-fPIC")
    links.make("words", "gcc", "-shared", "-Wl,--defsym=again=one", "names.o", "word.o")
    # The loader adds the load address to a number, unless its row says SHN_ABS. At a fixed address that makes no difference.
    def section(path):
        x = Dynamic(path)
        yield "a number in a section", x.change(x.number(x.symbol(x.names.index("five"))+6, 1, "<H"))
    refuse(test, links.make("numbers", "gcc", "-shared", "-Wl,--defsym=five=5", "word.o", "names.o"), section, set())
    fixed = links.make("fixed-numbers", "gcc", "-no-pie", "-rdynamic", "-Wl,--defsym=five=5", "small.o", each=lambda k: [f"-L{d / f'lib-{k}'}", "-lprovider"])
    for path, words in fixed.values():
        (_, copy), = section(path)
        (d / "other-row").write_bytes(copy)
        out = run(test.main, "--like", f"{path},other-row", *words, cwd=d, ok=False).stdout.splitlines()
        assert len(out) == 2 and all(line.startswith("correct ") for line in out), out
    # A library calls a function and takes its address. GNU ld then has one word for both, and in a program that gives the function an address, it holds that one.
    (d / "both.c").write_text("int far(int); int (*where(void))(int) { return far; } int call(void) { return far(1)+far(2); }\n")
    links.compile("both.o", "both.c", "-fPIC")
    for option in ("now", "lazy"):
        links.make(f"both-{option}", "gcc", "-shared", "both.o", f"-Wl,-z,{option}")
    # Comments of both kinds in a version script. One hides a part.
    (d / "comments.map").write_text("V1 { global: again* /* x */; /*/ local: * ; */ };\n#c { use; };\n#V3 { one; };\nV2 { global: **; local: *; } V1 # older\n;\n")
    links.make("comments", "gcc", "-shared", "-Wl,--defsym=again=one,--version-script=comments.map", "names.o", "word.o")
    # GNU ld and Bald refuse a part in which what is local comes first.
    (d / "order.map").write_text("{ local: *; global: use; };\n")
    path, words = links.make("ordered", "gcc", "-shared", "word.o", "names.o")["bfd"]
    p = run(test.main, "--command", path, *words, "--version-script=order.map", cwd=d, ok=False)
    assert p.returncode and "without a meaning" in p.stdout+p.stderr, (p.stdout, p.stderr)
    # A command with something that the description has no words for is right for no file.
    path, words = links.make("again", "gcc", "small.o")["bfd"]
    (d / "strange.map").write_text('{ extern "C++" { f*; }; };\n')
    for more in (["-z", "execstack"], ["--version-script=strange.map"], ["--icf=all"], ["-T", "x"], ["--filter=x"]):
        p = run(test.main, "--command", path, *words, *more, cwd=d, ok=False)
        assert p.returncode, (more, p.stdout)
    # Options that change the order, what the linker prints, or what no loader reads. The first ones are in the default commands of distributions. LLD doesn't know all of them.
    quiet = ("--sort-common,--warn-common,--no-warn-execstack,--no-warn-rwx-segments,--print-gc-sections,--print-memory-usage,--no-keep-memory,--cref,--no-relax,--emit-relocs",
             "--sort-common=descending,--sort-section=alignment,--package-metadata={}")
    for i, options in enumerate(quiet):
        links.make(f"quiet{i}", "gcc", "-shared", "lib.o", script, f"-Wl,{options}", linkers={"bfd", "bald"})
        links.program(f"quiet-program{i}", f"-Wl,{options}", linkers={"bfd", "bald"})
    replaced_storage(links, d)


def replaced_storage(links, d):
    """COMMON storage and a weak definition of a variable that libraries have too, one with a value and one without, in many orders."""
    sources = {"main": "extern int v; int main(void) { return v; }", "common": "int v;", "hidden": '__attribute__((visibility("hidden"))) int v;',
               "weak": "__attribute__((weak)) int v = 7;", "five": "int v = 5;", "zero": "int v = 0;"}
    for name, text in sources.items():
        (d / f"{name}.c").write_text(text+"\n")
        links.compile(f"{name}.o", f"{name}.c", "-fPIC" if name in ("five", "zero") else "-fPIE", "-fcommon")
    for name in ("five", "zero"):
        run("gcc", "-shared", f"{name}.o", "-o", f"lib{name}.so", f"-Wl,-soname,lib{name}.so", cwd=d)
    # What the program returns with --as-needed, and then with --no-as-needed. LLD always keeps the storage, which is its bug #73693.
    for inputs, status in (("common five", (5, 5)), ("five common", (5, 5)), ("hidden five", (0, 0)), ("common zero", (0, 0)), ("common five weak", (7, 7)), ("common zero weak", (0, 0)),
                           ("common zero five", (5, 0)), ("common five zero", (5, 5)), ("zero common five", (0, 0)), ("common zero five weak", (7, 7)),
                           # GNU ld refuses these.
                           ("weak common five", (5, 5)), ("common zero weak five", (5, 0)),
                           # Its copy of the first library's variable is another right answer than the storage that Bald and the Lean linker keep.
                           ("zero five common", (0, 0))):
        words = [f"lib{name}.so" if name in ("five", "zero") else f"{name}.o" for name in inputs.split()]
        others = {"bald", "lean"} if inputs in ("weak common five", "common zero weak five", "zero five common") else {"bfd", "bald", "lean"}
        for option, code in zip(("--as-needed", "--no-as-needed"), status):
            made = links.make(f"storage{option}-{'-'.join(inputs.split())}", "gcc", f"-Wl,{option}", "main.o", *words, f"-Wl,-rpath,{d}", linkers=others)
            for path, _ in made.values():
                assert run(path, ok=False).returncode == code, (path, code)


def part_languages(test, d):
    """C++ and Rust, and programs from Clang and for musl."""
    links = Links(test, d)
    run("g++", "-O1", "-fPIC", "-ffunction-sections", "-c", "main.cc", cwd=d)
    for name, options in (("cxx", []), ("cxx-fixed", ["-no-pie", "-Wl,-z,lazy"]), ("cxx-gc", ["-Wl,--gc-sections"])):
        for path, _ in links.make(name, "g++", *options, "main.o").values():
            assert run(path).stdout == "x yy tls oops 2\n", path
    links.make("cxx-library", "g++", "-shared", "main.o")
    if shutil.which("clang"):
        run("clang", "-O1", "-fcommon", "-c", "first.c", "second.c", cwd=d)
        for path, _ in links.make("clang", "clang", "first.o", "second.o").values():
            assert run(path, ok=False).returncode == 224
    if shutil.which("musl-gcc"):
        (d / "musl.c").write_text(MUSL)
        run("musl-gcc", "-O1", "-c", "musl.c", cwd=d)
        for path, _ in links.make("musl", "musl-gcc", "musl.o").values():
            assert run(path, ok=False).returncode == 7
            process(test.main, path)
    (d / "crate.rs").write_text(RUST)
    # rustc deletes its files after the link, so its linker is a script that does all of this.
    script = d / "rust-linker"
    script.write_text(f"#!/bin/sh\nexec {shlex.join([sys.executable, __file__, str(test.main), str(d), *test.linkers])} \"$@\"\n")
    script.chmod(0o755)
    libraries = subprocess.check_output(["rustc", "--print", "target-libdir"], text=True, cwd=d).strip()

    def crate(kind, *options):
        out = d / f"rust-{kind}{len(options)}"
        run("rustc", "-O", "--crate-name=x", f"--crate-type={kind}", "crate.rs", f"-Clinker={script}", "-o", out, *options, cwd=d)
        for linker in test.linkers if kind == "bin" else []:
            p = run(f"{out}.{linker}", ok=False, env={**os.environ, "LD_LIBRARY_PATH": libraries})
            assert p.returncode == 14, (linker, p)
    crate("bin")
    crate("cdylib")
    with ThreadPoolExecutor(2) as pool:
        list(pool.map(lambda kind: crate(kind, "-Cprefer-dynamic"), ("bin", "dylib")))


def rust_linker(main, directory, linkers, words):
    """Link with each linker, and check the file."""
    i = words.index("-o")
    out = words[i+1]
    words = [w for w in words[:i]+words[i+2:] if "gcc-ld" not in w and not w.startswith("-fuse-ld")]

    def one(linker):
        path = f"{out}.{linker}"
        command = ["cc", f"-B{directory}/{linker}", *words]
        run(*command, "-o", path)
        p = run(main, "--command", path, "ld.bfd", *driver_arguments(*command), ok=False)
        assert p.returncode == 0, (p.stdout, p.stderr)
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(one, linkers))
    shutil.copy(f"{out}.{linkers[0]}", out)


def wrong_by_gnu(words, reason):
    """GNU ld 2.42 makes files that go wrong in these cases, and the description refuses them."""
    # It keeps a PLT entry that nothing uses for a function that nothing defines. If the loader looks for it at the start, the program doesn't start.
    # Without a use of a late call, it can leave an empty entry where glibc only knows functions. That program doesn't start either.
    # An alias with an offset has SHN_ABS, so the loader doesn't add the load address.
    return "no reason to ask for __tls_get_addr" in reason or reason.startswith("[late] the late call of ") and reason.endswith(" of ") or \
        any(w.startswith("moved=") for w in words) and "the row of moved" in reason


def part_random(test, d):
    """Random links with a few names in objects, archives and libraries, and with less common options. Every file is right, except for known faults."""
    import system_link_meaning_random as links

    def one(seed):
        folder = d / str(seed)
        folder.mkdir()
        words = links.scenario(seed, folder)
        made = [k for k in ("bfd", "bald", "lean") if k in test.linkers and
                run(test.directory / k / "ld", *words, "-o", k, cwd=folder, ok=False).returncode == 0]
        # Bald goes back to archives, so it can link more than GNU ld, whose selection of files the description follows.
        if made in ([], ["bald"]):
            return "no link"
        p = run(test.main, "--command", ",".join(made), "ld.bfd", *words, cwd=folder, ok=False)
        if p.returncode == 2:
            return "an option without a meaning"
        lines = p.stdout.splitlines()[1:]
        assert len(lines) == len(made), (seed, p.stdout, p.stderr)
        for k, line in zip(made, lines):
            reason = line.split(": ", 1)[1]
            assert line.startswith("correct ") or k == "bfd" and wrong_by_gnu(words, reason), (seed, words, line)
        shutil.rmtree(folder)
        return "right" if all(line.startswith("correct ") for line in lines) else "a fault of GNU ld"
    with ThreadPoolExecutor(4) as pool:
        print(" ", dict(Counter(pool.map(one, range(300)))))


def beyond_lld(linker, words, reason):
    """Why the description refuses a file by LLD's rules that has a known fault, or that it doesn't cover."""
    libraries = any(w.endswith(".so") for w in words)
    if linker == "lld" and "no hash table" in reason and "--dynamic-linker" in words and not libraries:
        return "a program of LLD without a dynamic section, which crashes in the loader"
    wrapped = [a for w, a in zip(words, words[1:]) if w == "--wrap"]
    if linker == "lld" and (m := re.search(r"others can't find (\w+)$", reason)) and m[1] in wrapped:
        return "COMMON storage for f with --wrap f, which LLD doesn't export"
    if "__wrap_" in reason and any(w.startswith("--wrap") for w in words):
        return "a missing __wrap_ name"
    if reason.endswith("overlapping sections"):
        return "two equal sections that nothing refers to"
    return None


def part_missing(test, d, flavors):
    """By LLD's rules, a missing weak name is zero everywhere in a program that is linked without any library. The loader looks for it if there is one, even if the output doesn't need it."""
    (d / "maybe.s").write_text(".globl _start\n_start: call maybe@PLT\n mov maybe@GOTPCREL(%rip), %rax\n.weak maybe\n.data\n.quad maybe\n.section .note.GNU-stack\n")
    (d / "other.s").write_text(".globl other\nother: ret\n.section .note.GNU-stack\n")
    for name in ("maybe", "other"):
        run("as", f"{name}.s", "-o", f"{name}.o", cwd=d)
    run(test.directory / "lld" / "ld", "-shared", "other.o", "-soname", "libother.so", "-o", "libother.so", cwd=d)
    for kind in ([], ["-pie"], ["-shared"]):
        for library in ([], ["libother.so"], ["--as-needed", "libother.so"]):
            for option in ([], ["-z", "dynamic-undefined-weak"], ["-z", "nodynamic-undefined-weak"]):
                words = ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", "-z", "notext", *kind, *option, "maybe.o", *library]
                # Here LLD leaves the name to the loader. The Lean linker doesn't have this option of LLD.
                if kind == ["-pie"] and not library and "dynamic-undefined-weak" in option:
                    continue
                asked = {}
                for k in flavors:
                    run(test.directory / k / "ld", *flavors[k], *words, "-o", f"maybe.{k}", cwd=d)
                    asked[k] = " maybe" in run("readelf", "-rW", f"maybe.{k}", cwd=d).stdout
                assert set(asked.values()) == {bool(kind == ["-shared"] or library) and "nodynamic-undefined-weak" not in option}, (words, asked)


def part_named(test, d, flavors):
    """By LLD's rules, `--defsym x=y` doesn't give x the visibility of y, and COMMON storage grows to the size of a library's variable or gives way to it. An undefined __wrap_f has the binding of f."""
    (d / "alias.s").write_text(""".globl hidden, protected
.hidden hidden
.protected protected
.data
hidden: .quad 1
protected: .quad 2
.type hidden, @object
.type protected, @object
.size hidden, 8
.size protected, 8
.quad x, z
.section .note.GNU-stack
""")
    (d / "tentative.s").write_text(".globl _start\n_start: mov v@GOTPCREL(%rip), %rax\n call f@PLT\n.comm v, 4, 4\n.section .note.GNU-stack\n")
    for name in ("alias", "tentative"):
        run("as", f"{name}.s", "-o", f"{name}.o", cwd=d)

    def row(path, name):
        return next(w[2:7] for w in map(str.split, run("readelf", "--dyn-syms", "-W", path, cwd=d).stdout.splitlines()) if len(w) == 8 and w[7] == name)

    def judge(paths, words):
        p = run(test.main, "--command", ",".join(paths), "ld.lld", *words, cwd=d, ok=False)
        return [line.startswith("correct ") for line in p.stdout.splitlines()[1:]]
    words = ["-shared", "alias.o", "--defsym", "x=hidden", "--defsym", "z=protected"]
    for k in flavors:
        run(test.directory / k / "ld", *flavors[k], *words, "-o", f"alias.{k}", cwd=d)
        assert row(f"alias.{k}", "x")[2:4] == row(f"alias.{k}", "z")[2:4] == ["GLOBAL", "DEFAULT"], k
    # GNU ld follows its own rule.
    run(test.directory / "bfd" / "ld", *words, "-o", "alias.bfd", cwd=d)
    assert judge([*(f"alias.{k}" for k in flavors), "alias.bfd"], words) == [True]*len(flavors) + [False]
    # An undefined __wrap_n0 is weak if n0 was, whatever the reference is.
    for name, text in (("uses", ".globl f\nf: call n0@PLT"), ("asks", ".globl f\n.weak n0\nf: call n0@PLT"), ("weak", ".weak n0\nn0: ret"), ("strong", ".globl n0\nn0: ret")):
        (d / f"{name}.s").write_text(f"{text}\n.section .note.GNU-stack\n")
        run("as", f"{name}.s", "-o", f"{name}.o", cwd=d)
    for objects, bind in (("uses.o weak.o", "WEAK"), ("asks.o weak.o", "WEAK"), ("uses.o strong.o", "GLOBAL"), ("asks.o strong.o", "GLOBAL")):
        words = ["-shared", "--wrap", "n0", *objects.split()]
        for k in flavors:
            run(test.directory / k / "ld", *flavors[k], *words, "-o", f"bound.{k}", cwd=d)
            assert row(f"bound.{k}", "__wrap_n0")[2] == bind, (k, objects)
        assert all(judge([f"bound.{k}" for k in flavors], words)), objects
    for bind in ("globl", "weak"):
        for section, value in (("data", ".quad 5, 6, 7, 8"), ("bss", ".skip 32")):
            (d / "own.s").write_text(f""".{bind} v
.{section}
.balign 32
v: {value}
.type v, @object
.size v, 32
.text
.globl f
.type f, @function
f: mov v@GOTPCREL(%rip), %rax
 ret
.section .note.GNU-stack
""")
            library = f"lib{bind}{section}.so"
            run("as", "own.s", "-o", "own.o", cwd=d)
            run(test.directory / "lld" / "ld", "-shared", "own.o", "-o", library, cwd=d)
            for inputs in (["tentative.o", library], [library, "tentative.o"]):
                words = ["--dynamic-linker", "/lib64/ld-linux-x86-64.so.2", *inputs]
                for k in flavors:
                    run(test.directory / k / "ld", *flavors[k], *words, "-o", f"tentative.{k}", cwd=d)
                kept = {k: row(f"tentative.{k}", "v")[0] == "32" for k in flavors}
                # LLD always keeps the storage, which is its bug #73693. The others take a library's variable with initial values.
                assert kept == {k: k == "lld" or (bind, section) != ("globl", "data") for k in flavors}, (words, kept)
                right = judge([f"tentative.{k}" for k in flavors], words)
                assert right == [k != "lld" or (bind, section) != ("globl", "data") for k in flavors], words


def part_renamed(test, d):
    """Random commands with --wrap and shared libraries by LLD's rules. The Lean linker and the description select the files of Bald, with few exceptions, and
    the files that they write are right. For a file of LLD that isn't, the reason has a name."""
    if "lld" not in test.linkers or "lean" not in test.linkers or int(re.search(r"LLD (\d+)", run(test.directory / "lld" / "ld", "--version").stdout)[1]) < 23:
        return
    names = ["a", "b", "c", "__wrap_a", "__real_a", "__wrap_b", "__real_b"]
    flavors = {k: ["--flavor", "ld.lld"] if k == "lean" else [] for k in ("lld", "bald", "lean") if k in test.linkers}
    if "bald" in flavors:
        script = d / "bald" / "ld"
        script.write_text(script.read_text().replace("ld.bfd", "ld.lld"))

    def known(k, text, wrapped):
        """Why the description refuses a file, if each clause that fails has a known reason."""
        why = set()
        for part in re.sub(r"^wrong \w+: ", "", text).split("; "):
            if m := re.search(r"others can't find __real_(\w+)$", part):
                if m[1] not in wrapped:
                    return None
                why.add("LLD drops __real_f")
            elif "no hash table" in part:
                why.add("a program of LLD without a dynamic section, which crashes in the loader")
            elif "wrong value, not" in part:
                why.add("LLD doesn't report a missing name" if k == "lld" else "Bald keeps a file's own __real_f if only a library has f")
            elif "two definitions of" in part:
                why.add("no error for a second definition, since __real_f is weak")
            elif "no reason to ask for" in part:
                why.add("LLD asks for a name that nothing refers to")
            else:
                return None
        return " and ".join(sorted(why))

    def one(seed):
        rng, folder = random.Random(seed), d / f"renamed{seed}"
        folder.mkdir()
        objects = [f"o{i}" for i in range(6)]
        for o in objects:
            out, own = [f".data\n.globl mark_{o}\nmark_{o}: .quad 1"], rng.sample(names, rng.choice([0, 1, 1, 2]))
            out += [f"{rng.choice(['.globl', '.globl', '.weak'])} {n}\n.type {n}, @object\n.size {n}, 8\n{n}: .quad 2" for n in own]
            for n in rng.sample(names, rng.choice([0, 1, 2, 2])):
                out += [f".weak {n}"]*(n not in own and rng.random() < 0.3) + [f".hidden {n}"]*(rng.random() < 0.12) + [f".quad {n}"]
            (folder / f"{o}.s").write_text("\n".join(out) + "\n.section .note.GNU-stack\n")
        (folder / "begin.s").write_text(f".globl _start\n_start: ret\n.data\n.quad a, {rng.choice(['b', '__real_a', 'c'])}\n.section .note.GNU-stack\n")
        for o in ("begin", *objects):
            run("as", f"{o}.s", "-o", f"{o}.o", cwd=folder)
        words, inside = ["begin.o"], set()
        while objects:
            n, kind = rng.randint(1, 3), rng.random()
            some, objects = objects[:n], objects[n:]
            files, name = [f"{o}.o" for o in some], f"x{len(objects)}"
            if kind < 0.2:
                words += files
            elif kind < 0.55:
                if not run(test.directory / "bfd" / "ld", "-shared", "-z", "notext", *files, "-soname", f"{name}.so", "-o", f"{name}.so", cwd=folder, ok=False).returncode:
                    words += ["--as-needed", f"{name}.so", "--no-as-needed"] if rng.random() < 0.3 else [f"{name}.so"]
                    inside |= set(some)
            else:
                run("ar", "rcs", f"{name}.a", *files, cwd=folder)
                words.append(f"{name}.a")
        wrapped = ["a"] + ["b"]*(rng.random() < 0.4)
        words = [*(f"--wrap={n}" for n in wrapped), *(["-u", rng.choice([n for n in names if not n.startswith("__real_")])] if rng.random() < 0.2 else []),
                 *rng.choice([["--dynamic-linker", "/l"], ["--dynamic-linker", "/l", "-pie"], ["-shared"]]), *words]
        theirs = run(test.directory / "lld" / "ld", *words, "--trace", "--noinhibit-exec", "-z", "muldefs", "-o", "out", cwd=folder, ok=False).stdout
        theirs = re.findall(r"\bo\d(?=\.o)", theirs)
        if "bald" in flavors:
            other = run(test.directory / "bald" / "ld", *words, "--trace", "--noinhibit-exec", "-z", "muldefs", "-o", "out", cwd=folder, ok=False).stdout
            other = re.findall(r"\bo\d(?=\.o)", other)
        ours = [o for o in re.findall(r"mark_(o\d)", run(test.main, "--files", "ld.lld", *words, cwd=folder).stdout) if o not in inside]
        if not within(ours, theirs) or "bald" in flavors and sorted(ours) != sorted(other):
            return ["another order"]
        made = [k for k in flavors if run(test.directory / k / "ld", *flavors[k], *words, "-o", k, cwd=folder, ok=False).returncode == 0]
        if not made:
            return ["no link"]
        lines = run(test.main, "--command", ",".join(made), "ld.lld", *words, cwd=folder, ok=False).stdout.splitlines()[1:]
        assert len(lines) == len(made), (seed, words)
        found = []
        for k, line in zip(made, lines):
            why = f"right for {k}" if line.startswith("correct ") else "LLD loads a member that nothing refers to" if k == "lld" and ours != theirs \
                else k != "lean" and known(k, line, wrapped)
            assert why, (seed, words, line)
            found.append(why)
        shutil.rmtree(folder)
        return found
    with ThreadPoolExecutor(4) as pool:
        counts = Counter(x for found in pool.map(one, range(800)) for x in found)
    # LLD reads the names of a library one by one, and loads a member between them. A hidden reference takes nothing from a library.
    assert counts["another order"] <= 8 and counts["right for lean"] > 200 and counts["right for lld"] > 80, counts
    for why, n in counts.items():
        print(f"  {n} times: {why}")


def part_lazy(test, d):
    """The random links by LLD's rules, where a library takes part as soon as it is read. The files that LLD, Bald and the Lean linker make are right."""
    import system_link_meaning_random as links
    if "lld" not in test.linkers or int(re.search(r"LLD (\d+)", run(test.directory / "lld" / "ld", "--version").stdout)[1]) < 23:
        return
    flavors = {k: ["--flavor", "ld.lld"] if k == "lean" else [] for k in ("lld", "bald", "lean") if k in test.linkers}
    if "bald" in flavors:
        script = d / "bald" / "ld"
        script.write_text(script.read_text().replace("ld.bfd", "ld.lld"))
    known = Counter()

    def one(seed):
        folder = d / f"lazy{seed}"
        folder.mkdir()
        words = links.scenario(seed, folder)
        made = [k for k in flavors if run(test.directory / k / "ld", *flavors[k], *words, "-o", k, cwd=folder, ok=False).returncode == 0]
        if not made:
            return "no link"
        p = run(test.main, "--command", ",".join(made), "ld.lld", *words, cwd=folder, ok=False)
        if p.returncode == 2:
            return "an option without a meaning"
        lines = p.stdout.splitlines()[1:]
        assert len(lines) == len(made), (seed, p.stdout, p.stderr)
        for k, line in zip(made, lines):
            if not line.startswith("correct "):
                why = beyond_lld(k, words, line.split(": ", 1)[1])
                assert why, (seed, words, line)
                known[why] += 1
        # The definition and the fast checker select the same files.
        p = run(test.main, "--files", "ld.lld", *words, cwd=folder, ok=False)
        assert p.returncode == 0, (seed, words, p.stderr)
        shutil.rmtree(folder)
        return "right" if all(line.startswith("correct ") for line in lines) else "known"
    with ThreadPoolExecutor(4) as pool:
        print(" ", dict(Counter(pool.map(one, range(900)))))
    for why, n in known.items():
        print(f"  refused {n} times: {why}")
    part_missing(test, d, flavors)
    part_named(test, d, flavors)
    # Compiler drivers name libgcc_s and libc twice, and the first one behind --as-needed.
    for name, command in (("lazy-cxx", ["g++", "main.o"]), ("lazy-old", ["g++", "-no-pie", "-Wl,--as-needed", "main.o", "-lm"]), ("lazy-lib", ["g++", "-shared", "-fPIC", "shared.o"])):
        if name == "lazy-lib":
            (d / "shared.cc").write_text("#include <string>\nstd::string twice(const std::string &s) { return s + s; }\n")
            run("g++", "-O1", "-fPIC", "-c", "shared.cc", cwd=d)
        words = driver_arguments(*command, cwd=d)
        for k in flavors:
            path = d / f"{name}.{k}"
            run(test.directory / k / "ld", *flavors[k], *words, "-o", path, cwd=d)
            p = run(test.main, "--command", path, "ld.lld", *words, cwd=d, ok=False)
            assert p.returncode == 0, (path, p.stdout, p.stderr)


def refuse(test, made, damage, alone):
    """The description refuses each damaged copy, at the layout of the good file. `alone` gets the clauses that refuse one by themselves."""
    def one(linker):
        path, words = made[linker]
        copies = []
        for name, b in damage(path):
            assert b != path.read_bytes(), name
            copies.append((name, path.with_name(f"{path.name}-{len(copies)}")))
            copies[-1][1].write_bytes(b)
        out = run(test.main, "--like", ",".join(map(str, [path, *(p for _, p in copies)])), *words, cwd=test.directory, ok=False).stdout.splitlines()
        assert len(out) == len(copies)+1 and out[0].startswith("correct "), (path, out[:3])
        lines = []
        for (name, p), line in zip(copies, out[1:]):
            p.unlink()
            assert not line.startswith("correct "), f"accepted {path.name} with {name}"
            clauses = re.findall(r"\[(\w+(?:\.\w+)?)\]", line)
            if len(clauses) == 1:
                alone.add(clauses[0])
            lines.append(f"  {path.name} with {name}: {', '.join(clauses)}")
        return lines
    with ThreadPoolExecutor(4) as pool:
        for lines in pool.map(one, made):
            print("\n".join(lines))


def part_bytes(test, d):
    """Change random bytes in the tables of a program and of its library. A copy that the description accepts runs like the original."""
    links = Links(test, d)
    libraries = links.provider("-Wl,-z,lazy")
    programs = links.program("fixed", *WAYS["fixed"][1], flags=WAYS["fixed"][0])

    def one(linker):
        rng, lines = random.Random(7), []
        for (path, words), library in ((programs[linker], False), (libraries[linker], True)):
            b = path.read_bytes()
            start, count = struct.unpack_from("<Q", b, 40)[0], struct.unpack_from("<H", b, 60)[0]
            sections = [struct.unpack_from("<IIQQQQIIQQ", b, start+64*i) for i in range(count)]
            names = b[sections[struct.unpack_from("<H", b, 62)[0]][4]:]
            # What a linker makes itself, apart from notes.
            tables = {b".interp", b".gnu.hash", b".hash", b".dynsym", b".dynstr", b".gnu.version", b".gnu.version_r", b".gnu.version_d", b".rela.dyn", b".rela.plt",
                      b".plt", b".plt.sec", b".plt.got", b".dynamic", b".got", b".got.plt"}
            places = [i for s in sections if names[s[0]:names.index(b"\0", s[0])] in tables for i in range(s[4], s[4]+s[5])]
            places += range(24, 64+56*struct.unpack_from("<H", b, 56)[0])
            # The description doesn't limit the memory of a program, but this computer does.
            huge = {row+i for row, kind, *_ in headers(b) if kind == 1 for i in range(43, 48)}
            places = [i for i in places if i not in huge]
            copies = []
            for i in sorted(rng.sample(places, 100)):
                c = bytearray(b)
                c[i] ^= 1 << rng.randrange(8)
                copies.append((i, path.with_name(f"{path.name}-byte{i}")))
                copies[-1][1].write_bytes(c)
                copies[-1][1].chmod(0o755)
            accepted = []
            # The checker needs more than a second for each copy.
            for first in range(0, len(copies), 20):
                some = copies[first:first+20]
                out = run(test.main, "--like", ",".join(map(str, [path, *(p for _, p in some)])), *words, cwd=d, ok=False).stdout.splitlines()
                assert len(out) == len(some)+1 and out[0].startswith("correct "), (path, len(out), some[len(out)-1:][:1], out[:1])
                accepted += [c for c, line in zip(some, out[1:]) if line.startswith("correct ")]
            failed = []
            for i, p in accepted:
                environment = dict(os.environ)
                command = [p]
                if library:
                    place = d / f"{p.name}-place"
                    place.mkdir()
                    shutil.copy(p, place / "libprovider.so.1")
                    # The program's own search path comes after this variable.
                    environment["LD_LIBRARY_PATH"], command = str(place), [programs[linker][0]]
                for more in ({}, {"LD_BIND_NOW": "1"}):
                    try:
                        status = run(*command, ok=False, env={**environment, **more}).returncode
                    except OSError as error:
                        status = error.strerror
                    if status != 7:
                        failed.append((hex(i), more, status))
            assert not failed, (path, failed)
            for _, p in copies:
                p.unlink()
            lines.append(f"  {path.name}: {len(copies)-len(accepted)} of {len(copies)} changed bytes are refused, and with the others it runs alike: "
                         f"{' '.join(hex(i) for i, _ in accepted)}")
        return lines
    with ThreadPoolExecutor(4) as pool:
        for lines in pool.map(one, test.linkers):
            print("\n".join(lines))


def versioned_names(test, d):
    """Match the two versions in ShortRequestExamples on actual loader rows."""
    links = Links(test, d)
    (d / "versions.c").write_text(r'''int old(void) { return 1; } int current(void) { return 2; }
        __asm__(".symver old,f@P1\n.symver current,f@@P2");''')
    (d / "versions.map").write_text("P1 { global: f; local: *; }; P2 { global: f; } P1;")
    links.compile("versions.o", "versions.c", "-fPIC")
    providers = links.make("versions", "gcc", "-nostdlib", "-shared", "versions.o",
                           "-Wl,--version-script=versions.map,-soname,versions.so")
    for linker, (path, words) in providers.items():
        x = Dynamic(path)
        versions = position(x.b, x.tag(0x6ffffff0))
        rows = [versions+2*i+1 for i, name in enumerate(x.names) if name == "f"]
        assert sorted(x.b[p] >> 7 for p in rows) == [0, 1], path
        for p in rows:
            copy = d / f"changed.{linker}"
            copy.write_bytes(x.change((p, bytes([x.b[p] ^ 128]))))
            result = run(test.main, "--like", f"{path},{copy}", *words, cwd=d, ok=False)
            assert result.returncode and "[exports.complete]" in result.stdout, (linker, result.stdout)
    (d / "uses.c").write_text("int f(void); int call(void) { return f(); }")
    (d / "leftover.c").write_text('int old(void); __asm__(".symver old,f@P1"); __attribute__((visibility("hidden"))) int (*ptr)(void) = old;')
    links.compile("uses.o", "uses.c", "-fPIC")
    links.compile("leftover.o", "leftover.c", "-fPIC")
    made = links.make("requests", "gcc", "-nostdlib", "-shared", "uses.o", "leftover.o",
                      each=lambda k: [str(providers[k][0])])
    # Only leftover.o insists on f@P1. The plain f of uses.o binds to f@@P2.
    for linker, (path, words) in made.items():
        x = Dynamic(path)
        old = x.symbol(x.entry(1, "f")[3])+4
        assert x.b[old] >> 4 == 1, linker
        weak = d / f"weak-old.{linker}"
        weak.write_bytes(x.change((old, bytes([0x20 | x.b[old] & 15]))))
        check = [test.main, "--like", f"{path},{weak}"]
        p = run(*check, *words, cwd=d, ok=False)
        assert p.returncode and "[requests.names]" in p.stdout, (linker, p.stdout)
        run(*check, *(w for w in words if w != "leftover.o"), cwd=d)


def part_faults(test, d):
    """Damaged copies. For each clause about the file, one is refused by it alone."""
    versioned_names(test, d)
    links, alone = Links(test, d), set()
    library = links.provider("-Wl,-z,lazy")
    refuse(test, library, library_damage, alone)
    refuse(test, links.program("fixed", *WAYS["fixed"][1], flags=WAYS["fixed"][0]), program_damage, alone)
    # Two hash tables, and thread-local variables at a fixed distance from the thread pointer.
    more = links.provider("-Wl,--hash-style=both", directory="more", flags=["-ftls-model=initial-exec"])
    refuse(test, more, other_damage, alone)
    refuse(test, links.program("packed", *WAYS["packed"][1], flags=WAYS["packed"][0]), packed_damage, alone)
    refuse(test, links.program("eager", "-no-pie", "-Wl,-z,now", flags=["-fno-pic"]), writable_damage, alone)
    # This program never calls the functions, so only other files would notice.
    (d / "address.c").write_text("int taken(int), plain(int); int main(void) { int (*volatile f)(int) = taken, (*volatile g)(int) = plain; return f == g; }\n")
    links.compile("address.o", "address.c", "-fno-pic")
    links.compile("other.o", "address.c", "-fPIC")
    refuse(test, links.make("address", "gcc", "-no-pie", "-Wl,-z,lazy", "address.o", each=lambda k: [f"-L{d / f'lib-{k}'}", "-lprovider"]), address_damage, alone)
    # DT_GNU_FLAGS_1. LLD doesn't know the option.
    def unique(path):
        x = Dynamic(path)
        yield "no word that it is unique", x.change(x.number(x.at[0x6ffffdf4][0]+8, 0))
    single = [k for k in test.linkers if k in ("bfd", "bald")]
    refuse(test, links.make("unique", "gcc", "-shared", "other.o", "-Wl,-z,nounique,-z,unique", linkers=single), unique, alone)
    links.make("shared-again", "gcc", "-shared", "other.o", "-Wl,-z,unique,-z,nounique", linkers=single)
    # Entries that nothing uses, from an object that the checked command doesn't have. glibc looks for their names all the same.
    (d / "uses.c").write_text("int f(void), plain(int); int uses(void) { return f() + plain(0); }\n")
    (d / "uses.map").write_text("Q1 { global: uses; local: *; };\n")
    (d / "leftover.c").write_text("""extern int aligned __attribute__((weak)), gone __attribute__((weak)), f_old(void); __asm__(".symver f_old,f@P1");
      __attribute__((visibility("hidden"))) void *left[] = {&aligned, &gone, f_old};\n""")
    (d / "open.c").write_text("""#include <dlfcn.h>\n#include <stdio.h>\nint main(int n, char **v) { void *p = dlopen(v[1], RTLD_NOW); int (*f)(void) = p ? (int (*)(void))dlsym(p, "uses") : 0;
      if (!f) puts(dlerror()); return f ? f() : 1; }\n""")
    run("gcc", "open.c", "-o", "open", cwd=d)
    links.compile("uses.o", "uses.c", "-fPIC")
    links.compile("leftover.o", "leftover.c", "-fPIC")
    strong = lambda x, i: (x.symbol(i)+4, bytes([0x10 | x.b[x.symbol(i)+4] & 15]))
    def harmless(path):
        x = Dynamic(path)
        yield "optional names, and an older version of one that it insists on", x.b
        yield "a name that only the command insists on", x.change(strong(x, x.names.index("aligned")))
        if "Q1" in x.names:
            yield "the name of its own version", x.change(x.number(x.entry(1, "gone")[0]+12, x.names.index("Q1"), "<I"))
    def leftover(path):
        x = Dynamic(path)
        aligned = x.names.index("aligned")
        yield "a version that the library has for other names", x.change(strong(x, aligned), (x.symbol(aligned), x.b[x.symbol(x.names.index("plain")):][:4]))
        yield "a name that only the file insists on", x.change(strong(x, x.names.index("gone")))
    made = links.make("leftover", "gcc", "-shared", "uses.o", "leftover.o", "-Wl,-u,aligned,--version-script=uses.map",
                      each=lambda k: [f"-L{d / f'lib-{k}'}", "-lprovider", f"-Wl,-rpath,{d / f'lib-{k}'}"])
    made = {k: (path, [w for w in words if w != "leftover.o"]) for k, (path, words) in made.items()}
    for linker, (path, words) in made.items():
        for name, b in harmless(path):
            copy = d / f"harmless.{linker}"
            copy.write_bytes(b)
            p = run(test.main, "--like", f"{path},{copy}", *words, cwd=d, ok=False)
            assert p.returncode == 0, (linker, name, p.stdout, p.stderr)
            # f gives 2 and plain 3.
            p = run(d / "open", copy, ok=False)
            assert p.returncode == 5, (linker, name, p.stdout)
            print(f"  {path.name} with {name}: runs")
    refuse(test, made, leftover, alone)
    # Without the function, a call would go to address zero.
    def optional(path):
        x = Dynamic(path)
        yield "a name that it no longer insists on", x.change((x.symbol(x.names.index("plain"))+4, bytes([0x20])))
    refuse(test, links.make("lenient", "gcc", "-shared", "uses.o", each=lambda k: [f"-L{d / f'lib-{k}'}", "-lprovider"]), optional, alone)
    # glibc doesn't open those.
    for linker, (path, _) in made.items():
        for name, b in leftover(path):
            (d / f"harmless.{linker}").write_bytes(b)
            assert run(d / "open", d / f"harmless.{linker}", ok=False).returncode == 1, (linker, name)
    # The code no longer calls __tls_get_addr, but GNU ld keeps the late call. It only does harm if the loader looks for the name at the start.
    (d / "idle-lib.c").write_text("extern __thread int away; int bounded(int c) { return c > 5 ? away : c; }\n")
    (d / "idle.c").write_text("""int bounded(int); __thread int away = 1, six = 6;
      __attribute__((force_align_arg_pointer)) void _start(void) { __asm__ volatile("syscall" :: "a"(231), "D"(bounded(1) + six)); __builtin_unreachable(); }\n""")
    links.compile("idle-lib.o", "idle-lib.c", "-fPIC")
    links.compile("idle.o", "idle.c", "-fPIC")
    run("gcc", "-shared", "-nostdlib", "idle-lib.o", "-Wl,-soname,libidle.so,-z,lazy", "-o", "libidle.so", cwd=d)
    idle = ["gcc", "-no-pie", "-nostdlib", "idle.o", "./libidle.so", f"-Wl,--allow-shlib-undefined,-rpath,{d}"]
    for path, _ in links.make("idle", *idle, "-Wl,-z,lazy").values():
        assert run(path, ok=False, env={k: v for k, v in os.environ.items() if k != "LD_BIND_NOW"}).returncode == 7, path
    if "bfd" in test.linkers:
        run("gcc", f"-B{d / 'bfd'}", *idle[1:], "-Wl,-z,now", "-o", "idle-now", cwd=d)
        p = run(test.main, "--command", "idle-now", *test.words(*idle, "-Wl,-z,now"), cwd=d, ok=False)
        # The row must not give the function an address: libraries would take it.
        x = Dynamic(d / "idle.bfd")
        (d / "idle.bad").write_bytes(x.change(x.number(x.symbol(x.names.index("__tls_get_addr"))+8, x.tag(23))))
        q = run(test.main, "--like", "idle.bfd,idle.bad", *test.words(*idle, "-Wl,-z,lazy"), cwd=d, ok=False)
        assert "[requests.names]" in q.stdout, q.stdout
        assert run(d / "idle-now", ok=False).returncode == 127 and "no reason to ask for __tls_get_addr" in p.stdout, p.stdout
    # Any other late call of a missing name is wrong: one that the code uses, although a library needs the name as well, and one that no library needs.
    (d / "lost-lib.c").write_text("int lost(void); int bounded(int c) { return c > 5 ? lost() : c; }\n")
    (d / "lost.c").write_text("""int bounded(int), LOST(void); int six = 6;
      __attribute__((force_align_arg_pointer)) void _start(void) { int n = bounded(1) + six; if (n > 7) n = LOST(); __asm__ volatile("syscall" :: "a"(231), "D"(n)); __builtin_unreachable(); }\n""")
    links.compile("lost-lib.o", "lost-lib.c", "-fPIC")
    run("gcc", "-shared", "-nostdlib", "lost-lib.o", "-Wl,-soname,liblost.so,-z,lazy", "-o", "liblost.so", cwd=d)
    for name in ("lost", "unknown"):
        links.compile(f"{name}.o", "lost.c", "-fno-pic", f"-DLOST={name}")
        words = ["gcc", "-no-pie", "-nostdlib", f"{name}.o", "./liblost.so", f"-Wl,--allow-shlib-undefined,-z,lazy,-rpath,{d}"]
        for linker in test.linkers:
            run(words[0], f"-B{d / linker}", *words[1:], "-Wl,--unresolved-symbols=ignore-all", "-o", "lost", cwd=d)
            p = run(test.main, "--command", "lost", *test.words(*words), cwd=d, ok=False)
            assert not p.stdout.startswith("correct ") and "\ncorrect " not in p.stdout, (name, linker, p.stdout)
            print(f"  a late call of {name} by {linker}: {(p.stdout or p.stderr).strip().splitlines()[-1][:160]}")
    print("refused by one clause alone:", ", ".join(sorted(alone)))
    assert alone == CLAUSES, sorted(alone ^ CLAUSES)


PARTS = {"loader": part_loader, "options": part_options, "languages": part_languages, "faults": part_faults, "bytes": part_bytes, "random": part_random, "lazy": part_lazy, "renamed": part_renamed}


if __name__ == "__main__":
    at = next(i for i, a in enumerate(sys.argv) if a.startswith("-"))
    rust_linker(sys.argv[1], sys.argv[2], sys.argv[3:at], sys.argv[at:])
