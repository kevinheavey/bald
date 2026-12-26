"""Test the short description of a correct program on files of several linkers, on damaged ones and in real processes.

short_program.py SHORT_MAIN --linker NAME=PATH... [--part NAME]...

SHORT_MAIN is the program made from ShortMain.lean. Each PATH is a linker that takes GNU ld's options, perhaps with some options of its own."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import ctypes
import os
from pathlib import Path
import random
import re
import shlex
import shutil
import signal
import struct
import subprocess
import tempfile
import threading


from link_reference_tools import driver_arguments


def run(*args, ok=True, **options):
    p = subprocess.run([str(a) for a in args], text=True, capture_output=True, timeout=300, **options)
    if ok and p.returncode:
        raise AssertionError((args, p.returncode, p.stdout[-2000:], p.stderr[-2000:]))
    return p


FIRST = """
int shared, order[8]; long common_big[20]; extern int puts2(const char *);
__attribute__((weak)) int pick(void) { return 1; }
__attribute__((constructor)) static void a1(void) { order[shared++] = 1; }
__attribute__((constructor(500))) static void a2(void) { order[shared++] = 2; }
static __thread int mine = 5; __thread int theirs;
const char *const names[] = {"alpha", "beta", "alphabeta"};
/* LLD protects these zeros after startup. */
__asm__(".pushsection .bss.rel.ro,\\"aw\\",@nobits\\nlate: .zero 64\\n.popsection");
int main(int argc, char **argv) {
  puts2(names[argc]);
  return pick()*100 + order[0]*4 + order[3] + (int)common_big[3] + mine + theirs;
}
"""
SECOND = """
#include <stdio.h>
#include <string.h>
extern int shared, order[8]; long common_big[40]; extern __thread int theirs;
int pick(void) { return 2; }
__attribute__((constructor)) static void b1(void) { order[shared++] = 3; }
__attribute__((constructor(400))) static void b2(void) { order[shared++] = 4; theirs = 0; }
int puts2(const char *s) { size_t (*f)(const char *) = strlen; return printf("%s %zu\\n", s, f(s)); }
"""
CXX = """
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
thread_local std::string name = "tls";
struct T { virtual ~T() {} virtual int f() const { return 1; } };
struct U : T { int f() const override { return 2; } };
int main(int c, char **) {
  std::vector<std::string> v{"x", "yy", name};
  try { if (c == 1) throw std::runtime_error("oops"); } catch (const std::exception &e) { v.push_back(e.what()); }
  T *t = new U;
  for (auto &s : v) std::cout << s << ' ';
  std::cout << t->f() << std::endl;
}
"""
# A program without a library, small enough to damage each of its bytes.
BARE = """
.globl _start
.section .text.start,"ax",@progbits
_start: call twice
  mov pointer(%rip), %rdi
  mov value@GOTPCREL(%rip), %rax
  mov (%rax), %eax
  add (%rdi), %eax
  add storage(%rip), %eax
  mov $own@tpoff, %rcx
  mov %eax, %edi
  mov $60, %eax
  syscall
.section .text.twice,"ax",@progbits
.globl twice
twice: lea text(%rip), %rsi
  lea 1f(%rip), %rdx
  ret
.section .rodata.str1.1,"aMS",@progbits,1
text: .string "some text"
1: .string "text"
.section .data.pointer,"aw"
.globl pointer
pointer: .quad value
.section .data.value,"aw"
.globl value
.balign 4
value: .long 20
.section .bss.storage,"aw",@nobits
storage: .skip 64
.section .tdata,"awT",@progbits
own: .long 3
.section .text.unused,"ax",@progbits
  call twice
"""


# Features that compilers seldom use today. The program returns 7 if all of them work.
OLD = """
#include <stdlib.h>
extern int alias, number_symbol, order[4], count;
extern __thread int far_thread;
int order[4], count, target = 3;
/* An offset in data counts from the start of the block, whatever the code does. LLD counts from the end. */
__asm__(".pushsection .rodata\\n.globl offsets\\noffsets: .quad far_thread@dtpoff, far_thread@tpoff\\n.popsection");
__asm__(".globl minus\\n.set minus, -1\\n.pushsection .rodata\\n.globl sizes\\nsizes: .long far_thread@size, common_table@size, 0\\n.popsection");
__attribute__((common)) char common_table[40]; extern const int sizes[];
long get_minus(void);
static void one(void) { order[count++] = 1; }
static void two(void) { order[count++] = 2; }
__attribute__((section(".ctors"), used)) static void (*first)(void) = one;
__attribute__((section(".ctors.65000"), used)) static void (*second)(void) = two;
/* A section with several constructors runs from its last to its first. */
__attribute__((used)) static void three(void) { order[count++] = 3; }
__attribute__((used)) static void four(void) { order[count++] = 4; }
__asm__(".pushsection .ctors.60000,\\"aw\\"\\n.quad three, four\\n.popsection");
void *__real_malloc(size_t);
static int wrapped;
void *__wrap_malloc(size_t n) { wrapped++; return __real_malloc(n); }
int get_thread(void);
int main(void) {
  free(malloc(7));
  int *volatile a = &alias, *volatile b = &target, *volatile c = &number_symbol;
  if (a != b || (long)c != 0x1234) return 1;
  if (count != 4 || order[0] != 2 || order[1] != 4 || order[2] != 3 || order[3] != 1) return 2;
  if (!wrapped) return 3;
  if (get_minus() != -1) return 5;
  if (sizes[0] != 4 || sizes[1] != 40 || *(volatile char *)common_table) return 6;
  return get_thread() == 11 ? 7 : 4;
}
"""
# Another name for an indirect function. Both have to give the same address, and it has to run what the resolver chose.
ALIAS = """
static int two(void) { return 2; }
static int (*pick(void))(void) { return two; }
int target(void) __attribute__((ifunc("pick")));
extern int alias(void);
int (*volatile p)(void) = alias, (*volatile q)(void) = target;
int main(void) { return p == q ? alias() + p() + q() : 1; }
"""
# Code can look up the start of the block once and count from there, which linkers replace in several ways.
THREADS = """
static __thread int a = 3, b = 5; static __thread int z[8]; __thread int shared_one = 9;
__attribute__((noinline)) int set(int i) { a += i; b += i; z[i] = a + b; return z[i]; }
__attribute__((noinline)) int get(int i) { return z[i] + a + b; }
__attribute__((noinline)) int other(void) { return shared_one; }
int main(void) { return set(1) == 10 && get(1) == 20 && other() == 9 ? 7 : 1; }
"""
LARGE = """
__thread int far_thread = 5; static __thread int near_thread = 6; extern int target;
__attribute__((common)) char common_table[30];
int get_thread(void) { return target == 3 ? far_thread + near_thread : 0; }
long get_minus(void) { long r; __asm__("mov $minus, %q0" : "=r"(r)); return r; }
"""


def compact(b):
    """The object with its RELA sections turned into CREL, which GNU's assembler cannot write."""
    b, start, count = bytearray(b), struct.unpack_from("<Q", b, 40)[0], struct.unpack_from("<H", b, 60)[0]

    def signed(v, bits):
        return v-(1 << bits) if v >> (bits-1) else v

    def uleb(v):
        out = bytearray()
        while v >= 128:
            out.append(v & 127 | 128)
            v >>= 7
        return bytes(out+bytes([v]))

    def sleb(v):
        out = bytearray()
        while True:
            low, v = v & 127, v >> 7
            if v == 0 and not low & 64 or v == -1 and low & 64:
                return bytes(out+bytes([low]))
            out.append(low | 128)

    for i in range(count):
        head = start+64*i
        kind, offset, size = *struct.unpack_from("<I", b, head+4), *struct.unpack_from("<QQ", b, head+24)
        if kind != 4:
            continue
        out, before = bytearray(uleb(size//24*8+4)), (0, 0, 0, 0)
        for p in range(offset, offset+size, 24):
            place, code, symbol, addend = struct.unpack_from("<QIIq", b, p)
            by, x, y, z = ((place-before[0]) % 2**64, symbol-before[1], code-before[2], signed((addend-before[3]) % 2**64, 64))
            low = (x != 0)+2*(y != 0)+4*(z != 0)
            out += bytes([by*8+low]) if by < 16 else bytes([by % 16*8+low+128])+uleb(by >> 4)
            out += b"".join(sleb(v) for v in (x, y, z) if v)
            before = place, symbol, code, addend
        struct.pack_into("<I", b, head+4, 0x40000014)
        struct.pack_into("<QQ", b, head+24, len(b), len(out))
        struct.pack_into("<QQ", b, head+48, 1, 1)
        b += out
    return bytes(b)


def selected(output, directory):
    """The objects of a link in order, from what --trace prints twice. An archive member gets a plus."""
    out = []
    for line in output.splitlines():
        if m := re.fullmatch(r"\((.*\.a)\)(.*)", line) or re.fullmatch(r"(.*\.a)\((.*)\)", line):
            path = directory / f"{Path(m[1]).name}-{m[2]}"
            if not path.exists():
                partial = path.with_suffix(f".{threading.get_ident()}")
                partial.write_bytes(subprocess.check_output(["ar", "p", m[1], m[2]]))
                partial.replace(path)
            out.append(f"+{path}")
        elif line.endswith(".o"):
            out.append(str(directory / line))
    return out


def headers(b):
    """The offset of each program header with its fields."""
    start, count = struct.unpack_from("<Q", b, 32)[0], struct.unpack_from("<H", b, 56)[0]
    return [(start+56*i, *struct.unpack_from("<IIQQQQQQ", b, start+56*i)) for i in range(count)]


def symbols(path):
    rows = (line.split() for line in run("nm", path).stdout.splitlines())
    return {row[-1]: int(row[0], 16) for row in rows if len(row) == 3}


def position(b, address):
    for _, kind, _, offset, vaddr, _, stored, _, _ in headers(b):
        if kind == 1 and vaddr <= address < vaddr+stored:
            return offset+address-vaddr
    raise AssertionError(hex(address))


class Test:
    def __init__(self, main, linkers, directory):
        self.main, self.linkers, self.directory = main, linkers, directory
        for name, path in linkers.items():
            (directory / name).mkdir()
            script = directory / name / "ld"
            program, *options = shlex.split(path)
            script.write_text(f'#!/bin/sh\nexec {shlex.join([os.path.abspath(shutil.which(program)), *options])} "$@"\n')
            script.chmod(0o755)

    def verify(self, paths, files, request="_start", same=False):
        """Whether each file is correct, with the reason if it isn't. With `same`, each has to be correct for the
        layout of the first one. Otherwise the layout is searched for in each."""
        out = run(self.main, *["--same"]*same, request, ",".join(map(str, paths)), *files, ok=False).stdout.splitlines()
        assert len(out) == len(paths), out
        return ["" if line.startswith("correct ") else line for line in out]

    def words(self, *command, linker="ld.bfd"):
        """The name of a linker, which says whose rules hold, and the words that a compiler driver passes to it."""
        return linker, *driver_arguments(*command, cwd=self.directory)

    def link(self, name, linker, *command):
        """Link with a compiler driver. The Lean linker has no --trace."""
        path = self.directory / f"{name}.{linker}"
        trace = ["-Wl,--trace,--trace"] if linker != "lean" else []
        p = run(command[0], f"-B{self.directory / linker}", *command[1:], *trace, "-o", path, cwd=self.directory)
        return path, selected(p.stdout+p.stderr, self.directory)

    def accept(self, name, *command, status, request="_start"):
        """Every linker makes a program that runs and that the description accepts."""
        def one(linker):
            path, files = self.link(name, linker, *command)
            # Bald's --trace doesn't have the order of loading, which decides between equal weak definitions.
            if linker in ("bald", "lean"):
                files = self.link(f"{name}.for-{linker}", "bfd", *command)[1]
            assert run(path, ok=False).returncode == status, path
            reason, = self.verify([path], files, request)
            assert not reason, reason
            return path, files
        with ThreadPoolExecutor(2) as pool:
            return dict(zip(self.linkers, pool.map(one, self.linkers)))

    def refuse(self, path, files, copies, request="_start"):
        """Some clause fails for each damaged copy, at the true layout. The result names them. `copies` are names with contents."""
        paths = []
        for name, b in copies:
            assert b != path.read_bytes(), name
            paths.append(self.directory / f"{path.name}-{name}")
            paths[-1].write_bytes(b)
        good, *bad = self.verify([path, *paths], files, request, same=True)
        assert not good, good
        for p in paths:
            p.unlink()
        for (name, _), reason in zip(copies, bad):
            assert reason, f"accepted {path.name} with {name}"
        return [f"  {path.name} with {name}: {reason.split(': ', 1)[1]}" for (name, _), reason in zip(copies, bad)]

    def refuse_all(self, made, damage, request="_start"):
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            for lines in pool.map(lambda link: self.refuse(*link, list(damage(link[0])), request), made.values()):
                print("\n".join(lines))


def damaged(path):
    """Copies of the program from FIRST and SECOND with one fault each."""
    b, names = path.read_bytes(), symbols(path)

    def change(address, new):
        c, p = bytearray(b), position(b, address)
        c[p:p+len(new)] = new
        return bytes(c)

    def header(kind, field, new, want=lambda h: True):
        c = bytearray(b)
        row = next(h for h in headers(b) if h[1] == kind and want(h))
        struct.pack_into("<I" if field < 2 else "<Q", c, row[0]+(4*field if field < 2 else 8*(field-1)), new(row))
        return bytes(c)

    main, code = names["main"], b[position(b, names["main"]):][:200]
    call = next(i for i in range(200) if code[i] == 0xe8 and
                (main+i+5+struct.unpack_from("<i", code, i+1)[0]) == names["puts2"])
    distance = struct.unpack_from("<i", code, call+1)[0]
    array, end = names["__init_array_start"], names["__init_array_end"]
    words = b[position(b, array):][:end-array]
    yield "a call one byte further", change(main+call+1, struct.pack("<i", distance+1))
    yield "a call to another function", change(main+call+1, struct.pack("<i", names["pick"]-main-call-5))
    yield "a changed instruction", change(main+call, b"\xe9")
    yield "two constructors swapped", change(array, words[-8:]+words[8:-8]+words[:8])
    yield "a missing constructor", change(end-8, bytes(8))
    yield "a pointer to another object", change(names["names"], struct.pack("<Q", names["names"]))
    yield "writable code", header(1, 1, lambda h: 7, lambda h: h[2] & 1)
    yield "constants that can be written", header(1, 1, lambda h: 6, lambda h: h[3] <= b.index(b"alphabeta\0") < h[3]+h[6])
    yield "data that cannot be written", header(1, 1, lambda h: 4, lambda h: h[2] & 2)
    yield "code that cannot run", header(1, 1, lambda h: 4, lambda h: h[2] & 1)
    yield "an executable stack", header(0x6474e551, 1, lambda h: 7)
    yield "too little zero-filled memory", header(1, 6, lambda h: h[7]-4096, lambda h: h[2] & 2 and h[8] > h[7]+4096 or h[2] & 2 and h[7] > h[6])
    yield "a smaller thread-local template", header(7, 6, lambda h: h[7]-4)
    yield "a shifted thread-local template", header(7, 3, lambda h: h[4]+8)
    yield "protection of ordinary data", header(0x6474e552, 6, lambda h: h[7]+0x4000)
    c = bytearray(b)
    struct.pack_into("<Q", c, 24, struct.unpack_from("<Q", b, 24)[0]+4)
    yield "another entry point", bytes(c)


def segments_of(b):
    return [h for h in headers(b) if h[1] == 1]


LIBC = ctypes.CDLL(None, use_errno=True)
LIBC.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
LIBC.ptrace.restype = ctypes.c_long


def ptrace(request, pid, data=0):
    if LIBC.ptrace(request, pid, None, data) < 0:
        raise OSError(ctypes.get_errno(), "ptrace")


def access_of(pid):
    """The access of each page, as in a program header."""
    out = {}
    for line in Path(f"/proc/{pid}/maps").read_text().splitlines():
        span, mode = line.split()[:2]
        first, last = (int(x, 16) for x in span.split("-"))
        for page in range(first, last, 4096):
            out[page] = 4*(mode[0] == "r")+2*(mode[1] == "w")+(mode[2] == "x")
    return out


def loaded(main, path, directory):
    """The memory of a new process is what `mapped` and `access` say, and at `main` each resolver has filled in its place."""
    model = directory / f"{path.name}.memory"
    rows = [line.split() for line in run(main, "--map", path, model).stdout.splitlines()]
    contents, at, total = model.read_bytes(), 0, 0
    b, names = path.read_bytes(), symbols(path)
    pid = os.fork()
    if not pid:
        try:
            ptrace(0, 0)
            quiet = os.open(os.devnull, os.O_WRONLY)
            os.dup2(quiet, 1)
            os.execv(path, [str(path)])
        finally:
            os._exit(1)
    try:
        assert os.WIFSTOPPED(os.waitpid(pid, 0)[1])
        access = access_of(pid)
        # A program that can move has its first page where the kernel put the file.
        moves = struct.unpack_from("<H", b, 16)[0] == 3
        bias = min(int(line.split("-")[0], 16) for line in Path(f"/proc/{pid}/maps").read_text().splitlines()
                   if line.endswith(str(path)))-segments_of(b)[0][4]//4096*4096
        assert moves or not bias, hex(bias)
        with open(f"/proc/{pid}/mem", "r+b", buffering=0) as memory:
            def read(a, n):
                memory.seek(a)
                return memory.read(n)
            for row in rows:
                if row[0] in ("resolver", "relative"):
                    continue
                first, size, flags = map(int, row)
                first += bias
                assert read(first, size) == contents[at:at+size], (path, hex(first))
                assert all(access[p] == flags for p in range(first, first+size, 4096)), (path, hex(first))
                at, total = at+size, total+size
            assert at == len(contents)
            resolvers = [tuple(map(int, row[1:])) for row in rows if row[0] == "resolver"]
            if "main" in names:
                memory.seek(bias+names["main"])
                memory.write(b"\xcc")
                ptrace(7, pid)
                status = os.waitpid(pid, 0)[1]
                assert os.WIFSTOPPED(status) and os.WSTOPSIG(status) == signal.SIGTRAP, status
                access = access_of(pid)
                for site, resolver in resolvers:
                    chosen, = struct.unpack("<Q", read(bias+site, 8))
                    assert chosen != bias+resolver and access[chosen//4096*4096] & 1, (path, hex(site))
                # The words that move, except for those that the program itself has changed since.
                moved = [tuple(map(int, row[1:])) for row in rows if row[0] == "relative"]
                same = sum(struct.unpack("<Q", read(bias+site, 8))[0] == bias+addend for site, addend in moved)
                sealed = [(s, a) for s, a in moved if any(h[1] == 0x6474e552 and h[4] <= s < h[4]+h[7] for h in headers(b))]
                assert all(struct.unpack("<Q", read(bias+s, 8))[0] == bias+a for s, a in sealed) and same*10 >= len(moved)*9, (path, "moved words", same, len(moved))
                # Constants and code stay as they were, and what the header asks to protect is protected.
                for h in segments_of(b):
                    if not h[2] & 2:
                        now = bytearray(read(bias+h[4], h[6]))
                        if h[4] <= names["main"] < h[4]+h[6]:
                            now[names["main"]-h[4]] = b[position(b, names["main"])]
                        assert now == b[h[3]:h[3]+h[6]], (path, "constants changed")
                for h in headers(b):
                    if h[1] == 0x6474e552:
                        assert all(access[bias+p] == 4 for p in range(h[4]//4096*4096, (h[4]+h[7])//4096*4096, 4096)), (path, "protection")
        print(f"  the process of {path.name}{f' at {bias:#x}'*moves} has the {total} bytes of the model and {len(resolvers)} chosen functions")
    finally:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)


def flips(test, path, files, count, seed, status):
    """Change each byte in a section, and random loaded ones outside. A copy that the description accepts runs like the original.
    For the original layout, only bytes outside of every section can change."""
    b = path.read_bytes()
    places = [tuple(map(int, line.split())) for line in run(test.main, "--places", "_start", path, *files).stdout.splitlines()]
    used = {position(b, a+i) for a, n in places for i in range(n) if any(h[4] <= a+i < h[4]+h[6] for h in segments_of(b))}
    start = 0x40+56*len(headers(b))
    others = [i for h in segments_of(b) for i in range(max(h[3], start), h[3]+h[6]) if i not in used]
    picks = sorted(used.union(random.Random(seed).sample(others, min(count, len(others)))))
    paths = []
    for i in picks:
        c = bytearray(b)
        c[i] ^= 1 << random.Random(seed+i).randrange(8)
        paths.append(test.directory / f"{path.name}-flip{i}")
        paths[-1].write_bytes(c)
        paths[-1].chmod(0o755)
    _, *same = test.verify([path, *paths], files, same=True)
    wrong = {i for i, reason in zip(picks, same) if reason}
    assert used and wrong == used, (path, sorted(map(hex, wrong ^ used)))
    accepted = [(i, p) for i, p, reason in zip(picks, paths, test.verify(paths, files)) if not reason]
    for i, p in accepted:
        assert run(p, ok=False).returncode == status, (path, hex(i))
    for p in paths:
        p.unlink()
    moved = [hex(i) for i, _ in accepted if i in used]
    print(f"  {path.name}: all {len(used)} changed bytes of sections are wrong for the layout, and {len(picks)-len(used)} others are not. "
          f"With another layout, {len(moved)} of the {len(used)} are right too, and these programs run alike: {' '.join(moved)}")


def part_c(test, d):
    # In the order of the constructors, 4 comes first and 3 last.
    made = test.accept("c", "gcc", "-static", "first.o", "second.o", status=224)
    # From the words of the command. LLD searches archives by another rule.
    paths = [path for linker, (path, _) in made.items() if linker != "lld"]
    print(run(test.main, "--command", ",".join(map(str, paths)), *test.words("gcc", "-static", "first.o", "second.o"), cwd=d).stdout, end="")
    for path, _ in made.values():
        loaded(test.main, path, d)
    test.refuse_all(made, damaged)
    # The same objects in another order: other constructors and another winner.
    path, files = made["bfd"]
    a, c = (next(i for i, f in enumerate(files) if f.endswith(n)) for n in ("first.o", "second.o"))
    files[a], files[c] = files[c], files[a]
    reason, = test.verify([path], files)
    assert reason, "accepted constructors in another order"
    print("  another order of objects:", reason.split(": ", 1)[1])


def part_old(test, d):
    """--defsym, --wrap, .ctors, the large code model and compact relocations, each from the words of the command."""
    (d / "old.c").write_text(OLD)
    (d / "large.c").write_text(LARGE)
    run("gcc", "-O1", "-c", "old.c", cwd=d)
    run("gcc", "-O1", "-fPIC", "-mcmodel=large", "-c", "large.c", cwd=d)
    options = ["-Wl,--defsym=alias=target,--defsym,number_symbol=0x1234,--wrap=malloc"]
    for name, large in (("old", "large.o"), ("compact", "large-compact.o")):
        if name == "compact":
            (d / large).write_bytes(compact((d / "large.o").read_bytes()))
        command = ["-static", *options, "old.o", large]
        for linker in test.linkers:
            # Only Bald and the Lean linker read compact relocations, and LLD does not run old constructors.
            if linker == "lld" or name == "compact" and linker == "bfd":
                continue
            path, _ = test.link(name, linker, "gcc", *command)
            assert run(path, ok=False).returncode == 7, path
            print(run(test.main, "--command", path, *test.words("gcc", *command), cwd=d).stdout, end="")
    (d / "alias.c").write_text(ALIAS)
    run("gcc", "-O1", "-c", "alias.c", cwd=d)
    for kind in ("-static", "-static-pie"):
        command = [kind, "-Wl,--defsym=alias=target", "alias.o"]
        for linker in test.linkers:
            path, _ = test.link(f"alias{kind}", linker, "gcc", *command)
            # GNU ld gives the two names different addresses at a fixed address. LLD 23 calls the start of the section as the resolver of the second name.
            right = linker != "lld" and (linker != "bfd" or kind != "-static")
            assert (run(path, ok=False).returncode == 6) == right, path
            p = run(test.main, "--command", path, *test.words("gcc", *command), cwd=d, ok=False)
            assert (p.returncode == 0) == right, p.stdout+p.stderr
            print(p.stdout, end="")


def loader_faults(path):
    """Copies of a program that can move with one fault in what its startup code reads."""
    b, names = path.read_bytes(), symbols(path)
    dynamic = next(h for h in headers(b) if h[1] == 2)
    tags = {}
    for p in range(dynamic[3], dynamic[3]+dynamic[6], 16):
        tag, value = struct.unpack_from("<QQ", b, p)
        tags.setdefault(tag, (p+8, value))

    def change(place, new):
        c = bytearray(b)
        c[place:place+len(new)] = new
        return bytes(c)

    if 0x24 in tags:
        first = position(b, tags[0x24][1])
        yield "another place in the packed table", change(first, struct.pack("<Q", struct.unpack_from("<Q", b, first)[0]+8))
        yield "a word too few in the packed table", change(tags[0x23][0], struct.pack("<Q", tags[0x23][1]-8))
    else:
        rows = [position(b, tags[7][1])+i for i in range(0, tags[8][1], 24)]
        relative = [p for p in rows if struct.unpack_from("<I", b, p+8)[0] == 8]
        p = relative[len(relative)//2]
        yield "another address in a moved word", change(p+16, struct.pack("<Q", struct.unpack_from("<Q", b, p+16)[0]+8))
        yield "another place for a moved word", change(p, struct.pack("<Q", struct.unpack_from("<Q", b, p)[0]+1))
        yield "a word that stays behind", change(p+8, struct.pack("<Q", 0))
    chosen = [p for p in range(len(b)-24) if p % 8 == 0 and struct.unpack_from("<Q", b, p+8)[0] == 37 and
              any(h[3] <= p < h[3]+h[6] and not h[2] & 3 for h in segments_of(b))][0]
    yield "another resolver", change(chosen+16, struct.pack("<Q", struct.unpack_from("<Q", b, chosen+16)[0]+16))
    yield "a segment that cannot be written", change(next(h[0] for h in segments_of(b) if h[2] & 2)+4, struct.pack("<I", 4))
    yield "no dynamic section", change(dynamic[0], struct.pack("<I", 0))


def part_pie(test, d):
    """Static programs that the kernel can put anywhere."""
    words = {}
    for name, extra in (("pie", []), ("packed", ["-Wl,-z,pack-relative-relocs"])):
        command = ["-static-pie", *extra, "first.o", "second.o"]
        made = test.accept(name, "gcc", *command, status=224, request="_start,index,pie")
        words = test.words("gcc", *command)
        paths = [path for linker, (path, _) in made.items() if linker != "lld"]
        print(run(test.main, "--command", ",".join(map(str, paths)), *words, cwd=d).stdout, end="")
        for path, _ in made.values():
            loaded(test.main, path, d)
        test.refuse_all(made, loader_faults, "_start,index,pie")


def part_gc(test, d):
    test.accept("gc", "gcc", "-static", "-Wl,--gc-sections", "first.o", "second.o", status=224, request="_start,gc")


def part_bare(test, d):
    for path, files in test.accept("bare", "gcc", "-static", "-nostdlib", "-Wl,--build-id=none", "bare.o", status=40).values():
        loaded(test.main, path, d)
        flips(test, path, files, 200, 1, 40)


def unwinding(path):
    """Copies with one fault in the search table for unwinding or in the record of `main`, which has a handler."""
    b, main = path.read_bytes(), symbols(path)["main"]
    offset, a = next((h[3], h[4]) for h in headers(b) if h[1] == 0x6474e550)
    count, = struct.unpack_from("<I", b, offset+8)
    rows = [struct.unpack_from("<ii", b, offset+12+8*i) for i in range(count)]
    i = next(i for i, row in enumerate(rows) if a+row[0] == main)
    record = position(b, a+rows[i][1])

    def change(place, new):
        c = bytearray(b)
        c[place:place+len(new)] = new
        return bytes(c)

    yield "the record of another function in the table", change(offset+16+8*i, struct.pack("<i", rows[i+1][1]))
    yield "two rows of the table swapped", change(offset+12+8*i, struct.pack("<iiii", *rows[i+1], *rows[i]))
    yield "a row too few in the table", change(offset+8, struct.pack("<I", i))
    yield "a record that starts one byte late", change(record+8, struct.pack("<i", struct.unpack_from("<i", b, record+8)[0]+1))
    yield "a record for one byte less", change(record+12, struct.pack("<I", struct.unpack_from("<I", b, record+12)[0]-1))
    yield "another handler table", change(record+17, struct.pack("<i", struct.unpack_from("<i", b, record+17)[0]+4))
    yield "another instruction for the unwinder", change(record+21, bytes([b[record+21] ^ 1]))
    yield "another shared record", change(record+4, struct.pack("<I", struct.unpack_from("<I", b, record+4)[0]+4))


def part_cxx(test, d):
    test.accept("cxx", "g++", "-static", "main.o", status=0)


def part_lld(test, d):
    """LLD's rules for archives. LLD takes a function from the first archive that has it, and GNU ld only looks behind the file that needs it."""
    (d / "asks.c").write_text("int which(void); int main(void) { return which(); }\n")
    run("gcc", "-c", "asks.c", cwd=d)
    for n in "12":
        (d / f"which{n}.c").write_text(f"int which(void) {{ return {n}; }}\n")
        run("gcc", "-c", f"which{n}.c", cwd=d)
        run("ar", "rcs", f"which{n}.a", f"which{n}.o", cwd=d)
    script = d / "bald" / "ld"
    if script.exists():
        (d / "as-lld").mkdir()
        (d / "as-lld" / "ld").write_text(script.read_text().replace("ld.bfd", "ld.lld"))
        (d / "as-lld" / "ld").chmod(0o755)
    for name, command, status in (("which", ["gcc", "-static", str(d / "which1.a"), "asks.o", str(d / "which2.a")], 1), ("cxx-lld", ["g++", "-static", "main.o"], 0),
                                  ("cxx-lld-gc", ["g++", "-static-pie", "-Wl,--gc-sections", "main.o"], 0)):
        words, others = test.words(*command, linker="ld.lld"), test.words(*command)
        for linker in ("bfd", "lld", "bald", "as-lld"):
            if not (d / linker).exists():
                continue
            path, _ = test.link(name, linker, *command)
            ahead = linker in ("lld", "as-lld")
            assert run(path, ok=False).returncode == (status if ahead or name != "which" else 2), path
            p = run(test.main, "--command", path, *words, cwd=d, ok=False)
            # In C++, GNU ld can happen to find the same files.
            assert not ahead or p.returncode == 0, p.stdout
            if name == "which":
                assert ahead or p.returncode, p.stdout
                assert (run(test.main, "--command", path, *others, cwd=d, ok=False).returncode != 0) == ahead, path
            print("  "+p.stdout.splitlines()[-1][:200])
    # LLD loads `three` first, although `two` stands before it: `one` only refers to it weakly. So the copy of `three` counts.
    copy = '.section .text.f,"axG",@progbits,f,comdat\n.weak f\nf: mov ${0}, %edi\nret\n.text\n.globl {1}\n{1}: ret\n'
    sources = {"starts": ".globl _start\n_start: call one\ncall two\ncall f\nmov $60, %eax\nsyscall\n", "one": ".weak two\n.globl one\none: call three\nret\n.quad two\n",
               "two": copy.format(2, "two"), "three": copy.format(3, "three")}
    for name, text in sources.items():
        (d / f"{name}.s").write_text(text)
        run("gcc", "-c", f"{name}.s", cwd=d)
    run("ar", "rcs", "copies.a", "one.o", "two.o", "three.o", cwd=d)
    for linker in ("lld", "as-lld"):
        if (d / linker).exists():
            run(d / linker / "ld", "copies.a", "starts.o", "-o", f"copies.{linker}", cwd=d)
            assert run(d / f"copies.{linker}", ok=False).returncode == 3, linker
            print("  "+run(test.main, "--command", f"copies.{linker}", "bald", "copies.a", "starts.o", cwd=d).stdout.splitlines()[-1])


def part_table(test, d):
    made = test.accept("table", "g++", "-static", "-Wl,--eh-frame-hdr", "main.o", status=0, request="_start,index")
    test.refuse_all(made, unwinding, "_start,index")


def random_object(rng, name, names):
    """Assembly for an object with some definitions of shared names and references to others. `mark_NAME` tells which object it is."""
    out = [f".globl mark_{name}\nmark_{name}: .long 0"]
    for n in rng.sample(names, rng.randint(1, 3)):
        kind = rng.choice(["strong", "weak", "common", "comdat", "function"])
        if kind == "common":
            out.append(f".comm {n},{rng.choice([4, 8, 64])},4")
        elif kind == "comdat":
            out.append(f'.section .text.{n},"axG",@progbits,{n},comdat\n.weak {n}\n.type {n},@function\n{n}: .long 1\n.data')
        else:
            out.append(f".{'weak' if kind == 'weak' else 'globl'} {n}\n.type {n},@{'function' if kind == 'function' else 'object'}\n{n}: .long 2")
    defined = "\n".join(out)
    for n in names:
        if f"{n}:" not in defined and f".comm {n}," not in defined and rng.random() < 0.35:
            out.append(rng.choice([".weak {0}\n.long {0}", ".long {0}", ".long {0}"]).format(n))
    return ".data\n" + "\n".join(out) + "\n"


def chosen(test, d, *words):
    """The objects that the Lean linker selects, by the places of their marks in the output. If nothing defines the name behind `--defsym`, there is none."""
    p = run(test.directory / "lean" / "ld", *words, "--unresolved-symbols=ignore-all", "-z", "muldefs", "-o", "chosen", cwd=d, ok=False)
    if p.returncode:
        assert "--defsym" in p.stderr and "no object defines" in p.stderr, (words, p.stderr)
        return None
    marks = re.findall(r"^(\w+) \w mark_(\w+)$", run("nm", "chosen", cwd=d).stdout, re.M)
    return [name for _, name in sorted(marks)]


def lazy_cases(test, d):
    """Compare actual static links, without permitting duplicates or unresolved names."""
    files = {
        "root": ".globl _start\n_start: .quad a, b, a\n.weak optional\n.quad optional",
        "first": ".globl a\na: .quad c",
        "other": ".globl a\na: .quad 0",
        "second": ".globl b\nb: .quad 0",
        "nested": ".globl c\nc: .quad a",
        "weak": ".globl optional\noptional: .quad 0",
        "late": ".globl _start\n_start: .quad b",
        "clash": ".globl a, b\na: b: .quad 0",
    }
    for name, body in files.items():
        (d / f"{name}.s").write_text(f".data\n.globl mark_{name}\nmark_{name}: .quad 1\n{body}\n")
    run("gcc", "-c", *(f"{name}.s" for name in files), cwd=d)
    run("ar", "rcs", "back.a", "second.o", "nested.o", "first.o", "other.o", "weak.o", cwd=d)
    run("ar", "rcs", "entry.a", "late.o", cwd=d)
    run("ar", "rcs", "conflict.a", "first.o", "nested.o", "clash.o", cwd=d)

    def check(words, expected, error=None):
        args = ["-static", *words]
        short = run(test.main, "--files", "ld", "--flavor", "ld.lld", *args, cwd=d)
        assert re.findall(r"mark_(\w+)", short.stdout) == expected, (words, short.stdout)
        for linker in ("lean", "lld"):
            flags = ["--flavor", "ld.lld"] if linker == "lean" else ["--trace"]
            p = run(test.directory / linker / "ld", *flags, *args, "-o", "result", cwd=d, ok=False)
            if error:
                assert p.returncode != 0 and error[linker] in p.stderr, (words, linker, p.stderr)
                continue
            assert p.returncode == 0, (words, linker, p.stderr)
            marks = re.findall(r"^([0-9a-f]+) \w mark_(\w+)$", run("nm", "result", cwd=d).stdout, re.M)
            assert [name for _, name in sorted(marks)] == expected, (words, linker, marks)
            if linker == "lld":
                assert re.findall(r"(\w+)\.o\b", p.stdout) == expected, (words, p.stdout)

    check(["--start-group", "back.a", "--end-group", "root.o"], ["root", "first", "nested", "second"])
    check(["root.o", "back.a"], ["root", "second", "first", "nested"])
    check(["back.a", "entry.a"], ["late", "second"])
    check(["-u", "b", "back.a", "entry.a"], ["second", "late"])
    check(["conflict.a", "root.o"], ["root", "first", "nested", "clash"],
          {"lean": "multiple definition", "lld": "duplicate symbol"})
    check(["root.o"], ["root"], {"lean": "undefined reference", "lld": "undefined symbol"})


def part_select(test, d):
    """Random commands load the same files in the same order as GNU ld, whose trace names them."""
    if "lean" in test.linkers and "lld" in test.linkers:
        lazy_cases(test, d)
    rng, compared, members, early, alike = random.Random(5), 0, 0, 0, 0
    names = [f"n{i}" for i in range(9)]
    # LLD 18 looks for the names of --defsym at another time than LLD 23, which Bald follows.
    newer = "lld" in test.linkers and int(re.search(r"LLD (\d+)", run(test.directory / "lld" / "ld", "--version").stdout)[1]) >= 23
    (d / "start.s").write_text(".globl _start\n_start: .long n0, n1\n")
    run("gcc", "-c", "start.s", cwd=d)
    # The entry symbol loads a member, too. A file for other tools counts for nothing.
    (d / "notes").write_text("text")
    run("ar", "rc", "start.a", "notes", "start.o", cwd=d)
    for turn in range(150):
        objects = [f"o{turn}_{i}" for i in range(9)]
        for o in objects:
            (d / f"{o}.s").write_text(random_object(rng, o, names))
        run("gcc", "-c", *(f"{o}.s" for o in objects), cwd=d)
        words, left = [rng.choice(["start.o", "start.o", "start.a"])], objects[:]
        while left:
            n = rng.randint(1, 4)
            some, left = left[:n], left[n:]
            if n == 1:
                words.append(f"{some[0]}.o")
            else:
                archive = f"a{turn}_{len(left)}.a"
                run("ar", "rcs"+"T"*(rng.random() < 0.3), archive, *(f"{o}.o" for o in some), cwd=d)
                words.append(archive)
        if rng.random() < 0.5:
            i, j = sorted(rng.sample(range(1, len(words)+1), 2))
            words = [*words[:i], "--start-group", *words[i:j], "--end-group", *words[j:]]
        if rng.random() < 0.2:
            words = ["-u", rng.choice(names), *words]
        if rng.random() < 0.2:
            words = ["-e", rng.choice(names), *words]
        # The other name counts as needed from this place on. Inside a group this has no meaning here.
        defines = rng.random() < 0.25
        if defines:
            i = words.index("--start-group") if "--start-group" in words else len(words)
            words.insert(rng.randint(2*("-u" in words)+2*("-e" in words), i), f"--defsym=y={rng.choice(names)}+4")
        p = run(test.directory / "bfd" / "ld", "-static", *words, "--trace", "--trace", "--noinhibit-exec", "-z", "muldefs", "-o", "out", cwd=d, ok=False)
        theirs = re.findall(rf"o{turn}_\d(?=\.o)", p.stdout)
        ours = re.findall(rf"mark_(o{turn}_\d)", run(test.main, "--files", "ld.bfd", *words, cwd=d).stdout)
        if ours != theirs:
            # GNU ld only searches an archive or group again if a new undefined name appeared, so it can miss the definition of a COMMON variable.
            twice = [w for word in words for w in ([word]*2 if word.endswith(".a") else [word])]
            if "--start-group" in twice:
                i, j = twice.index("--start-group"), twice.index("--end-group")
                twice = [*twice[:j+1], *twice[i:]]
            p = run(test.directory / "bfd" / "ld", "-static", *twice, "--trace", "--trace", "--noinhibit-exec", "-z", "muldefs", "-o", "out", cwd=d, ok=False)
            theirs = list(dict.fromkeys(re.findall(rf"o{turn}_\d(?=\.o)", p.stdout)))
            early += 1
        assert ours == theirs, (words, ours, theirs, p.stderr)
        if "lean" in test.linkers:
            assert (found := chosen(test, d, *words)) in (None, theirs), (words, found, theirs)
        compared, members = compared+1, members+len(theirs)
        if "lld" in test.linkers and (newer or not defines):
            more = [*words, *["--defsym", f"x={rng.choice(names)}+4"]*(newer and rng.random() < 0.2)]
            p = run(test.directory / "lld" / "ld", "-static", *more, "--trace", "--noinhibit-exec", "-z", "muldefs", "-o", "out", cwd=d, ok=False)
            theirs = re.findall(rf"o{turn}_\d(?=\.o)", p.stdout)
            ours = re.findall(rf"mark_(o{turn}_\d)", run(test.main, "--files", "ld", "--flavor", "ld.lld", *more, cwd=d).stdout)
            assert ours == theirs, (more, ours, theirs, p.stderr)
            if "lean" in test.linkers:
                assert (found := chosen(test, d, "--flavor", "ld.lld", *more)) in (None, theirs), (more, found, theirs)
        if test.agree and not defines:
            # `asked_correct` needs that the Lean linker reads the command alike. The names here can be missing, and some have two definitions.
            answer = run(test.agree, "ld.bfd", "-static", *words, "-o", "out", cwd=d, ok=False).stdout
            assert answer == "alike\n" or answer.startswith("unknown") and ("undefined reference" in answer or "multiple definition" in answer), (words, answer)
            alike += answer == "alike\n"
    assert early <= 3, early
    if "lean" in test.linkers:
        part_places(test, d, rng, names)
    print(f"  {compared} random commands select the same {members} files in the same order as GNU ld, {early} of them only if it searches an archive or group twice")
    if test.agree:
        print(f"  the Lean linker reads {alike} of them alike, and doesn't answer for the others")


def part_places(test, d, rng, names):
    """The Lean linker asks for the name behind --defsym at the option's place, also inside a group. The description leaves groups with it out.
    Without COMMON storage, because there the Lean linker can search an archive once more than GNU ld."""
    refused = 0
    for turn in range(100):
        objects = [f"p{turn}_{i}" for i in range(8)]
        for o in objects:
            text = random_object(rng, o, names)
            (d / f"{o}.s").write_text("\n".join(line for line in text.splitlines() if ".comm" not in line) + "\n")
        run("gcc", "-c", *(f"{o}.s" for o in objects), cwd=d)
        words = ["start.o"]
        for i in range(0, 8, 2):
            if rng.random() < 0.3:
                words += [f"{o}.o" for o in objects[i:i+2]]
            else:
                run("ar", "rcs", f"b{turn}_{i}.a", *(f"{o}.o" for o in objects[i:i+2]), cwd=d)
                words.append(f"b{turn}_{i}.a")
        i, j = sorted(rng.sample(range(1, len(words)+1), 2))
        words = [*words[:i], "--start-group", *words[i:j], "--end-group", *words[j:]]
        words.insert(rng.randint(i+1, j+1) if rng.random() < 0.8 else rng.randint(1, len(words)), f"--defsym=y={rng.choice(names)}+4")
        p = run(test.directory / "bfd" / "ld", "-static", *words, "--trace", "--trace", "--noinhibit-exec", "-z", "muldefs", "-o", "out", cwd=d, ok=False)
        theirs, found = re.findall(rf"p{turn}_\d(?=\.o)", p.stdout), chosen(test, d, *words)
        assert found == theirs or found is None and "undefined symbol" in p.stderr, (words, found, theirs, p.stderr)
        refused += found is None
    print(f"  with --defsym at any place, the Lean linker selects the same files as GNU ld for {100-refused} commands, and both refuse {refused}")


def within(ours, theirs):
    """LLD loads the same files in the same order, and perhaps others that nothing refers to."""
    rest = iter(theirs)
    return all(o in rest for o in ours)


def part_wrap(test, d):
    """Random commands with --wrap by LLD's rules. LLD chooses the files by the old names. The Lean linker loads the same files, but like Bald not the members that
    nothing refers to in the end. The description accepts what all of them write, so the references lead to the same places."""
    if "lld" not in test.linkers or int(re.search(r"LLD (\d+)", run(test.directory / "lld" / "ld", "--version").stdout)[1]) < 23:
        return
    rng, names = random.Random(7), ["a", "b", "c", "__wrap_a", "__real_a", "__wrap_b", "__real_b"]
    made, needs, silent, more, other = 0, 0, 0, 0, 0
    if "bald" in test.linkers:
        script = d / "bald" / "ld"
        script.write_text(script.read_text().replace("ld.bfd", "ld.lld"))
    for turn in range(200):
        objects = [f"w{turn}_{i}" for i in range(6)]
        for o in objects:
            out, own = [f".data\n.globl mark_{o}\nmark_{o}: .quad 0"], rng.sample(names, rng.choice([0, 1, 1, 2]))
            out += [f"{rng.choice(['.globl', '.globl', '.weak'])} {n}\n{n}: .quad 1" for n in own]
            for n in rng.sample(names, rng.choice([0, 1, 2, 2])):
                out.append(f".weak {n}\n.quad {n}" if n not in own and rng.random() < 0.3 else f".quad {n}")
            (d / f"{o}.s").write_text("\n".join(out) + "\n")
        (d / "begin.s").write_text(f".globl _start\n_start: mov $60, %eax\nxor %edi, %edi\nsyscall\n.data\n.weak c\n.quad a, {rng.choice(['b', '__real_a', 'c'])}\n")
        run("gcc", "-c", "begin.s", *(f"{o}.s" for o in objects), cwd=d)
        words, left = ["begin.o"], objects[:]
        while left:
            n = rng.randint(1, 3)
            some, left = left[:n], left[n:]
            if rng.random() < 0.25:
                words += [f"{o}.o" for o in some]
            else:
                run("ar", "rcs", f"w{turn}_{len(left)}.a", *(f"{o}.o" for o in some), cwd=d)
                words.append(f"w{turn}_{len(left)}.a")
        wraps = ["--wrap", "a", *["--wrap=b"]*(rng.random() < 0.4)]
        p = run(test.directory / "lld" / "ld", *wraps, *words, "--trace", "--noinhibit-exec", "-z", "muldefs", "-o", "out", cwd=d, ok=False)
        theirs = re.findall(rf"w{turn}_\d(?=\.o)", p.stdout)
        ours = re.findall(rf"mark_(w{turn}_\d)", run(test.main, "--files", "ld.lld", *wraps, *words, cwd=d).stdout)
        assert within(ours, theirs), (wraps, words, ours, theirs, p.stderr)
        if "bald" in test.linkers:
            p = run(test.directory / "bald" / "ld", *wraps, *words, "--trace", "--noinhibit-exec", "-z", "muldefs", "-o", "out", cwd=d, ok=False)
            # Bald decides a little earlier than LLD whether a name is weak, and so can load one more member.
            other += sorted(ours) != sorted(re.findall(rf"w{turn}_\d(?=\.o)", p.stdout))
        if "lean" in test.linkers:
            found = chosen(test, d, "--flavor", "ld.lld", *wraps, *words)
            assert found == ours, (wraps, words, found, ours)
        if run(test.directory / "lld" / "ld", *wraps, *words, "-o", "wrap.lld", cwd=d, ok=False).returncode:
            continue
        judge = lambda path, *options: run(test.main, "--command", path, "ld.lld", *options, *words, cwd=d, ok=False)
        if "lean" in test.linkers:
            p = run(test.directory / "lean" / "ld", "--flavor", "ld.lld", *wraps, *words, "-o", "wrap.lean", cwd=d, ok=False)
            if p.returncode:
                # LLD says nothing about a missing `__wrap_a` if a member that is loaded at the end has a weak reference to it, or about `a` if `__real_a` is weak.
                assert re.search("undefined reference to `(__wrap_)?[abc]'", p.stderr), (wraps, words, p.stderr)
                assert judge("wrap.lld", *wraps).returncode, (wraps, words)
                silent += 1
                continue
            p = judge("wrap.lean", *wraps)
            assert not p.returncode, (wraps, words, p.stdout)
        p = judge("wrap.lld", *wraps)
        if ours != theirs and p.returncode:
            more += 1
            continue
        assert not p.returncode, (wraps, words, p.stdout)
        made += 1
        # Without the option, the file is wrong if it made a difference.
        needs += judge("wrap.lld").returncode != 0
    assert made > 20 and needs > made//2 and other <= 2, (made, needs, other)
    print(f"  200 random commands with --wrap select the same files as Bald ({other} differ), and as LLD except for members that nothing refers to. {made} files of LLD are right,"
          f" of which {needs} are wrong without the option. {silent} are refused, because LLD says nothing about a missing name,"
          f" and {more} because of such a member")


def part_threads(test, d):
    """The ways of code to find thread-local variables, in a fixed program and one that can move."""
    (d / "threads.c").write_text(THREADS)
    linkers = test.linkers
    for name, options in (("pair", []), ("descriptor", ["-mtls-dialect=gnu2"]), ("large", ["-mcmodel=large"])):
        run("gcc", "-O1", "-fPIC", *options, "-c", "threads.c", "-o", f"{name}.o", cwd=d)
        # LLD doesn't link the accesses of the large model.
        test.linkers = {k: v for k, v in linkers.items() if name != "large" or k != "lld"}
        test.accept(name, "gcc", "-static", f"{name}.o", status=7)
        test.accept(f"{name}-pie", "gcc", "-static-pie", f"{name}.o", status=7, request="_start,index,pie")
    test.linkers = linkers


def part_proved(test, d):
    """The checker with a proof reads the command by itself. It accepts each program, and none with a fault."""
    if test.proved is None:
        return print("  skipped without --proved")
    for name, command, status, damage in (
            ("c", ["gcc", "-static", "first.o", "second.o"], 224, damaged), ("gc", ["gcc", "-static", "-Wl,--gc-sections", "first.o", "second.o"], 224, None),
            ("table", ["g++", "-static", "-Wl,--eh-frame-hdr", "main.o"], 0, unwinding), ("bare", ["gcc", "-static", "-nostdlib", "-Wl,--build-id=none", "bare.o"], 40, None),
            ("pie", ["gcc", "-static-pie", "first.o", "second.o"], 224, loader_faults),
            ("packed", ["gcc", "-static-pie", "-Wl,-z,pack-relative-relocs", "first.o", "second.o"], 224, loader_faults)):
        words = test.words(*command)
        if test.agree:
            assert run(test.agree, *words, cwd=d, ok=False).stdout == "alike\n", command
        for linker in test.linkers:
            # LLD takes the members of libstdc++ in another order.
            if (name, linker) == ("table", "lld"):
                continue
            path, _ = test.link(f"proved-{name}", linker, *command)
            assert run(path, ok=False).returncode == status, path
            paths = [path]
            for fault, b in damage(path) if damage else ():
                paths.append(d / f"{path.name}-{fault}")
                paths[-1].write_bytes(b)
            good, *bad = run(test.proved, ",".join(map(str, paths)), *words, cwd=d, ok=False).stdout.splitlines()
            assert good == f"correct {path}", good
            assert len(bad) == len(paths)-1 and all(line.startswith(("wrong ", "no answer ")) for line in bad), bad
            print(f"  {path.name}: correct, and none of {len(bad)} copies with a fault is")
    # The script says the same with one line and its exit status.
    script = Path(__file__).resolve().parent.parent / "scripts" / "check-linked-program.py"
    command = ["gcc", "-static", "first.o", "second.o", "-o"]
    run("gcc", *command[1:], "good", cwd=d)
    late = bytearray((d / "good").read_bytes())
    late[24:32] = struct.pack("<Q", struct.unpack_from("<Q", late, 24)[0]+4)
    (d / "late").write_bytes(late)
    for words, status, answer in (("--driver", *command, "good"), 0, "correct "), (("--driver", *command, "late"), 2, "no answer late: no places found: "), \
            (("--driver", "gcc", "-static-pie", "first.o", "second.o", "-o", "good"), 2, "no answer "), ((*test.words(*command, "good"),), 0, "correct "), (("ld.bfd", "-static", "absent.o", "-o", "good"), 2, "no answer "), (("ld", *test.words(*command, "good")[1:]), 2, "no answer "):
        p = run(script, "--checker", test.proved, *words, cwd=d, ok=False)
        assert p.returncode == status and p.stdout.startswith(answer) and p.stdout.count("\n") == 1, (words, p.returncode, p.stdout)


PARTS = {"select": part_select, "wrap": part_wrap, "c": part_c, "gc": part_gc, "old": part_old, "threads": part_threads, "pie": part_pie, "bare": part_bare, "cxx": part_cxx, "lld": part_lld, "table": part_table, "proved": part_proved}


def main():
    # That module takes its tools from this one.
    from short_program_dynamic import PARTS as dynamic
    parts = {**PARTS, **dynamic}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("main", type=Path)
    parser.add_argument("--linker", action="append", required=True, metavar="NAME=PATH")
    parser.add_argument("--proved", type=Path, help="the compiled ShortVerdictMain")
    parser.add_argument("--agree", type=Path, help="the compiled ShortAgreeMain")
    parser.add_argument("--part", action="append", choices=parts, help="run only this part")
    args = parser.parse_args()
    linkers = dict(x.split("=", 1) for x in args.linker)
    for part in args.part or parts:
        with tempfile.TemporaryDirectory() as directory:
            d = Path(directory)
            for name, text in {"first.c": FIRST, "second.c": SECOND, "main.cc": CXX, "bare.s": BARE}.items():
                (d / name).write_text(text)
            flags = ["-O1", "-fcommon", "-ffunction-sections", "-c"]
            run("gcc", *flags, "first.c", "second.c", "bare.s", cwd=d)
            run("g++", *flags, "main.cc", cwd=d)
            test = Test(args.main.resolve(), linkers, d)
            test.proved, test.agree = args.proved and args.proved.resolve(), args.agree and args.agree.resolve()
            parts[part](test, d)
            print(f"{part}: right for {', '.join(linkers)}", flush=True)


if __name__ == "__main__":
    main()
