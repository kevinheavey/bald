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
import signal
import struct
import subprocess
import tempfile
import threading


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
            script.write_text(f'#!/bin/sh\nexec {shlex.join([str(Path(program).absolute()), *options])} "$@"\n')
            script.chmod(0o755)

    def verify(self, paths, files, entry="_start"):
        """Whether each file is correct, with the reason if it isn't."""
        out = run(self.main, entry, ",".join(map(str, paths)), *files, ok=False).stdout.splitlines()
        assert len(out) == len(paths), out
        return ["" if line.startswith("correct ") else line for line in out]

    def link(self, name, linker, *command, traced=True):
        """Link with a compiler driver. The Lean linker has no --trace."""
        path = self.directory / f"{name}.{linker}"
        trace = ["-Wl,--trace,--trace"] if linker != "lean" else []
        p = run(command[0], f"-B{self.directory / linker}", *command[1:], *trace, "-o", path, cwd=self.directory)
        return path, selected(p.stdout+p.stderr, self.directory)

    def accept(self, name, *command, status):
        """Every linker makes a program that runs and that the description accepts."""
        def one(linker):
            path, files = self.link(name, linker, *command)
            # Bald's --trace doesn't have the order of loading, which decides between equal weak definitions.
            if linker in ("bald", "lean"):
                files = self.link(f"{name}.for-{linker}", "bfd", *command)[1]
            assert run(path, ok=False).returncode == status, path
            reason, = self.verify([path], files)
            assert not reason, reason
            return path, files
        with ThreadPoolExecutor(2) as pool:
            return dict(zip(self.linkers, pool.map(one, self.linkers)))

    def refuse(self, path, files, copies):
        """Each damaged copy is refused, for the reasons in the result. `copies` are names with contents."""
        paths = []
        for name, b in copies:
            assert b != path.read_bytes(), name
            paths.append(self.directory / f"{path.name}-{name}")
            paths[-1].write_bytes(b)
        good, *bad = self.verify([path, *paths], files)
        assert not good, good
        for p in paths:
            p.unlink()
        for (name, _), reason in zip(copies, bad):
            assert reason, f"accepted {path.name} with {name}"
        return [f"  {path.name} with {name}: {reason.split(': ', 1)[1]}" for (name, _), reason in zip(copies, bad)]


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
        with open(f"/proc/{pid}/mem", "r+b", buffering=0) as memory:
            def read(a, n):
                memory.seek(a)
                return memory.read(n)
            for row in rows:
                if row[0] == "resolver":
                    continue
                first, size, flags = map(int, row)
                assert read(first, size) == contents[at:at+size], (path, hex(first))
                assert all(access[p] == flags for p in range(first, first+size, 4096)), (path, hex(first))
                at, total = at+size, total+size
            assert at == len(contents)
            resolvers = [tuple(map(int, row[1:])) for row in rows if row[0] == "resolver"]
            if "main" in names:
                memory.seek(names["main"])
                memory.write(b"\xcc")
                ptrace(7, pid)
                status = os.waitpid(pid, 0)[1]
                assert os.WIFSTOPPED(status) and os.WSTOPSIG(status) == signal.SIGTRAP, status
                access = access_of(pid)
                for site, resolver in resolvers:
                    chosen, = struct.unpack("<Q", read(site, 8))
                    assert chosen != resolver and access[chosen//4096*4096] & 1, (path, hex(site))
                # Constants and code stay as they were, and what the header asks to protect is protected.
                for h in segments_of(b):
                    if not h[2] & 2:
                        now = bytearray(read(h[4], h[6]))
                        if h[4] <= names["main"] < h[4]+h[6]:
                            now[names["main"]-h[4]] = b[position(b, names["main"])]
                        assert now == b[h[3]:h[3]+h[6]], (path, "constants changed")
                for h in headers(b):
                    if h[1] == 0x6474e552:
                        assert all(access[p] == 4 for p in range(h[4]//4096*4096, (h[4]+h[7])//4096*4096, 4096)), (path, "protection")
        print(f"  the process of {path.name} has the {total} bytes of the model and {len(resolvers)} chosen functions")
    finally:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)


def flips(test, path, files, count, seed):
    """Change random loaded bytes. Those that the description accepts have to lie outside of every section, and are counted."""
    b = path.read_bytes()
    choices = [i for h in segments_of(b) for i in range(max(h[3], 0x40+56*len(headers(b))), h[3]+h[6])]
    picks = sorted(random.Random(seed).sample(choices, min(count, len(choices))))
    paths = []
    for i in picks:
        c = bytearray(b)
        c[i] ^= 1 << random.Random(seed+i).randrange(8)
        paths.append(test.directory / f"{path.name}-flip{i}")
        paths[-1].write_bytes(c)
    free = [i for i, reason in zip(picks, test.verify(paths, files)) if not reason]
    for p in paths:
        p.unlink()
    return picks, free


def part_c(test, d):
    # In the order of the constructors, 4 comes first and 3 last.
    made = test.accept("c", "gcc", "-static", "first.o", "second.o", status=224)
    for path, _ in made.values():
        loaded(test.main, path, d)
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        for lines in pool.map(lambda link: test.refuse(*link, list(damaged(link[0]))), made.values()):
            print("\n".join(lines))
    # The same objects in another order: other constructors and another winner.
    path, files = made["bfd"]
    a, c = (next(i for i, f in enumerate(files) if f.endswith(n)) for n in ("first.o", "second.o"))
    files[a], files[c] = files[c], files[a]
    reason, = test.verify([path], files)
    assert reason, "accepted constructors in another order"
    print("  another order of objects:", reason.split(": ", 1)[1])


def part_gc(test, d):
    test.accept("gc", "gcc", "-static", "-Wl,--gc-sections", "first.o", "second.o", status=224)


def part_bare(test, d):
    for path, files in test.accept("bare", "gcc", "-static", "-nostdlib", "-Wl,--build-id=none", "bare.o", status=40).values():
        loaded(test.main, path, d)
        picks, free = flips(test, path, files, 400, 1)
        print(f"  {path.name}: {len(picks)-len(free)} of {len(picks)} changed bytes refused, the others at {[hex(i) for i in free[:60]]}")


def part_cxx(test, d):
    test.accept("cxx", "g++", "-static", "main.o", status=0)


PARTS = {"c": part_c, "gc": part_gc, "bare": part_bare, "cxx": part_cxx}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("main", type=Path)
    parser.add_argument("--linker", action="append", required=True, metavar="NAME=PATH")
    parser.add_argument("--part", action="append", choices=PARTS, help="run only this part")
    args = parser.parse_args()
    linkers = dict(x.split("=", 1) for x in args.linker)
    for part in args.part or PARTS:
        with tempfile.TemporaryDirectory() as directory:
            d = Path(directory)
            for name, text in {"first.c": FIRST, "second.c": SECOND, "main.cc": CXX, "bare.s": BARE}.items():
                (d / name).write_text(text)
            flags = ["-O1", "-fcommon", "-ffunction-sections", "-c"]
            run("gcc", *flags, "first.c", "second.c", "bare.s", cwd=d)
            run("g++", *flags, "main.cc", cwd=d)
            PARTS[part](Test(args.main.resolve(), linkers, d), d)
            print(f"{part}: right for {', '.join(linkers)}", flush=True)


if __name__ == "__main__":
    main()
