"""Parts of short_program.py for programs with a loader and shared libraries."""

from concurrent.futures import ThreadPoolExecutor
import ctypes
import os
from pathlib import Path
import signal
import struct
import subprocess

from short_program import access_of, headers, position, ptrace, run, segments_of, symbols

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
  if (argc > 1) { dl_iterate_phdr(show, 0); stop(); }
  return 0;
}
"""


class Links:
    """The library and programs of all linkers. A program runs with the library of the same linker."""

    def __init__(self, test, d):
        self.test, self.d = test, d
        (d / "provider.c").write_text(PROVIDER)
        (d / "provider.map").write_text(SCRIPT)
        (d / "program.c").write_text(PROGRAM)

    def compile(self, name, source, *options, compiler="gcc"):
        run(compiler, "-O1", "-c", source, "-o", name, *options, cwd=self.d)

    def make(self, name, *command, each=None):
        """Link with each linker, and check the file for the words of the command. `each` gives more words for a linker."""
        def one(linker):
            path = self.d / f"{name}.{linker}"
            words = [*command, *(each(linker) if each else [])]
            run(words[0], f"-B{self.d / linker}", *words[1:], "-o", path, cwd=self.d)
            words = self.test.words(*words)
            p = run(self.test.main, "--command", path, *words, cwd=self.d, ok=False)
            assert p.returncode == 0, (path, p.stdout, p.stderr)
            return linker, (path, words)
        with ThreadPoolExecutor(4) as pool:
            return dict(pool.map(one, self.test.linkers))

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

    def program(self, name, *options, flags=(), directory="lib"):
        """A program for the library. It returns 7 if all is as it should be."""
        self.compile(f"{name}.o", "program.c", *flags)
        def each(linker):
            place = self.d / f"{directory}-{linker}"
            return [f"-L{place}", "-lprovider", f"-Wl,-rpath,{place}"]
        made = self.make(name, "gcc", *options, f"{name}.o", each=each)
        for path, _ in made.values():
            for environment in ({}, {"LD_BIND_NOW": "1"}):
                status = run(path, ok=False, env={**os.environ, **environment}).returncode
                assert status == 7, (path, environment, status)
        return made


def process(main, path, sealed_only=False, environment=None):
    """Stop a program at `stop`, and compare every word that the loader fills in, in all files, with the model."""
    b = path.read_bytes()
    stop = symbols(path)["stop"]
    reader, writer = os.pipe()
    pid = os.fork()
    if not pid:
        try:
            ptrace(0, 0)
            os.dup2(writer, 1)
            os.execve(path, [str(path), "stop"], {**os.environ, "LD_BIND_NOW": "1", **(environment or {})})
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
            rows = [[row[0] or str(path), *row[1:]] for row in rows if "vdso" not in row[0]]
            rows = [[os.path.realpath(row[0]), *row[1:]] for row in rows]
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
                        good = chosen != int(values[0]) and access.get(chosen//4096*4096, 0) & 1
                    elif kind == "descriptor":
                        # For a block at a fixed distance, the second word is the offset from the thread pointer.
                        function, offset = struct.unpack("<Qq", read(site, 16))
                        good = access.get(function//4096*4096, 0) & 1 and offset == int(values[0])
                    else:
                        raise AssertionError((path, row[0], line))
                    # The files can have changed their own data since.
                    assert good or not fixed or "ld-" in row[0] or "libc" in row[0], (path, row[0], line, read(site, 16).hex())
                    same, other = same+bool(good), other+(not good)
                assert same >= 9*other, (path, row[0], same, other)
                counts[Path(row[0]).name] = f"{same} of {same+other}"
        print(f"  the process of {path.name} has the words of the model: {', '.join(f'{v} in {k}' for k, v in counts.items())}")
    finally:
        os.close(reader)
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)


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
        for path, _ in links.program(name, *options, flags=flags).values():
            process(test.main, path)


PARTS = {"loader": part_loader}
