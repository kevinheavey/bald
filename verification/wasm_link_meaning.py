#!/usr/bin/env python3
"""Check that WebAssembly links preserve their inputs, and that damage is seen.

Links small programs and ones using WASI libraries with LLD and Bald. Each
output must pass WasmLinkMeaningReplay, which gets the linker's own arguments.
Then changes single things in the outputs. Every change of meaning must fail.
"""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile

REPLAY, VALID = (Path(os.environ["LEAN_PATH"], x) for x in ("WasmLinkMeaningReplay", "WasmLinkValidMain"))
LINKERS = {"lld": Path(os.environ["LLD_DIR"], "wasm-ld"), "bald": Path(os.environ["BALD_DIR"], "wasm-ld")}
CLANG = os.environ.get("CLANG", "clang")
AR = shutil.which("llvm-ar") or "llvm-ar-18"
SYSROOT = Path("/usr/lib/wasm32-wasi")

CALLS = r"""
int g(int); int h(int);
extern int missing(int) __attribute__((weak));
extern int nothing __attribute__((weak));
int apply(int (*)(int), int);
const char *hello(void), *world(void);
int counter = 7, zero[100];
int *pointer = &counter;
static int (*const table[])(int) = {g, h};
int choose(int i, int x) { return table[i & 1](x) + *pointer + zero[i]; }
__attribute__((export_name("start"))) int f(int x) {
  if (missing) x += missing(x);
  if (&nothing) x += nothing;
  zero[x & 3] = x;
  return g(x) * 100 + h(x) + apply(g, x) + hello()[1] + world()[0] + choose(x, x);
}
"""
HELPERS = r"""
int g(int x) { return x * 3; }
int h(int x) { return x * 5; }
int apply(int (*p)(int), int x) { return p(x) - p(1); }
const char *hello(void) { return "hello world"; }
const char *world(void) { return "world"; }
int unused(int x) { return g(x) + 1; }
"""
CONSTRUCTORS = r"""
extern int log[], used; int next(int);
struct Log { Log(int x) { log[used++] = next(x); } };
__attribute__((init_priority(2000))) Log late(3);
__attribute__((init_priority(200))) Log early(1);
Log last(4);
template <class T> struct Shared { static Log log; int f(T x) { return next(x) + 1; } };
template <class T> Log Shared<T>::log(7);
extern "C" __attribute__((export_name("read"))) int read_log(int i) {
  (void)&Shared<int>::log;
  return log[i] + Shared<int>().f(i);
}
"""
CONSTRUCTORS2 = r"""
int log[16], used; int next(int x) { return x + used; }
template <class T> struct Shared { int f(T x) { return next(x) + 1; } };
struct Log { Log(int x) { log[used++] = next(x); } };
__attribute__((init_priority(1000))) Log middle(2);
extern "C" __attribute__((export_name("other"))) int other(int i) { return Shared<int>().f(i); }
"""
SECTIONS = r"""
struct entry { int id; int (*run)(int); };
int one(int x) { return x + 1; }
#define ENTRY(name, id, f) __attribute__((section("entries"), used)) struct entry name = {id, f}
ENTRY(a, 1, one);
extern struct entry __start_entries, __stop_entries;
extern unsigned char __heap_base, __data_end;
__attribute__((export_name("sum"))) int sum(int x) {
  for (struct entry *e = &__start_entries; e < &__stop_entries; e++) x += e->run(e->id);
  return x + (&__heap_base >= &__data_end);
}
"""
SECTIONS2 = r"""
struct entry { int id; int (*run)(int); };
static int two(int x) { return x + 2; }
__attribute__((section("entries"), used)) struct entry b = {2, two};
__attribute__((section("entries"), used)) struct entry c = {3, two};
int unrelated = 5;
"""
# One entry goes because nothing refers to it. Bald keeps the other for `used`,
# and wasm-ld drops it because it is local.
SECTIONS3 = r"""
struct entry { int id; int (*run)(int); };
static int three(int x) { return x + 3; }
__attribute__((section("entries"))) struct entry d = {4, three};
__attribute__((section("entries"), used)) static struct entry e = {5, three};
"""
OUTSIDE = r"""
__attribute__((import_module("host"), import_name("print"))) void print(const char *);
double later(double);
_Thread_local int here = 5; _Thread_local int there;
__attribute__((export_name("run"))) double run(double x) {
  char room[64]; room[(int)x & 63] = 1;
  print(room); print("text"); there = here++;
  return later(x) + there;
}
"""
OVERRIDE = r"""
__attribute__((weak)) int pick(int x) { return x - 1; }
__attribute__((weak)) int keep(int x) { return x * 7; }
int pull(int);
__attribute__((export_name("start"))) int start(int x) { return pick(x) + keep(x) + pull(x); }
"""
OVERRIDE2 = "int pick(int x) { return x + 1; }\n__attribute__((weak)) int keep(int x) { return x * 9; }"
MEMBER = "int deep(int); int pull(int x) { return deep(x) + 2; }"
MEMBER2 = "int deep(int x) { return x ^ 6; }"
MISMATCH = r"""
int real(void);
int also(int, int);
__attribute__((export_name("start"))) int start(int x) { return x ? real() : also(x, 1); }
"""
MISMATCH2 = "int real(int x) { return x; }\nint also(int x, int y) { return x - y; }"
WEAKMISMATCH = "__attribute__((weak)) int real(void); __attribute__((export_name(\"start\"))) int start(int x) { return real ? real() : x; }"
OWN = "__attribute__((noinline)) int answer(void) { return 6; } __attribute__((export_name(\"own\"))) int own(void) { return answer(); }"
CATCH = r"""
extern "C" int may(int);
struct Guard { int *p; Guard(int *p) : p(p) {} ~Guard() { ++*p; } };
int guards;
extern "C" __attribute__((export_name("start"))) int start(int x) {
  try { Guard g(&guards); return may(x); } catch (...) { return guards + 40; }
}
"""
THROW = r"""
extern "C" {
int may(int x) { if (x > 3) __builtin_wasm_throw(0, &x); return x; }
void *__cxa_begin_catch(void *p) { return p; }
void __cxa_end_catch() {}
int __gxx_personality_wasm0, __wasm_lpad_context[4];
int _Unwind_CallPersonality(void *) { return 0; }
}
namespace std { void terminate() noexcept { __builtin_trap(); } }
"""

APP = """
int left(int), right(int);
int entry(void) { return left(4) + right(7); }
int unused(void) { return right(3); }
"""
LIB = """
int left(int x) { return x + 3; }
int right(int x) { return x * 2; }
int spare(int x) { return x - 1; }
"""
# These two only call each other. Nothing else does in the link of `WIDE`.
CYCLE = """
int odd(int);
__attribute__((noinline)) int even(int x) { return x ? odd(x - 1) : 11; }
__attribute__((noinline)) int odd(int x) { return x ? even(x - 1) : 13; }
"""
READ = """
extern const unsigned char table[];
int consume(const unsigned char *);
int entry(void) { return consume(table); }
"""
CONSUME = "int consume(const unsigned char *p) { return p[0] + p[4]; }"
TABLE = 'const unsigned char table[] = "AbCdEfGh";'
FIXED = """
int at(const unsigned char *);
int entry(void) { return at((const unsigned char *)1024) + 9; }
"""
AT = "int at(const unsigned char *p) { return p[3]; }"

HELLO = r"""
#include <stdio.h>
#include <stdlib.h>
static int order(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
__attribute__((constructor)) static void init(void) { setvbuf(stdout, 0, _IOFBF, 512); }
__attribute__((destructor)) static void fini(void) { puts("bye"); }
int main(int argc, char **argv) {
  int v[] = {5, 3, 9, 1};
  qsort(v, 4, sizeof *v, order);
  printf("%d %d %d %d %.3f\n", v[0], v[1], v[2], v[3], argc * 1.5);
}
"""
STREAMS = r"""
#include <cstdlib>
#include <iostream>
#include <map>
#include <string>
struct Base { virtual ~Base() {} virtual int f() const = 0; };
struct Double : Base { int x; Double(int x) : x(x) {} int f() const override { return x * 2; } };
std::map<std::string, int> table{{"one", 1}, {"two", 2}};
int main() {
  for (auto &[name, n] : table) std::cout << name << "=" << Double(n).f() << std::endl;
}
extern "C" { void *__cxa_allocate_exception(size_t) { abort(); } void __cxa_throw(void *, void *, void (*)(void *)) { abort(); } }
"""
RUST = r"""
use std::collections::HashMap;
fn main() {
    let mut m = HashMap::new();
    for w in "a b a c".split(' ') { *m.entry(w).or_insert(0) += 1; }
    let mut v: Vec<_> = m.into_iter().collect();
    v.sort();
    let add: Box<dyn Fn(i32) -> i32> = Box::new(move |x| x + v.len() as i32);
    println!("{}", add(2));
}
"""

# Thread-locals with and without initial values, ordinary data, a constructor, and pointers to all.
THREADS = r"""
#define HIDDEN __attribute__((visibility("hidden")))
extern HIDDEN _Thread_local int counter;
extern HIDDEN _Thread_local char zeros[40];
_Thread_local __attribute__((aligned(64))) int wide = 9;
int table[4] = {3, 1, 4, 1};
int clear[300];
int (*volatile pick)(int);
int bump(int);
__attribute__((constructor)) static void prepare(void) { pick = bump; clear[7] = 2; }
__attribute__((export_name("start"))) int start(int x) {
  int *volatile p = &wide;
  *p += x;
  zeros[x] += 3;
  return pick(x) + *p * 10 + zeros[x] + table[x & 3] + clear[7] + ((unsigned long) p & 63);
}
"""
THREADS2 = r"""
_Thread_local int counter = 5;
_Thread_local __attribute__((aligned(8))) char zeros[40];
int calls = 1;
int bump(int x) { __atomic_fetch_add(&calls, 1, 5); return counter += x; }
"""
ATOMIC = ("-matomics", "-mbulk-memory")
# Memory that `node` can supply to a module that imports it.
OUTER = ["--shared-memory", "--import-memory", "--initial-memory=2621440", "--max-memory=3276800"]
ERRORS = []


STUBBED = """
int print(int);
__attribute__((weak)) int maybe(int);
__attribute__((import_module("mod"), import_name("outer"))) int inner(int);
__attribute__((export_name("start"))) int start(int x) { return print(x) + (maybe ? maybe(x) : 5) + inner(x); }
"""

RELATIVE_NULL = """
.globaltype __table_base, i32, immutable
.functype missing () -> ()
.weak missing
.hidden missing
.section .text.present,"",@
.type present,@function
present:
.functype present () -> ()
end_function
.section .text.result,"",@
.globl result
.type result,@function
.export_name result, result
result:
.functype result (i32) -> (i32)
global.get __table_base
i32.const missing@TBREL
i32.add
global.get __table_base
i32.const present@TBREL
i32.add
local.get 0
i32.select
end_function
"""

WRAPPED = """
int answer(void) { return 42; }
"""

WRAP = """
int answer(void);
int __real_answer(void);
int __wrap_answer(void) { return __real_answer() + 1; }
__attribute__((export_name("ask"))) int ask(void) { return answer(); }
__attribute__((export_name("where"))) int (*where(void))(void) { return answer; }
"""


def run(*args, **kwargs):
    result = subprocess.run([str(a) for a in args], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kwargs)
    if result.returncode:
        raise RuntimeError(f"{' '.join(str(a) for a in args)}\n{result.stdout}")
    return result.stdout


def compile_(work, name, source, *flags, cxx=False, target="wasm32"):
    path = work / f"{name}.{'cc' if cxx else 'c'}"
    path.write_text(source)
    out = path.with_suffix(".o")
    run(CLANG, f"--target={target}", "-c", path, "-o", out, *(["-fno-exceptions"] if cxx else []), *flags)
    return out


def verify(output, args):
    return subprocess.run([REPLAY, output, *map(str, args)], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def accept(name, linker, output, args):
    """Check a good output, and note it if the checker disagrees."""
    result = verify(output, args)
    if result.returncode:
        ERRORS.append(f"{name}: rejected {linker}'s output: {result.stdout}")
    return result


def link(work, name, args):
    """Link with both linkers and check the outputs."""
    outputs = []
    for linker, path in LINKERS.items():
        output = work / f"{name}-{linker}.wasm"
        run(path, *args, "-o", output)
        result = accept(name, linker, output, args)
        if not result.returncode:
            print(f"{name} {linker}: {result.stdout}", end="")
        outputs.append(output)
    return outputs


def leb(data, p):
    value = shift = 0
    while True:
        value |= (data[p] & 127) << shift
        shift += 7
        p += 1
        if data[p - 1] < 128:
            return value, p


def padded(value):
    return bytes([value >> 7 * i & 127 | (128 if i < 4 else 0) for i in range(5)])


def sections(data):
    p, out = 8, {}
    while p < len(data):
        size, start = leb(data, p + 1)
        out[data[p]] = (start, start + size)
        p = start + size
    return out


def bodies(data):
    """The range of each function body, without its size."""
    n, p = leb(data, sections(data)[10][0])
    out = []
    for _ in range(n):
        size, p = leb(data, p)
        out.append((p, p + size))
        p += size
    return out


def exported(data):
    n, p = leb(data, sections(data)[7][0])
    out = {}
    for _ in range(n):
        size, p = leb(data, p)
        index, q = leb(data, p + size + 1)
        out[data[p:p + size].decode()] = index
        p = q
    return out


def replaced(data, p, new):
    return data[:p] + new + data[p + len(new):]


def exchanged(data, a, b):
    """Exchange two ranges of one size."""
    return replaced(replaced(data, a[0], data[slice(*b)]), b[0], data[slice(*a)])


def operands(data, opcode):
    """The ranges of the five-byte operands of an instruction, in order."""
    return [(p + 1, p + 6) for a, b in bodies(data) for p in range(a, b - 5)
            if data[p] == opcode and all(c >= 128 for c in data[p + 1:p + 5]) and data[p + 5] < 128]


# Calls an export with a number and prints what it returns.
CALL = """
const fs = require('fs');
const module_ = new WebAssembly.Module(fs.readFileSync(process.argv[1]));
console.log(new WebAssembly.Instance(module_, {}).exports[process.argv[2]](6));
"""


def damage(work, output, args):
    """Changes to a link of CALLS and HELPERS, which has no imports."""
    data = output.read_bytes()
    code = bodies(data)
    start = exported(data)["start"]
    begin, end = code[start]
    calls = []
    p = data.find(b"\x10", begin, end)
    while p >= 0:
        value, q = leb(data, p + 1)
        if q == p + 6 and value < len(code):
            calls.append((p + 1, value))
        p = data.find(b"\x10", p + 1, end)
    by_body = {data[a:b].rstrip(b"\x0b\x01"): i for i, (a, b) in enumerate(code)}
    g = by_body[bytes.fromhex("00200041036c")]
    h = by_body[bytes.fromhex("00200041056c")]
    call = next(p for p, value in calls if value == g)
    cases = {
        "a call of the right type to the wrong function": replaced(data, call, padded(h)),
        "a changed constant in a function": replaced(data, code[g][0] + 4, b"\x04"),
        "both functions exchanged": replaced(replaced(data, code[g][0] + 4, b"\x05"), code[h][0] + 4, b"\x03"),
    }
    # The first still validates and runs, but gives another answer.
    wrong = work / f"{output.stem}-wrong.wasm"
    wrong.write_bytes(cases["a call of the right type to the wrong function"])
    if run("node", "-e", CALL, wrong, "start") == run("node", "-e", CALL, output, "start"):
        ERRORS.append(f"{output.name}: the wrong call makes no difference")
    # Exchange only the targets of two calls, whatever else stays the same.
    other = next(p for p, value in calls if value == h)
    cases["two calls exchanged"] = replaced(replaced(data, call, padded(h)), other, padded(g))

    damage_bits(work, output, args, cases)


def damage_bits(work, output, args, cases, free=()):
    """Changes that the checker has to refuse: `cases`, and then any single bit in the sections that
    hold the program. The first bytes of each give only sizes and counts, which the decoder needs. Bytes in `free` mean
    nothing, each given by its section and place."""
    data = output.read_bytes()
    code = bodies(data)
    names = {6: "global", 7: "export", 8: "start", 9: "element", 10: "code", 11: "data"}
    for id_, name in names.items():
        a, b = sections(data).get(id_, (0, 0))
        for p in range(a, b):
            if (name, p - a) in free:
                continue
            if id_ == 10 and data[p] == 1 and any(data[p:e].strip(b"\x01") == b"\x0b" for s, e in code if s <= p < e):
                continue  # room for later edits
            for bit in (0, 6) if id_ == 10 else (0, 1, 3, 6):
                cases[f"bit {bit} of byte {p-a} of the {name} section"] = replaced(data, p, bytes([data[p] ^ 1 << bit]))
    accepted = []

    def attempt(item):
        i, (what, changed) = item
        path = work / f"{output.stem}-damaged-{i}.wasm"
        path.write_bytes(changed)
        # The meaning is only checked for modules that are valid.
        if not verify(path, args).returncode and run(VALID, path).strip() == "valid":
            accepted.append(what)
        path.unlink()

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(attempt, enumerate(cases.items())))
    print(f"{output.name}: {len(cases)-len(accepted)} of {len(cases)} changes rejected")
    for what in accepted:
        ERRORS.append(f"{output.name}: accepted {what}")


def freestanding(work):
    c = lambda name, source, *flags, **kwargs: compile_(work, name, source, "-ffreestanding", *flags, **kwargs)
    for level in ("-O0", "-O2"):
        objects = [c(f"calls{level}", CALLS, level, "-fno-inline"), c(f"helpers{level}", HELPERS, level)]
        link(work, f"calls{level}", ["--no-entry", *objects])
        link(work, f"small{level}", ["--no-entry", *objects, "-O2", "--compress-relocations", "--strip-all"])
        link(work, f"all{level}", ["--no-entry", *objects, "--no-gc-sections", "--export-all", "--stack-first"])
        pic = [c(f"pic-calls{level}", CALLS, level, "-fPIC", "-fno-inline"), c(f"pic-helpers{level}", HELPERS, level, "-fPIC")]
        link(work, f"pic{level}", ["--no-entry", *pic])
    wide = [c("wide-calls", CALLS, "-O1", target="wasm64"), c("wide-helpers", HELPERS, "-O1", target="wasm64")]
    link(work, "wide", ["-m", "wasm64", "--no-entry", *wide])

    objects = [c("constructors", CONSTRUCTORS, "-O1", cxx=True), c("constructors2", CONSTRUCTORS2, "-O1", cxx=True)]
    link(work, "constructors", ["--no-entry", *objects])
    link(work, "constructors-exported", ["--no-entry", *reversed(objects), "--export=__wasm_call_ctors"])
    link(work, "constructors-all", ["--no-entry", *objects, "--export-all"])
    link(work, "sections", ["--no-entry", c("sections", SECTIONS, "-O1"), c("sections2", SECTIONS2, "-O1"),
                             c("sections3", SECTIONS3, "-O1")])
    for i, runs in enumerate((["-u", "__wasm_call_ctors"], ["--export-if-defined=__wasm_call_ctors"])):
        link(work, f"constructors-named{i}", ["--no-entry", *objects, *runs])
    outside = ["--no-entry", c("outside", OUTSIDE, "-O1"), "--allow-undefined", "-z", "stack-size=8192"]
    link(work, "outside", outside)
    link(work, "memory", [*outside, "--import-memory", "--export-memory=shared", "--export-table"])
    for i, name in enumerate(("low", "high")):
        link(work, f"stack{i}", ["--no-entry", c("override2", OVERRIDE2, "-O1"), f"--export=__stack_{name}"])
    for i, name in enumerate(("solo", "one,", "one,two,three")):
        link(work, f"memory{i}", ["--no-entry", c("override2", OVERRIDE2, "-O1"), f"--import-memory={name}"])
    link(work, "mismatch", ["--no-entry", c("mismatch", MISMATCH, "-O1"), c("mismatch2", MISMATCH2, "-O1")])
    link(work, "weak-mismatch", ["--no-entry", c("weak-mismatch", WEAKMISMATCH, "-O1"), c("mismatch2", MISMATCH2, "-O1")])
    link(work, "missing-export", [*outside, "--export=nothing"])

    link(work, "exceptions", ["--no-entry", c("catch", CATCH, "-O1", "-fexceptions", "-fwasm-exceptions", cxx=True),
                              c("throw", THROW, "-O1", "-fexceptions", "-fwasm-exceptions", cxx=True)])

    archive = work / "libmembers.a"
    run(AR, "rcs", archive, c("member2", MEMBER2, "-O1"), c("member", MEMBER, "-O1"),
        c("helpers", HELPERS, "-O1"))
    override = [c("override", OVERRIDE, "-O1"), c("override2", OVERRIDE2, "-O1")]
    link(work, "override", ["--no-entry", *override, "-L", work, "-lmembers"])
    link(work, "whole", ["--no-entry", *reversed(override), "--whole-archive", archive, "--no-whole-archive"])

    thin = work / "libthin.a"
    run(AR, "rcsT", thin, c("member", MEMBER, "-O1"), c("helpers", HELPERS, "-O1"))
    link(work, "thin", ["--no-entry", *override, c("member2", MEMBER2, "-O1"), thin])
    link(work, "wrap", ["--no-entry", c("wrapped", WRAPPED, "-O1"), c("wrap", WRAP, "-O1"), "--wrap=answer"])
    link(work, "wrap-missing", ["--no-entry", c("own", OWN, "-O1"), "--wrap=answer", "--allow-undefined"])
    weak = c("weak-mismatch-pic", WEAKMISMATCH, "-O1", "-fPIC")
    link(work, "weak-wrap", ["--no-entry", weak, "--wrap=real", "--allow-undefined", "--max-memory=0"])
    link(work, "weak-mismatch-pic", ["--no-entry", weak, c("mismatch2", MISMATCH2, "-O1")])

    # wasm-ld 23 gives the missing function the address of the first table entry.
    source, null, output = (work / f"relative-null.{e}" for e in ("s", "o", "wasm"))
    source.write_text(RELATIVE_NULL)
    run(CLANG, "--target=wasm32", "-c", source, "-o", null)
    args = ["--no-entry", null]
    run(LINKERS["bald"], *args, "-o", output)
    accept("relative-null", "bald", output, args)


# What a host needs to start a thread.
THREAD = ["--export=__wasm_init_tls", "--export=__wasm_call_ctors"]


def threads(work):
    """Shared memory, which one thread fills, and a block of thread-locals for each."""
    c = lambda name, source, *flags, **kwargs: compile_(work, name, source, "-O1", "-ffreestanding", "-fno-inline", *ATOMIC, *flags, **kwargs)
    objects = [c("threads", THREADS), c("threads2", THREADS2)]
    pic = [c("pic-threads", THREADS.replace("_Thread_local __attr", "HIDDEN _Thread_local __attr"), "-fPIC"), c("pic-threads2", THREADS2, "-fPIC")]
    shared = ["--no-entry", "--shared-memory"]
    link(work, "threads", [*shared, *objects])
    link(work, "threads-pic", [*shared, *pic])
    link(work, "threads-all", [*shared, *objects, "--export-all", "--no-gc-sections"])
    link(work, "threads-apart", [*shared, *objects, "--no-merge-data-segments", "--no-stack-first"])
    link(work, "threads-small", [*shared, *objects, "--strip-all", "--compress-relocations", "--max-memory=1048576"])
    link(work, "threads-outer", ["--no-entry", *OUTER, *objects, "--export=wide", "--export=__tls_base", *THREAD])
    link(work, "threads-no-locals", [*shared, c("calls", CALLS), c("helpers", HELPERS), "--export=__tls_size"])
    link(work, "threads-empty", [*shared, c("own", OWN)])
    far = [c(f"far-{o.stem}", source, target="wasm64") for o, source in zip(objects, (THREADS, THREADS2))]
    link(work, "threads-far", ["-mwasm64", "--no-entry", *OUTER, *far, "--export=wide", "--export=__tls_size", *THREAD])
    # Without the second, wasm-ld 23 has `__wasm_init_tls` run constructors before there are thread-locals.
    args, output = ["--no-entry", *OUTER, *objects, "--export=wide", THREAD[0]], work / "threads-early.wasm"
    run(LINKERS["lld"], *args, "-o", output)
    if not verify(output, args).returncode:
        ERRORS.append("accepted constructors that run before thread-locals exist")
    run(LINKERS["bald"], *args, "-o", output)
    accept("threads-early", "bald", output, args)
    # Without shared memory there is one block, at a fixed address.
    link(work, "locals", ["--no-entry", *objects, "--export=wide", "--export=__tls_base"])
    # The start function clears an imported memory where segments have no bytes.
    for i, flags in enumerate(([], ["--export-all"])):
        link(work, f"cleared{i}", ["--no-entry", *objects, "--import-memory", *flags])

    # wasm-ld 23 finds these through a global that holds an offset instead of an address.
    source = THREADS.replace("extern HIDDEN", "extern")
    for arch in ("wasm32", "wasm64"):
        files = [c(f"got{i}-{arch}", text, "-fPIC", target=f"{arch}-unknown-emscripten") for i, text in enumerate((source, THREADS2))]
        args = [f"-m{arch}", *shared, *files, "--export=__wasm_init_tls"]
        output = work / f"got-{arch}.wasm"
        run(LINKERS["bald"], *args, "-o", output)
        accept(f"threads-got {arch}", "bald", output, args)
    # All that a new thread needs is exported, and memory can hold anything at first.
    args = ["--no-entry", *OUTER, *objects, *(f"--export={x}" for x in ("wide", "__tls_size", "__tls_align", "__stack_high")), *THREAD]
    for output in link(work, "threads-damaged", args):
        damage_bits(work, output, args, {}, free=[("global", 11)])  # `__tls_base` before start-up code sets it


def random_sources(rnd, local=False):
    """Files that define a few names, some weakly or in COMDAT groups. With `local`, one is thread-local."""
    local = "_Thread_local " if local else ""
    files, names = rnd.randrange(3, 7), range(rnd.randrange(3, 8))
    strong = {n: rnd.randrange(files) for n in names if rnd.random() < 0.8}
    for i in range(files):
        lines = ["template <class T> struct C { static int v; int m(int); };",
                 "template <class T> int C<T>::v = T(5);",
                 "template <class T> __attribute__((noinline)) int C<T>::m(int x) { return v++ + x; }",
                 f'extern "C" {{ extern {local}int seen;']
        defined = {n: "" if strong.get(n) == i else "__attribute__((weak)) " for n in names
                   if strong.get(n) == i or rnd.random() < 0.3}
        lines += [f"{'__attribute__((weak)) ' if n not in defined and rnd.random() < 0.3 else ''}int s{n}(int);" for n in names]
        for n in rnd.sample(list(defined), len(defined)):
            calls = "".join(f" if (x > {k}) x += s{m}(x - 1);" for k, m in enumerate(rnd.sample(names, rnd.randrange(3))))
            calls += "".join(f" x += C<{t}>().m(x);" for t in ("int", "short") if rnd.random() < 0.3)
            lines.append(f"{defined[n]}int s{n}(int x) {{ x *= {i * 100 + n + 1};{calls} return x; }}")
        for k in range(rnd.randrange(3)):
            lines.append(f"__attribute__((constructor{rnd.choice(['', '(200)', '(300)'])})) static void c{k}() "
                         f"{{ seen = seen * 3 + {i * 10 + k}; }}")
        if i == 0:
            lines.append(f'}} {local}int seen; extern "C" {{ __attribute__((export_name("start"))) int start(int x) '
                         "{ return s0(x) + s1(x) + s2(x) + seen; }")
        yield "\n".join([*lines, "}"])


def resolution(work):
    """Random definitions, archives and constructors, to compare how
    `resolve` and the linkers choose."""
    accepted = 0
    for seed in range(60):
        rnd, shared = random.Random(seed), seed >= 40
        objects = [compile_(work, f"random{seed}-{i}", source, "-O1", "-ffreestanding", "-fno-inline", *ATOMIC[:2 * shared], cxx=True)
                   for i, source in enumerate(random_sources(rnd, shared))]
        first = objects[0]
        rnd.shuffle(objects)
        args = ["--no-entry", *["--shared-memory"][:shared]]
        while objects:
            n = rnd.randrange(1, 4)
            part, objects = objects[:n], objects[n:]
            if first in part or rnd.random() < 0.4:
                args += part
            else:
                archive = work / f"random{seed}-{len(objects)}.a"
                run(AR, "rcs", archive, *part)
                args += ["--whole-archive", archive, "--no-whole-archive"] if rnd.random() < 0.2 else [archive]
        args += rnd.choice([[], ["--no-gc-sections"], ["--export-dynamic"], ["--export=s1"], ["-u", "s2"]])
        for linker, path in LINKERS.items():
            output = work / f"random{seed}-{linker}.wasm"
            # Some have an undefined symbol, which is not the point here.
            if not subprocess.run([path, *args, "-o", output], stdout=subprocess.PIPE, stderr=subprocess.STDOUT).returncode:
                accepted += not accept(f"random {seed}", linker, output, args).returncode
    print(f"random links: {accepted} accepted")
    if accepted < 60:
        ERRORS.append("too few random links succeeded")


def relinked(work):
    """Bald's incremental links, which patch the old module."""
    calls = compile_(work, "calls", CALLS, "-O1", "-ffreestanding", "-fno-inline")
    output = work / "relinked.wasm"
    env = {**os.environ, "BALD_CACHE": str(work / "cache")}
    patched = 0
    for i in range(6):
        # A string of another length makes Bald link in full, so do that once.
        source = HELPERS.replace("x * 3", f"x * {i + 100}").replace("hello world", "hello world"[i // 3:])
        args = ["--no-entry", calls, compile_(work, "helpers", source, "-O1", "-ffreestanding")]
        if i and not verify(output, args).returncode:
            ERRORS.append(f"relink {i}: accepted the module from before the edit")
        patched += "patch-link" in run(LINKERS["bald"], "--incremental", "--stats", *args, "-o", output, env=env)
        accept(f"relink {i}", "bald", output, args)
    print(f"relinks: {patched} of 5 patched the old module")
    if not patched:
        ERRORS.append("no relink patched the old module")


def stubs(work):
    """Stub libraries, which name functions of the host as Emscripten does. A
    function that is used needs exports in return, even if only weakly used."""
    library = work / "host.so"
    library.write_text("#STUB\n# A comment\nprint: helper,other\nmaybe: third\nunused: fourth\nouter:\n")
    main = compile_(work, "main", STUBBED, "-O1")
    parts = {name: compile_(work, name, f"int {name}(void) {{ return {i}; }}", "-O1")
             for i, name in enumerate(("helper", "third", "fourth"))}
    parts["other"] = compile_(work, "other", "int deeper(void); int other(void) { return deeper(); }", "-O1")
    parts["deeper"] = compile_(work, "deeper", "int deeper(void) { return 7; }", "-O1")
    archive = work / "parts.a"
    run(AR, "rcs", archive, *parts.values())
    outputs = link(work, "stubs", ["--no-entry", library, main, archive])
    # Now another file needs the weak function, so the first one gets it too.
    parts["deeper"] = compile_(work, "deeper", "int maybe(int); int deeper(void) { return maybe(1); }", "-O1")
    strong = work / "strong.a"
    run(AR, "rcs", strong, *parts.values())
    link(work, "stubs-strong", ["--no-entry", library, main, strong])
    for output in outputs:
        if not verify(output, ["--no-entry", library, main, strong]).returncode:
            ERRORS.append("accepted a missing function where the host has one")
        if set(exported(output.read_bytes())) != {"memory", "start", "helper", "other", "third"}:
            ERRORS.append(f"{output.name}: wrong exports")


def damaged(work):
    objects = [compile_(work, "calls", CALLS, "-O1", "-ffreestanding", "-fno-inline"),
               compile_(work, "helpers", HELPERS, "-O1", "-ffreestanding")]
    args = ["--no-entry", *objects]
    for output in link(work, "damaged", args):
        damage(work, output, args)


def reject(what, work, data, args, why):
    """Check that a damaged or stale module is refused, and for the right reason."""
    with tempfile.NamedTemporaryFile(dir=work, suffix=".wasm") as file:
        file.write(data)
        file.flush()
        result = verify(file.name, args)
    if not result.returncode or why not in result.stdout:
        ERRORS.append(f"{what}: expected '{why}', got: {result.stdout}")


def variants(work, name, args, expected, functions=None):
    """Link with LLD, Bald, and Bald with room for edits. Check each
    module and what its `entry` returns, then give its linker and contents."""
    for kind, linker, options in (("lld", "lld", []), ("bald", "bald", ["--no-incremental"]),
                                  ("room", "bald", ["--incremental", "--stats"])):
        output = work / f"{name}-{kind}.wasm"
        env = {**os.environ, "BALD_CACHE": str(work / f"{name}-{kind}-cache")}
        log = run(LINKERS[linker], *options, *args, "-o", output, env=env)
        result = accept(f"{name} {kind}", linker, output, args)
        if functions is not None and not result.stdout.startswith(f"{functions} functions"):
            ERRORS.append(f"{name} {kind}: expected {functions} functions, got: {result.stdout}")
        value = run("node", "-e", CALL, output, "entry").strip()
        if value != str(expected):
            ERRORS.append(f"{name} {kind}: entry returned {value} instead of {expected}")
        yield f"{name} {kind}", output.read_bytes(), log


def calls(work):
    """Direct calls. All damaged modules here are valid."""
    c = lambda name, source, **kwargs: compile_(work, name, source, "-O2", "-ffreestanding", **kwargs)
    app, lib = c("app", APP), c("lib", LIB)
    both = "contents differ outside relocated fields"
    for i, gc in enumerate(("--gc-sections", "--no-gc-sections")):
        args = ["--no-entry", "--export=entry", gc, app, lib]
        for name, data, _ in variants(work, f"calls{i}", args, 21, 3):
            first, second = operands(data, 0x10)[:2]
            reject(f"{name}: wrong call", work, replaced(data, first[0], data[slice(*second)]), args, both)
            start, end = sections(data)[7]
            renamed = data[start:end].replace(b"entry", b"other")
            reject(f"{name}: wrong export", work, replaced(data, start, renamed), args, "export other is not what")
            if name.endswith("room"):
                # In the place of the last `nop`, this traps before the function returns.
                body = bodies(data)[exported(data)["entry"]]
                if data[body[1] - 2] != 1:
                    ERRORS.append(f"{name}: no room in a function")
                reject(f"{name}: trap in the room", work, replaced(data, body[1] - 2, b"\0"), args, both)

    # Objects with damaged relocations, which start after an index and a count.
    # Each has a type, an offset and a symbol. The last is in the unused function.
    good = app.read_bytes()
    at = good.index(b"reloc.CODE") + len("reloc.CODE")
    args = ["--no-entry", "--export=entry", app, lib]
    # The section starts with its kind, a five-byte size and the length of its name.
    start = at - len("reloc.CODE") - 7
    size, contents = leb(good, start + 1)
    for what, bad, why in (
        ("repeated", replaced(good, at + 6, good[at + 3:at + 4]), "out of order"),
        ("without a symbol", replaced(good, at + 4, b"\x7f"), "invalid target"),
        ("outside unused code", replaced(good, at + 9, b"\x7f"), "outside its contents"),
        ("missing", good[:start] + good[contents + size:], "contents differ"),
    ):
        path = work / "bad.o"
        path.write_bytes(bad)
        reject(f"relocation {what}", work, (work / "calls0-lld.wasm").read_bytes(), [*args[:2], path, lib], why)

    # Edits. The last one makes a function unused.
    args = ["--no-entry", "--export=entry", app, lib]
    stale = {}
    for i, (source, target, expected, functions) in enumerate(((LIB, "lib", 21, 3), (LIB.replace("+ 3", "+ 5"), "lib", 23, 3),
                                                               (APP.replace("left(4)", "right(4)"), "app", 22, 2))):
        c(target, source)
        for name, data, log in variants(work, "edited", args, expected, functions):
            if name in stale:
                reject(f"{name} {i}: stale", work, stale[name], args, "contents differ")
            if i == 1 and name.endswith("room") and "patch-link:" not in log:
                ERRORS.append(f"{name} {i}: not a patch: {log}")
            stale[name] = data


def indices(work):
    """Function numbers on both sides of 127, and functions that call each other."""
    c = lambda name, source: compile_(work, name, source, "-O2", "-ffreestanding")
    lib = c("lib", "".join(f"int f{i}(int x) {{ return x {'* 2' if i == 129 else '+ 1'}; }}\n" for i in range(130)) + CYCLE)
    app = c("app", "".join(f"int f{i}(int);\n" for i in range(130)) + "int entry(void) { int x = 4;"
            + "".join(f" x = f{i}(x);" for i in range(130)) + " return x; }")
    for i, gc in enumerate(("--gc-sections", "--no-gc-sections")):
        args = ["--no-entry", "--export=entry", gc, app, lib]
        for name, data, _ in variants(work, f"indices{i}", args, 266, 131):
            first, last = operands(data, 0x10)[0], operands(data, 0x10)[129]
            a, b = leb(data, first[0])[0], leb(data, last[0])[0]
            if not a < 128 <= b:
                ERRORS.append(f"{name}: functions {a} and {b} are not on both sides of 127")
            swapped = exchanged(data, first, last)
            reject(f"{name}: two calls exchanged", work, swapped, args, "contents differ")
            # With the bodies exchanged too, it is the same program.
            moved = work / f"{name}-moved.wasm"
            moved.write_bytes(exchanged(swapped, bodies(data)[a], bodies(data)[b]))
            accept(f"{name} moved", "a permuted", moved, args)
    cycle = c("cycle", "int even(int); int entry(void) { return even(3); }")
    for _ in variants(work, "cycle", ["--no-entry", "--export=entry", cycle, lib], 13, 3):
        pass


def arrays(work):
    """An address in code and the bytes there."""
    c = lambda name, source: compile_(work, name, source, "-O2", "-ffreestanding")
    app, lib, table = c("app", READ), c("lib", CONSUME), c("table", TABLE)
    for i, gc in enumerate(("--no-gc-sections", "--gc-sections")):
        args = ["--no-entry", "--export=entry", gc, app, lib, table]
        for name, data, _ in variants(work, f"arrays{i}", args, 134, 2):
            (address, end), = operands(data, 0x41)
            # The program never reads the last byte, but it could.
            last = data.index(b"AbCdEfGh\0", sections(data)[11][0]) + 8
            reject(f"{name}: wrong byte", work, replaced(data, last, b"\1"), args, "contents differ")
            reject(f"{name}: wrong address", work, replaced(data, address, bytes([data[address] + 1])), args, "contents differ")
            # The same address in four bytes, then a `nop`.
            short = replaced(data, end - 2, bytes([data[end - 2] & 127, 1]))
            reject(f"{name}: extra instruction", work, short, args, "contents differ")
        good = (work / f"arrays{i}-bald.wasm").read_bytes()
        reject("missing array", work, good, args[:-1], "undefined symbol table")
        reject("two arrays", work, good, [*args, table], "table")
        bytes_ = app.read_bytes()
        at = bytes_.index(b"reloc.CODE") + len("reloc.CODE")
        # The first relocation's offset, symbol and addend.
        for what, p, new, why in (("offset", 3, 5, "contents differ"), ("symbol", 4, 0, "invalid target"),
                                  ("addend", 5, 1, "contents differ")):
            bad = work / "bad.o"
            bad.write_bytes(replaced(bytes_, at + p, bytes([new])))
            reject(f"wrong {what} of an address", work, good, [*args[:3], bad, lib, table], why)
    args = ["--no-entry", "--export=entry", app, lib, table]
    stale = {}
    for i, (source, expected) in enumerate(((TABLE, 134), (TABLE.replace("Ab", "Fb"), 139),
                                            (TABLE.replace("Ab", "Fb").replace("Gh", "Gh" * 60), 139))):
        c("table", source)
        for name, data, log in variants(work, "edited", args, expected, 2):
            if name in stale:
                reject(f"{name} {i}: stale", work, stale[name], args, "contents differ")
            if i == 1 and name.endswith("room") and "patch-link:" not in log:
                ERRORS.append(f"{name} {i}: not a patch: {log}")
            stale[name] = data


def offsets(work):
    """The offset of a load counts up from an address, without dropping a carry. LLD writes one below zero as if it wrapped."""
    source = """int x = 7;
__attribute__((export_name("entry"))) int entry(int i) {
  int v;
  __asm__("local.get %1\\ni32.load x+OFFSET\\nlocal.set %0" : "=r"(v) : "r"(i));
  return v;
}
"""
    args = ["--no-entry"]
    link(work, "offset", [*args, compile_(work, "offset", source.replace("OFFSET", "0"), "-O1")])
    args.append(compile_(work, "below", source.replace("OFFSET", "-70000"), "-O1"))
    output = work / "below.wasm"
    run(LINKERS["lld"], *args, "-o", output)
    reject("offset below zero", work, output.read_bytes(), args, "is no unsigned address")
    result = subprocess.run([LINKERS["bald"], *args, "-o", output], text=True, capture_output=True)
    if not result.returncode or "memory relocation overflow" not in result.stderr:
        ERRORS.append(f"offset below zero: Bald says {result.stderr}")


def widths(work):
    """The host sees the type of an exported memory or address, which the
    code of these programs does not depend on."""
    c = lambda name, source, bits: compile_(work, f"{name}{bits}", source, "-O2", "-ffreestanding", target=f"wasm{bits}")
    for bits in (32, 64):
        app, lib = c("app", APP, bits), c("lib", LIB, bits)
        other = c("lib", LIB, 96 - bits)
        mixed = "can't be linked in wasm64 mode" if bits == 64 else "must specify -mwasm64"
        for i, gc in enumerate(("--gc-sections", "--no-gc-sections")):
            args = ["-m", f"wasm{bits}", "--no-entry", "--export=entry", gc]
            at = [c("fixed", FIXED, bits), c("at", AT, bits)]
            for name, data, _ in variants(work, f"fixed{bits}-{i}", [*args, *at], 9, 2):
                address = data.index(bytes([0x42 if bits == 64 else 0x41, 0x80, 8, 0x10])) + 1
                reject(f"{name}: wrong constant", work, replaced(data, address, b"\x81"), [*args, *at], "contents differ")
            # Another width is valid here, as no instruction uses an address.
            args += ["--export=__stack_pointer", "--export=__heap_base", app, lib]
            for name, data, _ in variants(work, f"widths{bits}-{i}", args, 21, 3):
                start, _ = sections(data)[5]
                reject(f"{name}: memory", work, replaced(data, start + 1, bytes([data[start + 1] ^ 4])), args,
                       "not one memory of the right width")
                reject(f"{name}: input", work, data, [*args[:-1], other], mixed)
                reject(f"{name}: option", work, data, ["-m", f"wasm{96 - bits}", *args[2:]], "wasm64")
                for export, why in (("__stack_pointer", "does not start at"), ("__heap_base", "export __heap_base is not what")):
                    # The type, mutability, instruction and value of each global.
                    p = sections(data)[6][0] + 1
                    for _ in range(exported(data)[export]):
                        p = leb(data, p + 3)[1] + 1
                    changed = replaced(data, p, bytes([data[p] ^ 1]))
                    changed = replaced(changed, p + 2, bytes([data[p + 2] ^ 3]))
                    reject(f"{name}: type of {export}", work, changed, args, why)
                if data[sections(data)[6][0] + 4] != 0x80:
                    ERRORS.append(f"{name}: unexpected stack pointer")
                p = sections(data)[6][0] + 4
                reject(f"{name}: stack", work, replaced(data, p, b"\x81"), args, "no room for a stack")


def wasi(work):
    if not SYSROOT.is_dir():
        print("skipped programs with WASI libraries")
        return
    start = [f"-L{SYSROOT}", SYSROOT / "crt1-command.o"]
    end = ["-lc", run(CLANG, "--target=wasm32-wasi", "-print-libgcc-file-name").strip()]
    hello = compile_(work, "hello", HELLO, "-O0", "-g", target="wasm32-wasi")
    link(work, "hello", [*start, hello, *end])
    link(work, "hello-small", [*start, hello, *end, "-O2", "--strip-all", "--compress-relocations"])
    streams = compile_(work, "streams", STREAMS, "-O1", "-std=c++17", cxx=True, target="wasm32-wasi")
    link(work, "streams", [*start, streams, "-lc++", "-lc++abi", *end])


def rust(work):
    libraries = Path(run("rustc", "--print", "target-libdir", "--target", "wasm32-wasip1", cwd=Path(__file__).parent).strip())
    if not libraries.is_dir():
        print("skipped Rust")
        return
    source = work / "program.rs"
    source.write_text(RUST)
    # rustc removes the objects after linking, so let it run this script.
    linker = work / "linker"
    linker.write_text(f'#!/bin/sh\nexec "{sys.executable}" "{Path(__file__).resolve()}" --linker "$@"\n')
    linker.chmod(0o755)
    print(run("rustc", "--target", "wasm32-wasip1", "-O", source, "-o", work / "program.wasm", f"-Clinker={linker}",
              "-Clinker-flavor=wasm-ld", cwd=Path(__file__).parent,
              env={**os.environ, "MEANING_LOG": str(work / "rust.log")}), end="")
    print((work / "rust.log").read_text(), end="")


def as_linker(args):
    i = args.index("-o")
    output = Path(args[i + 1])
    args = args[:i] + args[i + 2:]
    if args[:1] == ["-flavor"]:
        args = args[2:]
    for linker, path in LINKERS.items():
        run(path, *args, "-o", output)
        result = verify(output, args)
        if result.returncode:
            sys.exit(f"rust: rejected {linker}'s output: {result.stdout}")
        with open(os.environ["MEANING_LOG"], "a") as log:
            log.write(f"rust {linker}: {result.stdout}")


def main():
    if sys.argv[1:2] == ["--linker"]:
        return as_linker(sys.argv[2:])
    with tempfile.TemporaryDirectory() as root:
        parts = [freestanding, threads, resolution, relinked, stubs, damaged, calls, indices, arrays, offsets, widths, wasi, rust]
        with ThreadPoolExecutor(len(parts)) as pool:
            tasks = []
            for part in parts:
                work = Path(root, part.__name__)
                work.mkdir()
                tasks.append(pool.submit(part, work))
            for task in tasks:
                try:
                    task.result()
                except Exception as e:
                    ERRORS.append(f"{type(e).__name__}: {e}")
    if ERRORS:
        sys.exit("\n".join(ERRORS))


if __name__ == "__main__":
    main()
