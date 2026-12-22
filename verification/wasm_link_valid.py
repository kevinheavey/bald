"""Compare the proved WebAssembly validity check with Node.

Both judge modules linked by LLD and Bald, damaged copies of those, and the
modules that `wasm_link_valid.mjs` generates. They must always agree. Node
also knows garbage collection instructions, which the check calls unsupported.
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CHECK = Path(os.environ["LEAN_PATH"], "WasmLinkValidMain")
NODE = ["node", HERE / "wasm_link_valid.mjs"]
WORKERS = os.cpu_count() or 4
# How many damaged bytes to judge for each linked module, in all its copies.
DAMAGE = 4 << 20

C = r"""
typedef int v4 __attribute__((vector_size(16)));
__attribute__((import_module("host"), import_name("log"))) void report(double);
extern int counter;
int counter = 7;
static int table[] = {3, 1, 2};
struct pair { long long a; double b; };
int add(int a, int b) { return a + b; }
int sub(int a, int b) { return a - b; }
// Clang 18 calls through a 32-bit table in wasm64, but LLD 23 makes a 64-bit
// one, and Node refuses the result too. Bald's is valid.
#ifdef __wasm64__
#define choice(a, b) (n_calls ? sub(a, b) : add(a, b))
#define choose(n) (n_calls = (n))
volatile int n_calls;
#else
int (*volatile choice)(int, int) = add;
#define choose(n) (choice = (n) ? sub : add)
#endif
v4 lanes(v4 a, v4 b) { return a * b + (v4){1, 2, 3, 4}; }
struct pair both(long long a) { return (struct pair){a << 3, a / 7.0}; }
int walk(const char *text, unsigned count) {
    int sum = 0;
    for (unsigned i = 0; i < count; i++) {
        switch (text[i]) {
        case 'a': sum += table[i % 3]; break;
        case 'b': sum ^= counter; break;
        case 'c': case 'd': sum = choice(sum, (int)i); break;
        case 'e': report(sum * 0.5); break;
        case 'f': return sum;
        default: sum -= (int)(__builtin_sqrt(i) * 10);
        }
    }
    __builtin_memset((void *)text, 0, count);
    return sum;
}
int start(int n) {
    char room[64];
    for (int i = 0; i < 64; i++) room[i] = "abcdef"[i * n % 6];
    choose(n);
    return walk(room, 64) + (int)both(n).a + lanes((v4){n}, (v4){n})[0];
}
"""
THREADS = r"""
_Thread_local int mine = 5;
int shared_[4];
int start(int n) {
    __atomic_fetch_add(&shared_[1], n, __ATOMIC_SEQ_CST);
    int seen = 3;
    __atomic_compare_exchange_n(&shared_[2], &seen, n, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
    __builtin_wasm_memory_atomic_notify(shared_, 1);
    __atomic_thread_fence(__ATOMIC_SEQ_CST);
    return mine += seen;
}
"""
THROWS = r"""
struct Guard { ~Guard(); };
void work(int);
extern "C" int start(int n) {
    Guard outer;
    try {
        Guard inner;
        work(n);
        try { work(n + 1); } catch (int x) { return x; }
        if (n > 3) throw 5;
    } catch (long y) {
        return (int)y;
    } catch (...) {
        work(2);
        throw;
    }
    return 1;
}
"""
HELLO = r"""
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int compare(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
int main(int argc, char **argv) {
    int row[] = {5, 3, 9, argc};
    qsort(row, 4, sizeof *row, compare);
    char *copy = strdup(argv[0]);
    printf("%d %s %.3f\n", row[0], copy, sin(row[1]));
    free(copy);
    return 0;
}
"""
CXX = r"""
#include <map>
#include <string>
#include <cstdio>
int main(int argc, char **) {
    std::map<std::string, int> seen;
    seen[std::to_string(argc)] = argc;
    for (auto &[name, count] : seen) std::printf("%s %d\n", name.c_str(), count);
}
"""
RUST = r"""
use std::collections::HashMap;
fn main() {
    let mut seen = HashMap::new();
    for word in std::env::args() { *seen.entry(word).or_insert(0u64) += 1; }
    println!("{seen:?} {:?}", std::panic::catch_unwind(|| "7".parse::<f32>()));
}
"""
FREE = ["-ffreestanding", "-nostdlib", "-O2"]
OPEN = ["-Wl,--no-entry", "-Wl,--export=start", "-Wl,--allow-undefined"]
RICH = ["-msimd128", "-mbulk-memory", "-mtail-call", "-mnontrapping-fptoint", "-msign-ext", "-mmultivalue",
        "-mreference-types", "-mextended-const"]
# Name, source, its suffix and the compiler's arguments.
PROGRAMS = [
    ("plain", C, "c", ["--target=wasm32", *FREE, *OPEN]),
    ("rich", C, "c", ["--target=wasm32", *FREE, *OPEN, *RICH]),
    ("debug", C, "c", ["--target=wasm32", *FREE, *OPEN, "-O0", "-g"]),
    ("wide", C, "c", ["--target=wasm64", *FREE, *OPEN, *RICH]),
    ("pic", C, "c", ["--target=wasm32", *FREE, *OPEN, "-fPIC", "-fvisibility=default", "-Wl,--experimental-pic",
                     "-Wl,--shared"]),
    ("pie", C, "c", ["--target=wasm32", *FREE, *OPEN, "-fPIC", "-Wl,--experimental-pic", "-Wl,-pie"]),
    ("threads", THREADS, "c", ["--target=wasm32", *FREE, *OPEN, "-matomics", "-mbulk-memory",
                               "-Wl,--shared-memory", "-Wl,--max-memory=1048576"]),
    ("throws", THROWS, "cpp", ["--target=wasm32", *FREE, *OPEN, "-fwasm-exceptions"]),
    ("hello", HELLO, "c", ["--target=wasm32-wasi", "-O2", "-lm"]),
    ("cxx", CXX, "cpp", ["--target=wasm32-wasi", "-O1", "-std=c++17", "-fno-exceptions",
                          "-Wl,--allow-undefined"]),
    ("rust", RUST, "rs", ["--target=wasm32-wasip1", "-Copt-level=1"]),
]


def require(ok, reason):
    if not ok:
        raise AssertionError(reason)


def run(*args):
    p = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    require(p.returncode == 0, f"{' '.join(map(str, args))}\n{p.stdout}{p.stderr}")
    return p.stdout


def link(work, program, linker):
    name, source, suffix, args = program
    folder = Path(os.environ[f"{linker}_DIR"])
    text = work / f"{name}-{linker}.{suffix}"
    out = work / f"{name}-{linker}.wasm"
    text.write_text(source)
    if suffix == "rs":
        run("rustc", text, "-o", out, *args, f"-Clinker={folder / 'wasm-ld'}", "-Clinker-flavor=wasm-ld")
    else:
        run("clang++" if suffix == "cpp" else "clang", text, "-o", out, *args, "-fuse-ld=lld", f"-B{folder}")
    return out.name, out.read_bytes()


def leb(data, p):
    value = shift = 0
    while True:
        value |= (data[p] & 127) << shift
        p, shift = p + 1, shift + 7
        if data[p - 1] < 128:
            return value, p


def sections(data):
    """The file range of each section that an engine reads, apart from data."""
    found = []
    p = 8
    while p < len(data):
        start = p
        size, body = leb(data, p + 1)
        p = body + size
        if data[start] not in (0, 11):
            found.append((start, p))
    return found


def damage(data, seed):
    """Copies of a module, each with one or two small changes."""
    rng = random.Random(seed)
    ranges = sections(data)
    for _ in range(min(2500, max(4, DAMAGE // len(data)))):
        copy = bytearray(data)
        for _ in range(rng.choice((1, 1, 1, 2))):
            # Give a short section the same share as the code.
            start, stop = rng.choice(ranges)
            p = rng.randrange(start, stop)
            how = rng.randrange(8)
            if how < 3:
                copy[p] = rng.randrange(256)
            elif how < 5:
                copy[p] ^= 1 << rng.randrange(8)
            elif how == 5:
                copy[p] = (copy[p] + rng.choice((1, -1))) % 256
            elif how == 6:
                # Move a byte, so that the sizes still agree.
                copy.insert(rng.randrange(start, stop), copy.pop(p))
            else:
                q = rng.randrange(start, stop)
                copy[p:p + 4] = copy[q:q + 4]
        yield bytes(copy)


def batches(modules, work, name):
    """Split modules into one file for each worker, in order."""
    count = -(-len(modules) // WORKERS)
    for i in range(0, len(modules), count):
        path = work / f"{name}-{i}.batch"
        path.write_bytes(b"".join(len(m).to_bytes(4, "little") + m for m in modules[i:i + count]))
        yield path


def judge(pool, work, name, modules, node=None):
    """Compare all verdicts. Node may already have given its own."""
    files = list(batches(modules, work, name))
    ours = list(pool.map(lambda f: run(CHECK, "--batch", f).splitlines(), files))
    if node is None:
        node = [line for part in pool.map(lambda f: run(*NODE, "judge", f).splitlines(), files) for line in part]
    ours = [line for part in ours for line in part]
    require(len(ours) == len(node) == len(modules), (name, len(ours), len(node), len(modules)))
    tally = Counter()
    for i, (mine, theirs) in enumerate(zip(ours, node)):
        kind = mine.split(":")[0]
        tally[theirs, kind] += 1
        if kind != "unsupported" and kind != theirs:
            bad = Path(tempfile.gettempdir(), "wasm_link_valid.wasm")
            bad.write_bytes(modules[i])
            raise AssertionError(f"{name} {i}, saved as {bad}: Node says {theirs}, the check {mine}")
    require(tally["valid", "unsupported"] <= len(modules) // 200, (name, tally))
    return tally


def read_batch(path):
    data = path.read_bytes()
    p = 0
    while p < len(data):
        size = int.from_bytes(data[p:p + 4], "little")
        yield data[p + 4:p + 4 + size]
        p += 4 + size


def generated(pool, work, mode):
    path = work / f"{mode}.all"
    verdicts = run(*NODE, mode, path).splitlines()
    tally = judge(pool, work, mode, list(read_batch(path)), verdicts)
    require(tally["valid", "valid"] > 500 and tally["invalid", "invalid"] > 2000, (mode, tally))
    return tally


def main():
    major = int(run("node", "--version")[1:].split(".")[0])
    require(major >= 24, f"Node {major} is too old. It lacks memory64 and exception references.")
    with tempfile.TemporaryDirectory() as folder, ThreadPoolExecutor(WORKERS) as pool:
        work = Path(folder)
        jobs = [(p, linker) for p in PROGRAMS for linker in ("LLD", "BALD")]
        linked = list(pool.map(lambda job: link(work, *job), jobs))
        for (name, _), line in zip(linked, run(CHECK, *(work / name for name, _ in linked)).splitlines()):
            require(line == "valid", f"{name}: {line}")
        print("linked", *judge(pool, work, "linked", [data for _, data in linked]).items())
        damaged = [copy for name, data in linked for copy in damage(data, name)]
        tally = judge(pool, work, "damaged", damaged)
        require(tally["valid", "valid"] > 1000 and tally["invalid", "invalid"] > 1000, tally)
        print("damaged", *tally.items())
        for mode in ("modules", "probe", "random"):
            print(mode, *generated(pool, work, mode).items())


if __name__ == "__main__":
    main()
