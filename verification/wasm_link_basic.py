#!/usr/bin/env python3
"""Compare the Lean WebAssembly linker with LLD where the corpus of
wasm_link_programs.py does not reach: single options, random programs with
weak symbols, COMDAT groups and archives, threads, `-r`, wasm64, and debug information.

Both linkers must accept or refuse a link alike. The modules must have the same
imports, exports and memory, and their functions must return the same values.
"""

from concurrent.futures import ThreadPoolExecutor
import itertools
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

from wasm_link_meaning import (ATOMIC, CALLS, CLANG, CONSTRUCTORS, CONSTRUCTORS2, HELPERS, OUTER, OWN, THREADS, THREADS2, WRAP, WRAPPED,
                               compile_, random_sources, run)
from wasm_link_programs import tool

LLD = Path(os.environ["LLD_DIR"], "wasm-ld")
LEAN = Path(os.environ["LEAN_PATH"], "WasmLinkMain")
VALID = Path(os.environ["LEAN_PATH"], "WasmLinkValidMain")
AR, DWARFDUMP, READOBJ, OBJ2YAML, YAML2OBJ = (
    shutil.which(name) or f"{name}-18" for name in ("llvm-ar", "llvm-dwarfdump", "llvm-readobj", "obj2yaml", "yaml2obj"))
NODE = os.environ.get("NODE", "node")
ERRORS = []

# Prints what an engine can see of each module: names, limits, what the
# functions return, and memory as they leave it.
LOOK = r"""
const fs = require('fs');
for (const line of fs.readFileSync(0, 'utf8').split('\n').filter(x => x)) {
  const bytes = fs.readFileSync(line);
  const module = new WebAssembly.Module(bytes);
  const imports = WebAssembly.Module.imports(module);
  const seen = {imports: imports.map(i => `${i.kind} ${i.module}.${i.name}`).sort(),
                exports: WebAssembly.Module.exports(module).map(e => `${e.kind} ${e.name}`).sort()};
  const env = {}, log = [], wide = line.includes('wide'), shared = line.includes('threads-outer');
  const n = x => wide ? BigInt(x) : x, address = wide ? 'i64' : 'i32';
  for (const i of imports) {
    env[i.module] ??= {};
    env[i.module][i.name] = i.kind == 'function' ? x => { log.push(x); return 5; } :
      i.kind == 'memory' ? new WebAssembly.Memory({initial: n(40), maximum: n(50), address, shared}) :
      i.kind == 'table' ? new WebAssembly.Table({initial: n(100), element: 'anyfunc', address}) :
      i.kind == 'tag' ? new WebAssembly.Tag({parameters: [address]}) :
      new WebAssembly.Global({value: address, mutable: true}, n(0));
  }
  const {exports} = new WebAssembly.Instance(module, env);
  const call = f => [0, 1, 6].map(n => { try { return f(n); } catch (e) { return e.name; } });
  for (const [name, x] of Object.entries(exports).sort()) {
    if (x instanceof WebAssembly.Memory) {
      seen.memory = x.buffer.byteLength;
      let grown = 0;
      try { while (grown < 20) { x.grow(n(1)); grown++; } } catch {}
      seen.growth = grown;
    } else if (x instanceof WebAssembly.Table) seen.table = Number(x.length);
    // Addresses of data can differ, so other numbers are not compared.
  }
  if (exports.__stack_high) seen.stack = Number(exports.__stack_high.value);
  if (exports.start) seen.results = call(exports.start);
  // Another instance stands for a second thread, with its block in the last page.
  if (shared && imports.some(i => i.kind == 'memory')) {
    const other = new WebAssembly.Instance(module, env).exports;
    if (other.__wasm_init_tls) other.__wasm_init_tls(n(39 * 65536));
    const calls = [call(other.start), call(exports.start), call(other.start)];
    // How deep a recursion gets before it fails, and so what it leaves behind, varies.
    if (!calls.flat().includes('RangeError')) seen.threads = calls;
    seen.sizes = [other.__tls_size, other.__tls_align].map(x => Number(x?.value));
  }
  seen.log = log;
  console.log(JSON.stringify(seen));
}
"""


def look(paths):
    result = subprocess.run([NODE, "-e", LOOK], input="".join(f"{p}\n" for p in paths), text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr)
    return [json.loads(line) for line in result.stdout.splitlines()]


def wide(work, name, source, *flags, relocation="static", target="wasm64", **kwargs):
    """Compile for wasm64 with the pinned Rust's LLVM. Older versions of Clang call through 32-bit tables,
    and the pinned LLD then writes a module that is not valid."""
    code = compile_(work, f"{name}-wide", source, *flags, "-S", "-emit-llvm", target=target, **kwargs)
    # LLVM no longer has comparisons in constants.
    number, lines = itertools.count(), []
    for line in code.read_text().splitlines():
        while m := re.search(r"icmp (\w+) \((ptr @\w+), ptr (null|@\w+)\)", line):
            lines.append(f"  %is.{(n := next(number))} = icmp {m[1]} {m[2]}, {m[3]}")
            line = line[:m.start()] + f"%is.{n}" + line[m.end():]
        lines.append(line)
    code.write_text("\n".join(lines) + "\n")
    out = code.with_suffix(".wide.o")
    run(tool("llc"), "-filetype=obj", f"-relocation-model={relocation}", code, "-o", out)
    return out


def attempt(linker, args, output):
    result = subprocess.run([linker, *map(str, args), "-o", output], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return result.returncode == 0, result.stdout


def compare(work, name, args):
    """Link with both, and return the outputs if both succeed."""
    outputs = [work / f"{name}-{linker}.wasm" for linker in ("lld", "lean")]
    (lld, said), (lean, reply) = (attempt(path, args, o) for path, o in zip((LLD, LEAN), outputs))
    if lld != lean:
        ERRORS.append(f"{name}: LLD {'accepts' if lld else 'refuses'} {' '.join(map(str, args))}\nLLD: {said}\nLean: {reply}")
    return outputs if lld and lean else None


def same(pairs):
    """Compare the modules of many links, in one run of Node."""
    seen = look([p for _, outputs in pairs for p in outputs])
    for i, (name, _) in enumerate(pairs):
        a, b = seen[2*i:2*i+2]
        for key in a.keys() | b.keys():
            if a.get(key) != b.get(key):
                ERRORS.append(f"{name}: {key} differ\nfirst:  {a.get(key)}\nsecond: {b.get(key)}")


OUTSIDE = """
__attribute__((import_module("host"), import_name("log"))) int host_log(int);
extern int elsewhere(int);
static int buffer[30000];
int visible = 7;
__attribute__((used, section("registry"))) int entry = 3;
__attribute__((export_name("renamed"))) int original(void) { return 4; }
__attribute__((visibility("default"))) int shown = 8;
__attribute__((visibility("default"))) int also(int x) { return x + shown; }
__attribute__((export_name("start"))) int start(int x) {
  int (*volatile f)(int) = x ? host_log : also;
  buffer[x * 100] = 4;
  return f(x) + buffer[x * 100] + buffer[7] + visible;
}
"""

# Each is one set of options, tried on a program with and without imports.
OPTIONS = [
    [], ["--export-all"], ["--export-all", "--import-table"], ["--export-dynamic"], ["--export=visible"], ["--export=absent"], ["--export-if-defined=absent"],
    ["--export-if-defined=__heap_base"], ["--export-if-defined=__indirect_function_table"],
    ["--export=also", "--export-if-defined=shown"], ["--entry=start"], ["--entry=original"], ["--entry=absent"],
    ["--export=original"], ["--export-if-defined=original"], ["--export=renamed"], ["-u", "absent"],
    ["--no-gc-sections"], ["--strip-all"], ["-s", "--keep-section=name"], ["--strip-debug"], ["--compress-relocations", "-S"], ["-O2"], ["-O", "2"], ["-O"],
    ["--import-memory"], ["--import-memory=a,b"], ["--import-memory", "--export-memory"], ["--export-memory=other"],
    ["--import-table"], ["--export-table"], ["--growable-table", "--export-table"], ["--import-table", "--export-table"],
    ["--table-base=9", "--export-table"], ["--initial-memory=1048576"], ["--initial-memory=65536"], ["--initial-memory=1000"],
    ["--initial-heap=65536"], ["--initial-heap=100"], ["--max-memory=1048576"], ["--max-memory=65536"], ["--max-memory=1000"],
    ["--initial-memory=1048576", "--max-memory=655360"], ["--no-growable-memory"], ["--no-growable-memory", "--max-memory=1048576"],
    ["-z", "stack-size=1048576"], ["-z", "stack-size=100"], ["-zstack-size=16"], ["--stack-first"], ["--no-stack-first"],
    ["--global-base=4096"], ["--global-base=4096", "--no-stack-first"], ["--global-base=100000"], ["--no-merge-data-segments"],
    ["--allow-undefined"], ["--import-undefined"], ["--unresolved-symbols=report-all"], ["--features=mutable-globals"],
    ["--features=mutable-globals,sign-ext"], ["--features=atomics", "--no-check-features"], ["--extra-features=simd128"],
    ["--build-id=0x1234"], ["--build-id=0x123"], ["--build-id"], ["--build-id=none"], ["--fatal-warnings"], ["--no-such-option"],
    # `-z` takes numbers in other bases, and the other options do not.
    *[["-z", f"stack-size={n}", "--export=__stack_high"] for n in ("0200000", "0x20000", "0X20000", "0b100000000000000000", "0o200000", "0O200000", "08",
                                          "1_6", "+16", "", "0x", "18446744073709551616")],
    *[[f"--{o}={n}"] for o in ("global-base", "initial-memory", "max-memory", "initial-heap", "table-base")
      for n in ("0x20000", "0131072", "1_0", "", "18446744073709551616")],
    ["--shared-memory"], ["--gc-sections", "--no-demangle", "--threads=2"], ["--whole-archive", "--no-whole-archive"],
]


def options(work):
    c = lambda name, source: compile_(work, name, source, "-O1", "-ffreestanding", "-fno-inline")
    programs = {"plain": [c("calls", CALLS), c("helpers", HELPERS)], "outside": [c("outside", OUTSIDE)]}
    w = lambda name, source: wide(work, name, source, "-O1", "-ffreestanding", "-fno-inline")
    programs["wide"] = ["-mwasm64", w("calls", CALLS), w("helpers", HELPERS)]
    programs["wideoutside"] = ["-mwasm64", w("outside", OUTSIDE)]
    # Files and options must agree on the width.
    for name, args in (("narrow", programs["wide"][1:]), ("mixed", [*programs["wide"], programs["outside"][0]]),
                       ("widest", [*programs["wide"], "--max-memory=17179869184"]), ("wider", [*programs["wide"], "--max-memory=17179934720"])):
        compare(work, name, ["--no-entry", *args])
    jobs = [(f"{p}{i}", ["--no-entry", *objects, *flags]) for p, objects in programs.items() for i, flags in enumerate(OPTIONS)]
    jobs += [(f"r{p}{i}", ["-r", *programs[p], *flags]) for p in ("plain", "wide") for i, flags in enumerate(OPTIONS)
             if flags not in (["--unresolved-symbols=report-all"],)]
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        done = list(pool.map(lambda job: (job[0], compare(work, *job)), jobs))
    linked = [(name, outputs) for name, outputs in done if outputs]
    same([(f"{name} {' '.join(OPTIONS[int(re.sub('[a-z]*', '', name))])}", outputs) for name, outputs in linked if name[0] != "r"])
    print(f"options: {len(linked)} of {len(jobs)} links succeed with both linkers")


# The same for programs with shared memory.
SHARED = [
    [], ["--export-all"], ["--export=wide", "--export=__tls_base"], ["--export=__tls_size", "--export=__tls_align", "--export=__wasm_init_tls"],
    ["--export=__wasm_init_memory"], ["--export-if-defined=__wasm_init_memory"], ["--export-if-defined=__wasm_init_memory_flag"],
    ["--no-gc-sections"], ["--strip-all"], ["--compress-relocations", "-S"], ["--no-merge-data-segments"], ["--no-stack-first"], ["--global-base=4096"],
    ["--max-memory=1048576"], ["--max-memory=65536"], ["--no-growable-memory"], ["--initial-heap=65536"], ["--initial-memory=1048576"],
    ["--features=atomics"], ["--features=atomics,bulk-memory"], ["--no-check-features"], ["-r"], ["--export-memory=other"],
]


def older(path):
    """The object as LLVM 13 wrote it, where only the name of a segment says that it is thread-local."""
    text, out = run(OBJ2YAML, path), path.with_suffix(".old.o")
    lines, flags = [], 0
    for line in text.splitlines():
        if re.match(r" +Flags: +\[.*\bTLS\b", line):
            line, flags = re.sub(r", TLS\b|\bTLS, |\bTLS\b", "", line), flags + 1
        lines.append(line)
    # The variables and their segments both have it.
    if flags < 2 or not re.search(r"Name: +\.t(data|bss)", text):
        raise RuntimeError(f"{path} has no thread-locals")
    run(YAML2OBJ, "-", "-o", out, input="\n".join(lines) + "\n")
    return out


def threads(work):
    """Shared memory, seen from two threads."""
    c = lambda name, source, *flags: compile_(work, name, source, "-O1", "-ffreestanding", "-fno-inline", *flags)
    objects = [c("threads", THREADS, *ATOMIC), c("threads2", THREADS2, *ATOMIC)]
    programs = {"locals": objects, "plain": [c("calls", CALLS, *ATOMIC), c("helpers", HELPERS, *ATOMIC)], "empty": [c("own", OWN, *ATOMIC)],
                "single": [objects[0], c("single", THREADS2, "-mbulk-memory")]}
    jobs = [(f"threads-{p}{i}", ["--no-entry", "--shared-memory", *files, *flags]) for p, files in programs.items() for i, flags in enumerate(SHARED)]
    # Two threads need a memory that both import.
    tls = ["--export=__wasm_init_tls", "--export=__tls_size", "--export=__tls_align"]
    jobs += [(f"threads-outer{i}", ["--no-entry", *OUTER, *tls, *objects, *flags]) for i, flags in enumerate((
        [], ["--export-all"], ["--no-merge-data-segments"], ["--no-stack-first"], ["--strip-all", "--compress-relocations"], ["--export-memory"]))]
    # Objects without flags for thread-locals link alike, also with others.
    old = [older(path) for path in objects]
    jobs += [(f"threads-outer-old{i}", ["--no-entry", *OUTER, *tls, *files, *flags]) for i, (files, flags) in enumerate((
        (old, []), (old, ["--export-all"]), ([old[0], objects[1]], []), ([objects[0], old[1]], ["--no-merge-data-segments"])))]
    # Such an export must not change, or be left out, if the inputs do not allow mutable globals.
    jobs += [(f"threads-fixed{i}", ["--no-entry", "--shared-memory", "--export-all", "--features=atomics,bulk-memory", "--no-check-features", *files, *flags])
             for i, (files, flags) in enumerate(((old, []), (objects, []), (objects, ["--extra-features=mutable-globals"])))]
    pic = [c(f"pic{i}", source, *ATOMIC, "-fPIC") for i, source in enumerate((THREADS, THREADS2))]
    jobs.append(("threads-outer-pic", ["--no-entry", *OUTER, *tls, *pic]))
    far = ["-mwasm64", *(wide(work, f"far{i}", source, "-O1", "-ffreestanding", "-fno-inline", *ATOMIC) for i, source in enumerate((THREADS, THREADS2)))]
    jobs += [(f"threads-outer-wide{i}", ["--no-entry", *OUTER, *tls, *far, *flags]) for i, flags in enumerate(([], ["--export-all"]))]
    jobs += [("threads-wide", ["--no-entry", "--shared-memory", *far]), ("cleared-wide", ["--no-entry", "--import-memory", *far])]
    jobs += [("shared-one", ["--no-entry", *objects]), ("shared-cleared", ["--no-entry", "--import-memory", *objects])]
    for seed in range(12):
        rnd = random.Random(2000 + seed)
        files = [compile_(work, f"threads-random{seed}-{i}", source, "-O1", "-ffreestanding", "-fno-inline", *ATOMIC, cxx=True)
                 for i, source in enumerate(random_sources(rnd, True))]
        rnd.shuffle(files)
        jobs.append((f"threads-outer-random{seed}", ["--no-entry", *OUTER, *tls, *files]))
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        done = [(name, outputs) for name, outputs in pool.map(lambda job: (job[0], compare(work, *job)), jobs) if outputs]
    same(done)
    print(f"threads: {len(done)} of {len(jobs)} links succeed with both linkers")

    # wasm-ld 23 gives a second thread the wrong address of a thread-local that it looks up in a global.
    sources = (THREADS.replace("extern HIDDEN", "extern"), THREADS2)
    flags = ("-O1", "-ffreestanding", "-fno-inline", *ATOMIC, "-fPIC")
    got = [compile_(work, f"got{i}", source, *flags, target="wasm32-unknown-emscripten") for i, source in enumerate(sources)]
    far = ["-mwasm64", *(wide(work, f"got{i}", source, *flags, relocation="pic", target="wasm64-unknown-emscripten") for i, source in enumerate(sources))]
    pairs = []
    for name, files, like in (("got", got, "pic"), ("got-wide", far, "wide0")):
        output = work / f"threads-outer-{name}.wasm"
        run(LEAN, "--no-entry", *OUTER, *tls, *files, "-o", output)
        pairs.append((f"thread-locals through globals, {name}", (work / f"threads-outer-{like}-lld.wasm", output)))
    same(pairs)


def relinks(work, name, objects, args, linkers=(LLD, LEAN)):
    """Outputs that must all be alike: LLD's, Lean's, and those of `-r` files."""
    outputs = compare(work, name, [*args, *objects])
    if not outputs:
        return []
    # Join some of the objects first, then the rest with the result.
    half, whole = work / f"{name}-half.o", work / f"{name}-whole.o"
    middle = (len(objects) + 1) // 2
    target = [a for a in args if a == "-mwasm64"]
    run(LEAN, *target, "-r", *objects[:middle], "-o", half)
    run(LEAN, *target, "-r", half, *objects[middle:], "-o", whole)
    run(VALID, half, whole)
    for i, linker in enumerate(linkers):
        outputs.append(work / f"{name}-again-{i}.wasm")
        run(linker, *args, whole, "-o", outputs[-1])
    return [(f"{name} {o.name}", (outputs[0], o)) for o in outputs[1:]]


def randoms(work):
    """Random definitions, constructors and archives."""
    def one(seed):
        rnd = random.Random(1000 + seed)
        is_wide = seed % 4 == 3
        compiler, target = (wide, ["-mwasm64"]) if is_wide else (compile_, [])
        objects = [compiler(work, f"random{seed}-{i}", source, rnd.choice(["-O0", "-O1"]), "-ffreestanding", "-fno-inline", cxx=True)
                   for i, source in enumerate(random_sources(rnd))]
        rnd.shuffle(objects)
        flags = rnd.choice([[], ["--no-gc-sections"], ["--export-dynamic"], ["--export=s1"], ["-u", "s2"]])
        pairs = relinks(work, f"random{seed}{'-wide' * is_wide}", objects, [*target, "--no-entry", *flags])
        archive = work / f"random{seed}.a"
        run(AR, "rcs", archive, *objects[1:])
        if outputs := compare(work, f"random{seed}{'-wide' * is_wide}-archive", [*target, "--no-entry", *flags, objects[0], archive]):
            pairs.append((f"random{seed} archive", outputs))
        return pairs

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        pairs = [p for found in pool.map(one, range(40)) for p in found]
    same(pairs)
    print(f"random programs: {len(pairs)} pairs of links behave alike")
    if len(pairs) < 60:
        ERRORS.append("too few random links succeeded")


def combined(work):
    """`-r` on C++ with constructors and on a program with debug information."""
    c = lambda name, source, **kwargs: compile_(work, name, source, "-O1", "-g", "-ffreestanding", "-fno-inline", **kwargs)
    objects = [c("constructors", CONSTRUCTORS, cxx=True), c("constructors2", CONSTRUCTORS2, cxx=True)]
    pairs = relinks(work, "constructors", objects, ["--no-entry"])
    # Exports leave the constructors to a program that names them.
    for i, runs in enumerate((["-u", "__wasm_call_ctors"], ["--export=__wasm_call_ctors"], ["--export-if-defined=__wasm_call_ctors"], ["--export-all"])):
        if outputs := compare(work, f"constructors-named{i}", ["--no-entry", *runs, *objects]):
            pairs.append((f"constructors {' '.join(runs)}", outputs))
    pairs += relinks(work, "wrap", [c("wrapped", WRAPPED), c("wrap", WRAP)], ["--no-entry", "--wrap=answer"])
    objects = [c("calls", CALLS), c("helpers", HELPERS)]
    pairs += relinks(work, "debug", objects, ["--no-entry"])
    same(pairs)
    # LLVM must find the same symbols in the object file as in LLD's. LLD adds
    # one for the table if an input has none, and joins those of sections.
    dumps = []
    for linker, name in ((LLD, "lld.o"), (LEAN, "lean.o")):
        run(linker, "-r", *objects, "-o", work / name)
        text = run(READOBJ, "--symbols", work / name)
        dumps.append(sorted(x for x in re.findall(r"Name: (\S+)\n\s*Type: (\S+)", text) if x[1] not in ("SECTION", "TABLE")))
    if not dumps[0] or dumps[0] != dumps[1]:
        ERRORS.append(f"-r: symbols differ\n{dumps[0]}\n{dumps[1]}")
    # Functions have the same places, but LLD merges strings, which moves data.
    modules = [work / f"debug-{x}.wasm" for x in ("lld", "lean", "again-0", "again-1")]
    for path in (*modules, work / "lean.o"):
        run(DWARFDUMP, "--verify", path)
    for part in ("info", "line"):
        lld, lean, again_lld, again_lean = (run(DWARFDUMP, f"--debug-{part}", path).split("\n", 1)[1] for path in modules)
        placed = [re.sub(r"DW_OP_addr \w+", "", x) for x in (lld, lean)]
        if "calls.c" not in lld or again_lld != lld or again_lean != lean or placed[0] != placed[1]:
            ERRORS.append(f"debug {part} differs")
    print(f"-r: {len(pairs)} pairs of links behave alike")


def type_indices(work):
    """Blocks with parameters name their types. LLD writes a compressed index from 64 as
    an unsigned number there, which engines read as a negative one."""
    kinds = [k for n in range(1, 7) for k in itertools.product(("i32", "i64"), repeat=n)][:100]
    body = "".join("".join(f"  {k}.const 0\n" for k in ks) + f"  block ({', '.join(ks)}) -> (i32)\n" + "  drop\n" * len(ks)
                   + f"  i32.const {i}\n  end_block\n  local.get 0\n  i32.add\n  local.set 0\n" for i, ks in enumerate(kinds))
    source = f".globl sum\n.type sum,@function\nsum:\n  .functype sum (i32) -> (i32)\n{body}  local.get 0\n  end_function\n"
    path = work / "blocks.s"
    path.write_text(source)
    run(CLANG, "--target=wasm32", "-mmultivalue", "-c", path, "-o", work / "blocks.o")
    outputs = [work / "plain.wasm", work / "short.wasm"]
    for output, flags in zip(outputs, ([], ["--compress-relocations", "-S"])):
        run(LEAN, "--no-entry", "--export=sum", *flags, work / "blocks.o", "-o", output)
    same([("type indices", outputs)])
    if outputs[1].stat().st_size >= outputs[0].stat().st_size - 300:
        ERRORS.append("type indices: nothing was compressed")


DTORS = """
__attribute__((import_module("host"), import_name("log"))) int host_log(int);
__attribute__((constructor)) static void loaded(void) { host_log(5); }
void __wasm_call_dtors(void) { host_log(6); }
"""


def destructors(work):
    """An archive member with libc's destructors is loaded unless something else uses the constructors."""
    c = lambda name, source: compile_(work, name, source, "-O1", "-ffreestanding")
    library = work / "libdtors.a"
    run(tool("llvm-ar"), "rcs", library, c("dtors", DTORS))
    start = '__attribute__((export_name("start"))) int start(int x) { %s return x; }'
    programs = {"plain": c("plain", start % ""), "own": c("own", "void __wasm_call_ctors(void);" + start % "__wasm_call_ctors();")}
    jobs = {"plain": ["plain"], "own": ["own"], "asked": ["plain", "--export=__wasm_call_ctors"], "undefined": ["plain", "-u", "__wasm_call_ctors"],
            "optional": ["plain", "--export-if-defined=__wasm_call_ctors"], "library": ["plain", "--export=__wasm_call_dtors"]}
    pairs = [(name, compare(work, name, ["--no-entry", "--no-gc-sections", programs[program], library, *flags]))
             for name, (program, *flags) in jobs.items()]
    same([pair for pair in pairs if pair[1]])


def callers(work):
    """An undefined function has the type of a file that calls it, not of one that only takes its address."""
    c = lambda name, source: compile_(work, name, source, "-O1", "-ffreestanding")
    address = c("address", 'void h(void); __attribute__((export_name("get"))) void *get(void) { return h; }')
    call = c("call", 'int h(int); __attribute__((export_name("call"))) int call(int x) { return h(x)+1; }')
    pairs = [(f"order {i}", compare(work, f"callers{i}", ["--no-entry", "--allow-undefined", *objects]))
             for i, objects in enumerate([[address, call], [call, address]])]
    same([pair for pair in pairs if pair[1]])


def main():
    with tempfile.TemporaryDirectory() as root:
        parts = [options, threads, randoms, combined, type_indices, destructors, callers]
        with ThreadPoolExecutor(len(parts)) as pool:
            tasks = []
            for part in parts:
                work = Path(root, part.__name__)
                work.mkdir()
                tasks.append(pool.submit(part, work))
            for part, task in zip(parts, tasks):
                try:
                    task.result()
                except Exception as e:
                    ERRORS.append(f"{part.__name__}: {type(e).__name__}: {e}")
    if ERRORS:
        sys.exit("\n".join(ERRORS))


if __name__ == "__main__":
    main()
