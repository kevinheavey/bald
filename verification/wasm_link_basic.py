#!/usr/bin/env python3
"""Compare the Lean WebAssembly linker with LLD where the corpus of
wasm_link_programs.py does not reach: single options, random programs with
weak symbols, COMDAT groups and archives, `-r`, wasm64, and debug information.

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

from wasm_link_meaning import CALLS, CONSTRUCTORS, CONSTRUCTORS2, HELPERS, WRAP, WRAPPED, compile_, random_sources, run
from wasm_link_programs import tool

LLD = Path(os.environ["LLD_DIR"], "wasm-ld")
LEAN = Path(os.environ["LEAN_PATH"], "WasmLinkMain")
VALID = Path(os.environ["LEAN_PATH"], "WasmLinkValidMain")
AR, DWARFDUMP, READOBJ = (shutil.which(name) or f"{name}-18" for name in ("llvm-ar", "llvm-dwarfdump", "llvm-readobj"))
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
  const env = {}, log = [], wide = line.includes('wide');
  const n = x => wide ? BigInt(x) : x, address = wide ? 'i64' : 'i32';
  for (const i of imports) {
    env[i.module] ??= {};
    env[i.module][i.name] = i.kind == 'function' ? x => { log.push(x); return 5; } :
      i.kind == 'memory' ? new WebAssembly.Memory({initial: n(40), maximum: n(50), address}) :
      i.kind == 'table' ? new WebAssembly.Table({initial: n(100), element: 'anyfunc', address}) :
      i.kind == 'tag' ? new WebAssembly.Tag({parameters: [address]}) :
      new WebAssembly.Global({value: address, mutable: true}, n(0));
  }
  const {exports} = new WebAssembly.Instance(module, env);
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
  if (exports.start) seen.results = [0, 1, 6].map(n => { try { return exports.start(n); } catch (e) { return e.name; } });
  seen.log = log;
  console.log(JSON.stringify(seen));
}
"""


def look(paths):
    result = subprocess.run([NODE, "-e", LOOK], input="".join(f"{p}\n" for p in paths), text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr)
    return [json.loads(line) for line in result.stdout.splitlines()]


def wide(work, name, source, *flags, relocation="static", **kwargs):
    """Compile for wasm64 with the pinned Rust's LLVM. Older versions of Clang call through 32-bit tables,
    and the pinned LLD then writes a module that is not valid."""
    code = compile_(work, f"{name}-wide", source, *flags, "-S", "-emit-llvm", target="wasm64", **kwargs)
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


def main():
    with tempfile.TemporaryDirectory() as root:
        parts = [options, randoms, combined]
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
