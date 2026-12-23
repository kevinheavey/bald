#!/usr/bin/env python3
"""Compare the Lean WebAssembly linker with LLD and Bald on modules for a
dynamic loader: shared libraries, position-independent programs, and programs at a
fixed address that use libraries.

Every linker links the same program and libraries. A small loader places
them, and they must import and export the same names and compute the same results.
`WasmLinkMeaningReplay` must accept LLD's and Bald's modules, and must refuse damage
to them that changes what they do. An argument sets how many random programs are linked.
"""

from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from wasm_link_basic import LEAN, LLD, NODE, VALID, attempt, wide
from wasm_link_meaning import AR, ERRORS, LINKERS, accept, bodies, compile_, replaced, run, sections, verify

ALL = {**LINKERS, "lean": LEAN}

# Each line of the input is a program and its libraries. Names go to the first module
# that exports them, as with an ELF loader. Prints what each module needs and what `go` returns.
LOADER = r"""
const fs = require('fs');
function facts(module) {
  const [section] = WebAssembly.Module.customSections(module, 'dylink.0');
  if (!section) throw new Error('no dylink.0');
  const b = new Uint8Array(section), info = {memory: 0, align: 0, table: 0, needed: [], weak: new Set()};
  let at = 0;
  const leb = () => { let v = 0, s = 0, x; do { x = b[at++]; v += (x & 127) * 2 ** s; s += 7; } while (x > 127); return v; };
  const text = () => { const n = leb(); at += n; return Buffer.from(b.subarray(at - n, at)).toString(); };
  while (at < b.length) {
    const kind = leb(), end = leb() + at;
    if (kind == 1) [info.memory, info.align, info.table] = [leb(), leb(), leb()];
    if (kind == 2) for (let n = leb(); n; n--) info.needed.push(text());
    if (kind == 4) for (let n = leb(); n; n--) { text(); const name = text(); if ((leb() & 3) == 1) info.weak.add(name); }
    at = end;
  }
  return info;
}
function load(paths) {
  const wide = paths[0].includes('wide'), n = x => wide ? BigInt(x) : x, value = wide ? 'i64' : 'i32';
  const memory = new WebAssembly.Memory({initial: n(64), address: value});
  const table = new WebAssembly.Table({initial: n(64), element: 'anyfunc', address: value});
  const global = (x, mutable) => new WebAssembly.Global({value, mutable}, n(x));
  const tags = {}, seen = [], loaded = [];
  let next = 1 << 20;
  new Uint8Array(memory.buffer).fill(0xa5, next);
  for (const path of paths) {
    const module = new WebAssembly.Module(fs.readFileSync(path)), info = facts(module);
    const imports = WebAssembly.Module.imports(module), exports_ = WebAssembly.Module.exports(module);
    const fixed = !imports.some(i => i.name == '__memory_base');
    const base = fixed ? 0 : Math.ceil(next / 2 ** info.align) * 2 ** info.align;
    if (!fixed) next = base + info.memory;
    const slots = fixed || !info.table ? 0 : Number(table.grow(n(info.table)));
    const env = {__memory_base: global(base, false), __table_base: global(slots, false), __stack_pointer: null, memory,
                 __indirect_function_table: table}, given = {env, 'GOT.mem': {}, 'GOT.func': {}};
    for (const {module: from, name, kind} of imports) {
      if (from != 'env') given[from][name] = global(0, true);
      else if (kind == 'function') env[name] = (...args) => find(name).item(...args);
      else if (kind == 'tag') env[name] = tags[name] ??= new WebAssembly.Tag({parameters: [value]});
      else if (!(name in env)) throw new Error(`import ${name}`);
    }
    loaded.push({module, info, base, env, given, fixed, path, exports_, imports});
    seen.push({needed: info.needed.map(x => x.replace(/-.*/, '')), weak: [...info.weak].sort(),
               imports: imports.map(i => `${i.kind} ${i.module}.${i.name}`).sort(),
               exports: exports_.map(e => `${e.kind} ${e.name}`).sort()});
  }
  const find = name => {
    for (const m of loaded) {
      const item = m.exports[name];
      if (item instanceof WebAssembly.Global) return {address: Number(item.value) + m.base};
      if (item) return {item};
    }
  };
  let stack = 1 << 20;
  const sp = global(stack, true);
  for (const m of loaded) { m.env.__stack_pointer = sp; m.exports = new WebAssembly.Instance(m.module, m.given).exports; }
  const slot = item => {
    for (let i = 0; i < table.length; i++) if (table.get(n(i)) === item) return i;
    table.set(table.grow(n(1)), item);
    return Number(table.length) - 1;
  };
  for (const m of loaded) for (const [from, kind] of [['GOT.mem', 'address'], ['GOT.func', 'item']])
    for (const [name, g] of Object.entries(m.given[from])) {
      const found = find(name);
      if (!found && !m.info.weak.has(name)) throw new Error(`missing ${name}`);
      if (found) g.value = n(kind == 'item' ? slot(found.item) : found.address);
    }
  for (const m of loaded) for (const {module: from, name, kind} of m.imports)
    if (from == 'env' && kind == 'function' && !find(name) && !m.info.weak.has(name)) throw new Error(`missing ${name}`);
  for (const m of loaded) m.exports.__wasm_apply_data_relocs?.();
  for (const m of loaded.toReversed()) m.exports.__wasm_call_ctors?.();
  const results = [0, 1, 2, 5].map(x => { try { return loaded[0].exports.go(x); } catch (e) { return `${e.name}`; } });
  return {seen, results};
}
for (const line of fs.readFileSync(0, 'utf8').split('\n').filter(x => x)) {
  let out;
  try { out = load(line.split(' ')); } catch (e) { out = {error: `${e.name}: ${e.message}`}; }
  console.log(JSON.stringify(out));
}
"""

LIBRARY = r"""
#define SHOWN __attribute__((visibility("default")))
#define HIDDEN __attribute__((visibility("hidden")))
SHOWN int shown = 5, *shown_pointer = &shown;
HIDDEN int hidden = 6, *hidden_pointer = &hidden;
static int big[20000];
extern int from_program, *program_pointer;
SHOWN extern int nothing __attribute__((weak));
SHOWN int never(int) __attribute__((weak));
int in_program(int);
SHOWN int plain(int x) { return x + shown + hidden; }
SHOWN __attribute__((weak)) int replaced(int x) { return x + 1000; }
SHOWN __attribute__((weak)) int replaced_data = 100;
static int local(int x) { return x + big[x]; }
int (*volatile functions[])(int) = {plain, local, in_program, replaced, never};
int *data[] = {&from_program, &replaced_data, &big[4], &nothing, &data_end[-1]};
SHOWN int (*library_plain(void))(int) { return plain; }
SHOWN int library(int x) {
  big[3] = x; big[4] = 9;
  int r = replaced(1) + replaced_data + shown + from_program + *program_pointer + in_program(x) + nested[1][2];
  if (&nothing) r += nothing;
  if (never) r += never(x);
  if (functions[4]) r += 7;
  if (data[3]) r += 70;
  return r * 3 + functions[x & 3](2) + *data[x % 3] + *shown_pointer * *hidden_pointer + *data[4];
}
__attribute__((constructor)) static void begin(void) { big[2] = 31; shown += 2; }
""".replace("int (*volatile functions", "extern int data_end[]; static int last = 77; extern int nested[2][3];\nint (*volatile functions", 1).replace(
    "&data_end[-1]", "&last")
LIBRARY2 = r"""
extern int shown; __attribute__((visibility("default"))) int nested[2][3] = {{1, 2, 3}, {4, 5, 6}};
__attribute__((visibility("default"))) double wide_ = 1.5;
__attribute__((visibility("default"), aligned(64))) int aligned_[3] = {1, 2, 3};
__attribute__((visibility("default"))) int second(int x) { return shown * x + aligned_[1] + ((long)&aligned_ & 63) * 1000 + (int)wide_; }
"""
PROGRAM = r"""
#define SHOWN __attribute__((visibility("default")))
extern int shown, nested[2][3];
SHOWN int from_program = 40, other = 41, *program_pointer = &other;
SHOWN int in_program(int x) { return x * 2 + from_program; }
SHOWN int replaced(int x) { return x + 2000; }
SHOWN int replaced_data = 200;
int plain(int), library(int), second(int);
int (*library_plain(void))(int);
static int *outside[] = {&shown, &nested[1][1]};
SHOWN int go(int x) {
  int (*volatile f)(int) = plain;
  return library(x) + f(x) + (f == library_plain()) * 100000 + *outside[x & 1] + second(x);
}
"""
MISSING = "int elsewhere(int); extern int else_data; int go(int x) { return elsewhere(x) + else_data; }"
# Nothing outside can supply a hidden name, so its address is null.
HIDDEN = """
extern __attribute__((visibility("hidden"), weak)) int hidden; extern __attribute__((weak)) int shown;
int *volatile data[] = {&hidden, &hidden + 1, &shown, &shown + 1};
int go(int x) { return (int)data[x & 3]; }
"""
CATCH = r"""
struct Guard { int *p; Guard(int *p) : p(p) {} ~Guard() { ++*p; } };
int guards;
extern "C" { int may(int);
int go(int x) { try { Guard g(&guards); return may(x); } catch (...) { return guards + 40; } } }
"""
THROW = r"""
extern "C" {
int may(int x) { if (x > 1) __builtin_wasm_throw(0, &x); return x; }
void *__cxa_begin_catch(void *p) { return p; }
void __cxa_end_catch() {}
int __gxx_personality_wasm0, __wasm_lpad_context[4];
int _Unwind_CallPersonality(void *) { return 0; }
}
namespace std { void terminate() noexcept { __builtin_trap(); } }
"""

PIE = ["-pie", "--experimental-pic", "--no-entry", "--export-dynamic", "--import-memory"]
# It has a stack of its own, below the libraries. Without the export, LLD makes commands of all
# exports, and `__wasm_apply_data_relocs` then runs constructors before it changes any data.
FIXED = ["-Bdynamic", "--no-entry", "--export-dynamic", "--import-memory", "--import-table", "--table-base=2",
         "--export=__wasm_call_ctors", "--unresolved-symbols=import-dynamic"]
DYNAMIC = "--unresolved-symbols=import-dynamic"
VISIBLE = "-fvisibility=default"


def pic(work, name, source, *flags, wide_=False, **kwargs):
    if wide_:
        return wide(work, name, source, "-fPIC", VISIBLE, *flags, relocation="pic", **kwargs)
    return compile_(work, name, source, "-fPIC", VISIBLE, *flags, **kwargs)


def valid(path):
    return subprocess.run([VALID, path], text=True, capture_output=True).stdout.strip() == "valid"


def build(work, name, steps, check=True):
    """Link some modules with each linker. A step is a name and its arguments, in which `@x`
    is the module that the same linker made in step `x`. The program comes last. Returns what
    to load for each linker."""
    loads = {}
    for linker, path in ALL.items():
        made = {}
        for step, args in steps:
            args = [made[a[1:]] if isinstance(a, str) and a.startswith("@") else a for a in args]
            output = work / f"{step}-{name}-{linker}.wasm"
            ok, said = attempt(path, args, output)
            if not ok:
                ERRORS.append(f"{name}, {step}: {linker} refuses {' '.join(map(str, args))}\n{said}")
                break
            made[step] = output
            if linker != "lean" and check:
                accept(f"{name}, {step}", linker, output, args)
            if linker == "lean" and not valid(output):
                ERRORS.append(f"{name}, {step}: not valid")
        else:
            loads[linker] = list(made.values())[::-1]
    return loads


def load(lines):
    result = subprocess.run([NODE, "-e", LOADER], input="".join(" ".join(map(str, x)) + "\n" for x in lines),
                            text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr)
    return [json.loads(line) for line in result.stdout.splitlines()]


def same(cases, names=True):
    """Load each program once per linker, and compare."""
    runs = [(name, linker, paths) for name, loads in cases for linker, paths in loads.items()]
    results = dict(zip([(name, linker) for name, linker, _ in runs], load([paths for *_, paths in runs])))
    for name, loads in cases:
        first = results.get((name, "lld"))
        if first is None:
            continue
        if "error" in first and not name.startswith("missing"):
            ERRORS.append(f"{name}: lld: {first['error']}")
        for linker in loads:
            found = results[name, linker]
            if found.get("results") != first.get("results") or found.get("error") != first.get("error"):
                ERRORS.append(f"{name}: {linker} gives {found.get('results')} {found.get('error')} "
                              f"and lld {first.get('results')} {first.get('error')}")
            elif names and linker == "lean" and "seen" in found:
                for i, (a, b) in enumerate(zip(found["seen"], first["seen"])):
                    for key in a:
                        # LLD imports some functions of which the module only takes the address, and a stack that nothing uses.
                        unused = {"global env.__stack_pointer", *(x.replace("global GOT.func", "function env") for x in b[key])}
                        if a[key] != b[key] and (key != "imports" or not set(b[key]) - unused <= set(a[key]) <= set(b[key])):
                            ERRORS.append(f"{name}: module {i} has other {key}\nlean: {a[key]}\nlld:  {b[key]}")
    return results


def programs(work):
    cases, damaged = [], None
    for level in ("-O0", "-O2", "wide"):
        w = level == "wide"
        flags, m = ["-O1" if w else level, "-ffreestanding", "-fno-builtin", "-fno-inline"], ["-m", "wasm64"] if w else []
        c = lambda name, source, **kwargs: pic(work, f"{name}{level}", source, *flags, wide_=w, **kwargs)
        first, second, program = c("first", LIBRARY), c("second", LIBRARY2), c("program", PROGRAM)
        fixed = (wide if w else compile_)(work, f"fixed{level}", PROGRAM.replace("static int *outside", "static int *volatile outside"),
                                          VISIBLE, "-fPIC", *flags, **({"relocation": "pic"} if w else {}))
        shared = lambda *more: [("second", [*m, "-shared", DYNAMIC, second, *more]), ("first", [*m, "-shared", DYNAMIC, first, *more])]
        libraries = ["@first", "@second"]
        add = lambda name, steps: cases.append((f"{name}{level}", build(work, f"{name}{level}", steps)))
        add("pie", [*shared(), ("program", [*m, *PIE, program, *libraries])])
        add("symbolic", [*shared("-Bsymbolic"), ("program", [*m, *PIE, "-Bsymbolic", program, *libraries])])
        add("small", [*shared("--strip-all", "--compress-relocations", "-O2"), ("program", [*m, *PIE, "-s", program, *libraries])])
        add("everything", [*shared("--no-gc-sections", "--export-all"), ("program", [*m, *PIE, "--no-gc-sections", program, *libraries])])
        add("fixed", [*shared(), ("program", [*m, *FIXED, fixed, *libraries])])
        add("table", [*shared("--import-table"), ("program", [*m, *PIE, "--import-table", program, *libraries, "--rpath=/there"])])
        add("one", [("first", [*m, "-shared", DYNAMIC, first, second]), ("program", [*m, *PIE, program, "@first"])])
        # One module has everything, so nothing is left for a loader but its place.
        add("whole", [("program", [*m, *PIE, program, first, second])])
        add("library", [*shared(), ("program", [*m, "-shared", "--no-entry", DYNAMIC, program, *libraries])])
        add("undefined", [("first", [*m, "-shared", "--allow-undefined", first, second]),
                          ("program", [*m, *PIE, "--allow-undefined", program])])
        if level == "-O2":
            damaged = [("second", [*m, "-shared", DYNAMIC, second]), ("first", [*m, "-shared", DYNAMIC, first]),
                       ("program", [*m, *PIE, program, *libraries])]
    cxx = lambda name, source: pic(work, name, source, "-O1", "-fexceptions", "-fwasm-exceptions", cxx=True)
    cases.append(("exceptions", build(work, "exceptions", [
        ("throw", ["-shared", DYNAMIC, cxx("throw", THROW)]), ("program", [*PIE, DYNAMIC, cxx("catch", CATCH), "@throw"])])))
    missing = pic(work, "missing", MISSING, "-O1")
    cases.append(("missing", build(work, "missing", [("program", ["-shared", DYNAMIC, missing])])))
    same(cases)
    print(f"programs: {len(cases)} links behave alike with {len(ALL)} linkers")
    damage(work, damaged)


def damage(work, steps):
    """Change bits of LLD's and Bald's modules. A change that the checker accepts
    must not make a difference, such as one to a number that the relocator overwrites."""
    made, commands = {}, {}
    for linker in LINKERS:
        for step, args in steps:
            args = [made[linker, a[1:]] if isinstance(a, str) and a.startswith("@") else a for a in args]
            output = made[linker, step] = work / f"{step}-damaged-{linker}.wasm"
            run(ALL[linker], *args, "-o", output)
            commands[linker, step] = args
    jobs = []
    for (linker, step), output in made.items():
        data = output.read_bytes()
        bounds = sections(data)
        order = [made[linker, s] for s, _ in reversed(steps)]
        for id_, bits, every in ((6, (0, 1), 1), (7, (0, 1), 1), (8, (0, 1), 1), (9, (0, 1), 1), (10, (0, 6), 2), (11, (0, 6), 1)):
            a, b = bounds.get(id_, (0, 0))
            if id_ == 10:
                # Bald leaves room for later edits.
                skip = {p for s, e in bodies(data) for p in range(s, e) if data[p] == 1 and data[p:e].strip(b"\x01") == b"\x0b"}
            else:
                skip = set()
            # Most of the data is zeros, which the program does not look at.
            places = [p for p in range(a, b, every) if p not in skip and (id_ != 11 or data[p])]
            jobs += [((linker, step), order, output, id_, p, bit) for p in places for bit in bits]
    accepted = []

    def change(item):
        i, ((linker, step), order, output, id_, p, bit) = item
        path = work / f"damaged{i}-{step}.wasm"
        data = output.read_bytes()
        path.write_bytes(replaced(data, p, bytes([data[p] ^ 1 << bit])))
        if verify(path, commands[linker, step]).returncode:
            path.unlink()
        else:
            accepted.append((f"{output.name}, bit {bit} of byte {p} in section {id_}", [path if x == output else x for x in order], order, path))

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(change, enumerate(jobs)))
    results = load([x for _, changed, order, _ in accepted for x in (changed, order)])
    for i, (what, *_) in enumerate(accepted):
        if "CompileError" in results[2*i].get("error", ""):
            # What a module does is not the only thing to check.
            if valid(accepted[i][3]):
                ERRORS.append(f"accepted a module that is not valid: {what}")
        elif results[2*i].get("results") != results[2*i+1].get("results"):
            ERRORS.append(f"accepted a change that matters: {what}: {results[2*i].get('error', results[2*i].get('results'))}")
    print(f"damage: {len(jobs)-len(accepted)} of {len(jobs)} changes rejected, and the others make no difference")
    if len(accepted) > len(jobs) // 10:
        ERRORS.append("too many changes were accepted")


def choices(work):
    """Which definition counts, and which command lines both linkers refuse."""
    c = lambda name, source: pic(work, name, source, "-O1")
    library, weak, strong, use, maybe, wrong = (c(*x) for x in (
        ("library", "int f(int x) { return 1; } int d = 5;"), ("weak", "__attribute__((weak)) int f(int x) { return 2; }"),
        ("strong", "int f(int x) { return 3; }"), ("use", "int f(int); int go(int x) { return f(x); }"),
        ("maybe", "__attribute__((weak)) int f(int); int go(int x) { return f ? f(x) : 9; }"),
        ("wrong", "int f(void); int go(int x) { return f(); }")))
    variable = c("variable", "extern int f; int go(int x) { return f; }")
    archive = work / "libs.a"
    run(AR, "rcs", archive, strong)
    run(AR, "rcs", work / "libboth.a", strong)
    step = ("library", ["-shared", library])
    cases = []
    for i, inputs in enumerate(([use, "@library"], ["@library", use], [use, "@library", archive], [use, archive, "@library"],
                                [archive, "@library", use], ["@library", archive, use], ["@library", use, strong], ["@library", use, weak],
                                [weak, use, "@library"], [maybe, "@library"], [maybe], [maybe, "@library", archive], [maybe, archive],
                                [use, "@library", "@library"], [use, "--start-lib", "@library", "--end-lib"])):
        for kind, args in (("pie", PIE), ("fixed", FIXED), ("shared", ["-shared"])):
            cases.append((f"choice{i}-{kind}", build(work, f"choice{i}-{kind}", [step, ("program", [*args, *inputs])])))
    ok = 0
    (work / "libboth.so").write_bytes(build(work, "both", [step])["lld"][0].read_bytes())
    so = work / "libboth.so"
    for i, args in enumerate((
            ["-shared", "-pie"], ["-shared", "--global-base=1024"], ["-pie", "--table-base=2"], ["-shared", "--export-memory"],
            ["-shared", "--export-table"], ["-pie", "--no-entry", "--export-table"], ["-shared", "--initial-memory=131072"],
            ["-shared", "--initial-heap=65536", "--max-memory=655360"], ["-shared", "--no-growable-memory"], ["-shared", "-pie", "--no-pie"],
            ["-shared", "--no-entry"], ["-shared", "-e", "go"], ["-shared", "-e", "absent"], ["-shared", "--import-memory=a,b"],
            ["-shared", "--soname=name"], ["-shared", "--stack-first"], ["-shared", "-r"], ["-pie"], ["-pie", "--no-entry"],
            ["-shared", "--export=absent"], ["-shared", "--no-export-dynamic", "--export=go"], ["-shared", "--features=mutable-globals"],
            ["-shared", "--initial-memory=1000"], ["-shared", "--import-undefined"], ["--no-entry", "--export=go", DYNAMIC],
            ["--no-entry", "--export=go", "-Bdynamic", so], ["--no-entry", so], ["-Bdynamic", "--no-entry", "-Bstatic", so],
            ["-shared", so], ["-shared", "-Bstatic", so], ["-shared", f"-L{work}", "-lboth"], ["-shared", f"-L{work}", "-Bstatic", "-lboth"],
            ["--no-entry", f"-L{work}", "-lboth"], ["--no-entry", f"-L{work}", "-Bdynamic", "-lboth"], ["-pie", "--no-entry", f"-L{work}", "-lboth"])):
        for j, file in enumerate((use, maybe, strong, wrong)):
            outputs = [work / f"options{i}-{j}-{linker}.wasm" for linker in ALL]
            results = [attempt(path, [*args, file], o) for path, o in zip(ALL.values(), outputs)]
            if results[0][0] != results[2][0]:
                ERRORS.append(f"LLD {'accepts' if results[0][0] else 'refuses'} {' '.join(map(str, [*args, file]))}\n{results[0][1]}\nLean: {results[2][1]}")
            ok += results[0][0]
            # With an archive before the call of a wrong type, LLD's module is not valid.
            if results[0][0] and "-r" not in args and valid(outputs[0]):
                accept(f"options {i}", "lld", outputs[0], [*args, file])
                if results[1][0]:
                    accept(f"options {i}", "bald", outputs[1], [*args, file])
    same(cases)
    hidden = c("hidden", HIDDEN)
    for i, args in enumerate((["-shared"], PIE)):
        outputs = {linker: work / f"hidden{i}-{linker}.wasm" for linker in ALL}
        for linker, output in outputs.items():
            run(ALL[linker], *args, DYNAMIC, hidden, "-o", output)
        accept("hidden", "bald", outputs["bald"], [*args, DYNAMIC, hidden])
        # LLD 23 writes `__memory_base` instead of null.
        if not verify(outputs["lld"], [*args, DYNAMIC, hidden]).returncode:
            ERRORS.append("accepted the address of a missing hidden name that is not null")
        for found in load([[outputs["bald"]], [outputs["lean"]]]):
            if found.get("results") != [0, 4, 0, 4]:
                ERRORS.append(f"hidden: {found}")
    # The constructor traps if it runs before the relocator has stored the address.
    early = c("early", """int f(int); int (*volatile table[])(int) = {f}; int seen;
        __attribute__((constructor)) static void begin(void) { seen = table[0](0); }
        int go(int x) { return seen; }""")
    plain = [a for a in FIXED if a != "--export=__wasm_call_ctors"]
    made = build(work, "early", [step, ("program", [*plain, early, "@library"])], check=False)
    for linker, found in zip(made, load(made.values())):
        accepted = not verify(made[linker][0], [*plain, early, made[linker][1]]).returncode
        works = found.get("results") == [1, 1, 1, 1]
        # LLD 23's relocator runs constructors.
        if (accepted, works) != (linker != "lld",) * 2:
            ERRORS.append(f"early: {linker} accepted: {accepted}, {found}")
    print(f"choices: {len(cases)} programs, and {ok} links with other options")


def random_module(rnd, m, count, names, wide_):
    """The files of one module, in which functions and data have each kind of
    visibility and refer to those of all modules."""
    shown, hidden = "__attribute__((visibility(\"default\"))) ", "__attribute__((visibility(\"hidden\"))) "
    weak = "__attribute__((weak)) "
    own = {n: rnd.randrange(count) for n in names if n % 3 == m or rnd.random() < 0.3}
    # A hidden name cannot be found in another module, so it must be here.
    kinds = {n: rnd.choice(["", "", weak]) for n in own}
    private = {n: rnd.randrange(count) for n in range(3)}
    for i in range(count):
        lines = []
        for n in names:
            w = weak if own.get(n) != i and rnd.random() < 0.2 else ""
            lines.append(f"{shown}{w}int f{n}(int); extern {shown}{w}int d{n};")
        lines += [f"{hidden}int h{n}(int); extern {hidden}int e{n};" for n in private]
        targets = [f"f{n}" for n in names] + [f"h{n}" for n in private]
        data = [f"d{n}" for n in names] + [f"e{n}" for n in private]
        some, more = rnd.sample(targets, 4), rnd.sample(data, 4)
        lines.append(f"static int zeros{i}[{rnd.randrange(1, 9)}];")
        for n, k in own.items():
            if k == i:
                lines.append(f"{shown}{kinds[n]}int d{n} = {rnd.randrange(1000)};")
        lines += [f"{hidden}int e{n} = {rnd.randrange(1000)};" for n, k in private.items() if k == i]
        # LLVM 23 does not read the comparisons that an older Clang makes of constants.
        lines.append(f"typedef int F(int); static F *{'volatile ' if wide_ else rnd.choice(['', 'const '])}functions[] = {{{', '.join(some)}}};")
        lines.append(f"static int *{'volatile ' if wide_ else ''}pointers[] = {{{', '.join('&' + x for x in more)}}};")

        def body(scale):
            code = [f"x *= {rnd.randrange(2, 9)};"]
            for _ in range(rnd.randrange(1, 4)):
                t, d, k = rnd.choice(targets), rnd.choice(data), rnd.randrange(4)
                code.append(rnd.choice([
                    f"if (x > {scale} && {t}) x += {t}(x / 9);", f"if (&{d}) x += {d};", f"if (&{d}) {d} += x & 7;",
                    f"if (functions[{k}] && x > {scale}) x += functions[{k}](x / 9);", f"if (pointers[{k}]) x ^= *pointers[{k}];",
                    f"x += functions[{k}] == {t};", f"x += pointers[{k}] == &{d};", f"zeros{i}[0] += x; x = zeros{i}[0];"]))
            return " ".join([*code, "return x & 0xffff;"])

        for n, k in own.items():
            if k == i:
                lines.append(f"{shown}{kinds[n]}int f{n}(int x) {{ {body(3)} }}")
        lines += [f"{hidden}int h{n}(int x) {{ {body(3)} }}" for n, k in private.items() if k == i]
        if rnd.random() < 0.5:
            lines.append(f"__attribute__((constructor)) static void start(void) {{ zeros{i}[0] += {rnd.choice(data[-3:])}; }}")
        if i == 0 and m == 0:
            lines.append(f"{shown}int go(int x) {{ " + " ".join(f"if (&d{n}) x = x * 5 + f{n}(x & 1023) + d{n};" for n in names) + " return x; }")
        yield "\n".join(lines)


def randoms(work):
    def one(seed):
        rnd = random.Random(seed)
        w, names = seed % 4 == 3, range(6)
        m, name = ["-m", "wasm64"] if w else [], f"random{seed}{'wide' if w else ''}"
        flags = [rnd.choice(["-O0", "-O1", "-O2"]), "-ffreestanding", "-fno-inline", "-Wno-pointer-bool-conversion", "-Wno-tautological-pointer-compare"]
        steps = []
        for k in (2, 1, 0):
            files = [pic(work, f"{name}-{k}-{i}", source, *flags, wide_=w)
                     for i, source in enumerate(random_module(rnd, k, rnd.randrange(1, 4), names, w))]
            more = rnd.choice([[], [], ["-Bsymbolic"], ["--no-gc-sections"], ["-s", "--compress-relocations"], ["--no-merge-data-segments"]])
            if k:
                steps.append((f"lib{k}", [*m, "-shared", DYNAMIC, *files, *more, *(["@lib2"] if k == 1 and rnd.random() < 0.5 else [])]))
            else:
                kind = rnd.choice([PIE, PIE, FIXED, ["-shared", "--no-entry"]])
                steps.append(("program", [*m, *kind, DYNAMIC, *files, *more, *(["@lib1", "@lib2"] if rnd.random() < 0.7 else [])]))
        return name, build(work, name, steps)

    with ThreadPoolExecutor(os.cpu_count()) as pool:
        cases = list(pool.map(one, range(int(sys.argv[1]) if len(sys.argv) > 1 else 48)))
    results = same(cases)
    ran = sum(any(isinstance(x, int) for x in r.get("results", [])) for r in results.values())
    print(f"random programs: {len(cases)}, of which {ran // len(ALL)} return a number")
    if ran < 30 * len(ALL):
        ERRORS.append("too few random programs return a number")


def main():
    with tempfile.TemporaryDirectory() as root:
        parts = [programs, choices, randoms]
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
