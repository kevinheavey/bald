#!/usr/bin/env python3
"""Check the claim about whole WebAssembly links on random programs.

Files define, use and override a few names, partly weak, in C and C++, loose
and in archives that need each other. Bald, LLD and the Lean linker must agree
on whether a link succeeds, and every module must be right for the command
(`WasmLinkClaimMain`). Modules with one thing changed must not be.
wasm_link_programs.py checks the same of real programs. An argument sets how
many random links there are.
"""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from itertools import product
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from wasm_link_meaning import AR, CLANG, LINKERS, exported, leb, replaced, run, sections

CLAIM = Path(os.environ["LEAN_PATH"], "WasmLinkClaimMain")
ALL = {**LINKERS, "lean": Path(os.environ["LEAN_PATH"], "WasmLinkMain")}
NAMES = ("f", "g", "h", "k")
ERRORS = []


def unit(rnd, i):
    """A file, and the functions that it defines strongly."""
    out, strong = ["void print(int);"], []
    own = [n for n in NAMES if rnd.random() < 0.35]
    for n in NAMES:
        weak = "__attribute__((weak)) " if n not in own and rnd.random() < 0.25 else ""
        out.append(f"{weak}int {n}(int);")
    for n in own:
        marks = ["weak"] if rnd.random() < 0.9 else []
        strong += [] if marks else [n]
        marks += ['visibility("hidden")'] if rnd.random() < 0.15 else []
        other = rnd.choice([x for x in NAMES if x != n])
        body = f"{other}(x) + " if rnd.random() < 0.6 else ""
        out.append(f"__attribute__(({','.join(marks) or 'noinline'})) int {n}(int x) {{ return {body}{i * 10}; }}")
    for n in NAMES:
        if rnd.random() < 0.6:
            use = rnd.choice((f"print({n}(3));", f"{{ int (*volatile p)(int) = {n}; print(p != 0); }}"))
            out.append(f"void use_{n}_{i}(void) {{ {use} }}")
    kind = rnd.random()
    if kind < 0.3:
        out.append(f"__attribute__((weak)) int value = {i + 7};")
    elif kind < 0.6:
        out.append(f"extern int value; void use_value_{i}(void) {{ print(value); }}")
    if rnd.random() < 0.3:
        out.append(f"__attribute__((constructor)) static void begin(void) {{ print({i}); }}")
    out = ["#ifdef __cplusplus", 'extern "C" {', "#endif", *out, "#ifdef __cplusplus", "}", "#endif"]
    if rnd.random() < 0.3:
        return "cc", out + [f"inline __attribute__((noinline)) int same(int x) {{ return x + {i}; }}",
                            f'extern "C" void use_same_{i}(void) {{ print(same(1)); }}']
    if rnd.random() < 0.4:
        # Files keep one copy of `shared`, and only some list it as a constructor.
        begins = rnd.choice(("constructor, ", ""))
        return "cc", out + [f"inline __attribute__(({begins}noinline)) void shared() {{ print(500); }}",
                            f'extern "C" void use_shared_{i}(void) {{ shared(); }}']
    return "c", out


def command(work, seed):
    """Write files, and return the arguments that link them."""
    rnd = random.Random(seed)
    objects = []
    for i in range(rnd.randint(2, 6)):
        suffix, source = unit(rnd, i)
        path = work / f"u{i}.{suffix}"
        path.write_text("\n".join(source) + "\n")
        run(CLANG, "--target=wasm32", rnd.choice(("-O0", "-O1")), "-ffreestanding", "-fno-exceptions", "-c", path, "-o", path.with_suffix(".o"))
        if rnd.random() < 0.3:
            # A linker aligns the first of these.
            with path.with_suffix(".o").open("ab") as file:
                for name in (b"__llvm_covfun", b"notes"):
                    contents = bytes([len(name)]) + name + rnd.randbytes(rnd.randint(1, 20))
                    file.write(bytes([0, len(contents)]) + contents)
        objects.append(path.with_suffix(".o"))
    rnd.shuffle(objects)
    items = []
    while objects:
        n = rnd.choice((1, 1, 2, 3))
        some, objects = objects[:n], objects[n:]
        how = rnd.choice(("plain", "plain", "archive", "lazy", "whole"))
        if how == "plain":
            items += some
        elif how == "lazy":
            items += ["--start-lib", *some, "--end-lib"]
        else:
            archive = work / f"lib{len(items)}.a"
            run(AR, "rcs", archive, *some)
            items += [archive] if how == "archive" else ["--whole-archive", archive, "--no-whole-archive"]
    options = rnd.choice(([], [], ["--export-all"], ["--no-gc-sections"], ["--strip-all"], ["--import-memory"], ["--export-table"],
                          ["--no-stack-first"], ["--max-memory=1048576"], ["--wrap=f"]))
    options = [*options, *(["--allow-undefined"] if rnd.random() < 0.8 else []), *(["-u", rnd.choice(NAMES)] if rnd.random() < 0.3 else [])]
    # The command does not say which of these names loads its file first, and the checker tries the orders of at most five.
    asked = rnd.sample([f"use_{n}_{i}" for n in (*NAMES, "value", "same", "shared") for i in range(6)], 8)
    return [*items, "--no-entry", "--export-dynamic", *options, *(f"--export-if-defined={name}" for name in asked)]


def verdict(output, args):
    r = subprocess.run([CLAIM, output, *map(str, args)], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return r.stdout.strip() if r.returncode == 0 else f"wrong: {r.stdout.strip()}"


def one(item):
    root, seed = item
    work = root / str(seed)
    work.mkdir()
    args = command(work, seed)
    results = {}
    for name, linker in ALL.items():
        output = work / f"{name}.wasm"
        made = subprocess.run([linker, *map(str, args), "-o", output], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        results[name] = verdict(output, args) if made.returncode == 0 else "refused"
    if len(set(results.values())) != 1 or results["bald"].startswith("wrong"):
        ERRORS.append(f"seed {seed}: {results}")
    return results["bald"].split(":")[0]


def number(n):
    """An unsigned LEB128 number."""
    out = []
    while n >= 128:
        out, n = [*out, n & 127 | 128], n >> 7
    return bytes([*out, n])


def with_section(data, id_, change):
    """Replace the contents of a section."""
    start, end = sections(data)[id_]
    new = change(data[start:end])
    head = start
    while data[head - 1:head] != bytes([id_]) or leb(data, head) != (end - start, start):
        head -= 1
    return data[:head] + number(len(new)) + new + data[end:]


def damage(work):
    """Modules that an engine accepts, but that are not what the command says."""
    source = work / "main.c"
    source.write_text("""
void print(int); static int seen[4] = {1, 2}; int one(int x) { return x + 1; } int two(int x) { return x + 2; }
__attribute__((export_name("start"))) int start(int x) { int (*volatile p)(int) = one; seen[x & 3]++; print(x); return p(x) + two(x) + seen[1]; }
__attribute__((export_name("other"))) int other(int x) { return x; }
""")
    run(CLANG, "--target=wasm32", "-O0", "-c", source, "-o", work / "main.o")
    args = ["--no-entry", "--allow-undefined", "--max-memory=1048576", work / "main.o"]
    for name, linker in ALL.items():
        output = work / f"{name}.wasm"
        run(linker, *args, "-o", output)
        if (good := verdict(output, args)) != "right":
            ERRORS.append(f"{name}: {good}")
        data = output.read_bytes()
        start, other = exported(data)["start"], exported(data)["other"]

        def exports(contents):
            a, b = contents.index(b"\x05start\x00") + 7, contents.index(b"\x05other\x00") + 7
            return replaced(replaced(contents, a, bytes([other])), b, bytes([start]))

        last = sections(data)[11][1] - 1
        # What changes, the reason to expect, and the changed module.
        changes = (
            ("exchanged exports", "contents differ", with_section(data, 7, exports)),
            ("another import", "found env.prinz", with_section(data, 2, lambda c: c.replace(b"\x05print", b"\x05prinz"))),
            ("no export of memory", "is not what the inputs define", with_section(data, 7, lambda c: c.replace(b"\x06memory", b"\x06memorz"))),
            ("no limit", "wrong limit of memory", with_section(data, 5, lambda c: c[:1] + b"\x00" + number(leb(c, 2)[0]))),
            ("less memory", "no room for a stack", with_section(data, 5, lambda c: c[:2] + b"\x00" + number(leb(c, leb(c, 2)[1])[0]))),
            ("other data", "contents differ", replaced(data, last, bytes([data[last] ^ 1]))))
        for what, why, changed in changes:
            path = work / "changed.wasm"
            path.write_bytes(changed)
            if why not in (found := verdict(path, args)):
                ERRORS.append(f"{name}, {what}: expected {why}, got {found}")
    print(f"{len(changes)} changes to each linker's module")


GLOBALS = """
.globaltype number, f64, immutable
.globaltype text, externref
.globl number
.hidden text
.globl text
number:
text:
.globl get
.type get,@function
get:
  .functype get () -> (f64)
  global.get text
  global.set text
  global.get number
  end_function
"""


def options(work):
    """Options whose meaning in LLD is easy to get wrong, and globals that hold no integers."""
    source = work / "main.c"
    source.write_text('extern int print(int);\nint seen[3] = {1};\n__attribute__((visibility("default"))) int one(int x) { return print(seen[x]); }\n')
    run(CLANG, "--target=wasm32", "-O1", "-c", source, "-o", work / "main.o")
    run(CLANG, "--target=wasm32", "-O1", "-fPIC", "-c", source, "-o", work / "pic.o")
    source.write_text('__attribute__((visibility("default"))) int one(int x) { return x; }\n')
    run(CLANG, "--target=wasm32", "-O1", "-c", source, "-o", work / "empty.o")
    (work / "globals.s").write_text(GLOBALS)
    run(CLANG, "--target=wasm32", "-mreference-types", "-mmutable-globals", "-c", work / "globals.s", "-o", work / "globals.o")
    source.write_text("extern char __heap_end; char *end = &__heap_end, *before = &__heap_end - 8;\n")
    run(CLANG, "--target=wasm32", "-O1", "-c", source, "-o", work / "end.o")
    common = ["--no-entry", "--allow-undefined", "--export-dynamic"]
    pic = ["--experimental-pic", work / "pic.o"]
    cases = (
        ["--no-growable-memory", work / "main.o"], ["--no-growable-memory", "-pie", *pic], ["--no-growable-memory", "--shared", *pic],
        ["-pie", *pic], ["--shared", *pic],
        # This module needs no memory.
        ["--no-growable-memory", "-zstack-size=0", "--global-base=0", work / "empty.o"], ["-zstack-size=0", "--global-base=0", work / "empty.o"],
        ["--import-memory=here,store", "--import-memory", work / "main.o"], ["--import-memory", "--import-memory=here,store", work / "main.o"],
        ["--export-memory=store", "--export-memory", work / "main.o"], ["--export-memory", "--export-memory=store", work / "main.o"],
        ["--initial-memory=0", work / "main.o"], ["--initial-memory=1048576", "--initial-memory=0", work / "main.o"],
        # As an address, the end of this memory is 0.
        [f"--initial-memory={1 << 32}", "--export=__heap_end", "--export=end", "--export=before", work / "end.o"],
        ["--export=number", "--export=get", work / "globals.o"])
    for i, case in enumerate(cases):
        spaces = {}
        for name, linker in ALL.items():
            output = work / f"{name}{i}.wasm"
            run(linker, *common, *case, "-o", output)
            if (found := verdict(output, [*common, *case])) != "right":
                ERRORS.append(f"{name} {case}: {found}")
            data = output.read_bytes()
            found = sections(data)
            # Memory itself, and what is imported.
            spaces[name] = [data[slice(*found[k])] if k in found else None for k in (2, 5)]
        if spaces["bald"] != spaces["lld"]:
            ERRORS.append(f"{case}: memory differs between Bald and LLD")
    number_ = work / "changed.wasm"
    data = output.read_bytes()
    zero = b"\x44" + bytes(8)
    number_.write_bytes(data.replace(zero, b"\x44" + bytes(7) + b"\x40"))
    if data.count(zero) != 1 or "wrong initial value" not in (found := verdict(number_, [*common, *case])):
        ERRORS.append(f"another number: {found}")
    print(f"{len(cases)} commands with special options")


def assembly(name, rest, visibility="hidden"):
    """A function that takes and gives a number."""
    return f"""
.functype {name} (i32) -> (i32)
.section .text.{name},"",@
.{visibility} {name}
.globl {name}
.type {name},@function
{name}:
  .functype {name} (i32) -> (i32)
  {rest}
  end_function
"""


def datum(name):
    return f"""
.type {name},@object
.section .data.{name},"",@
.globl {name}
.hidden {name}
{name}:
  .int32 1
  .size {name}, 4
"""


# What each of these names is to the module.
FUNCTIONS = {"kept": "called", "dead": "dropped", "over": "a weak definition that another file replaces", "missing": "weak and undefined",
             "called": "the same, and called", "outside": "imported", "unused": "undefined, and nothing uses it", "taken": "its address is taken"}
OBJECTS = ("object", "deadobject", "overobject", "missingobject")


def slots(data, name):
    """Turn the function offsets in a custom section into table entries, which the assembler cannot write there."""
    label = f"reloc.{name}".encode()
    label = number(len(label)) + label
    out, i = data[:8], 8
    while i < len(data):
        size, start = leb(data, i + 1)
        contents = data[start:start + size]
        if data[i] == 0 and contents.startswith(label):
            j = leb(contents, leb(contents, len(label))[1])[1]
            rows = contents[:j]
            while j < size:
                kind, k = contents[j], leb(contents, leb(contents, j + 1)[1])[1]
                rows += bytes([2]) + contents[j + 1:k] if kind == 8 else contents[j:k]
                # Offsets and addresses have an addend, and a table entry has none.
                j = k if kind == 26 else leb(contents, k)[1]
                rows += contents[k:j] if kind != 8 else b""
            contents = rows
        out += data[i:i + 1] + number(len(contents)) + contents
        i = start + size
    return out


def mentions(work):
    """What custom sections hold for functions and data that are kept, dropped, replaced or missing."""
    def code(slot, address):
        return (f"i32.const 1\n call kept\n call over\n call called\n call outside\n i32.const taken{slot}\n i32.add\n"
                f" i32.const object{address}\n i32.add")

    head = "".join(f".functype {name} (i32) -> (i32)\n" for name in FUNCTIONS) + ".weak missing\n.weak called\n.weak missingobject\n"
    weak = lambda text: text.replace(".globl", ".weak")
    source = "".join(assembly(name, "local.get 0") for name in ("kept", "dead", "taken"))
    source += weak(assembly("over", "local.get 0")) + datum("object") + datum("deadobject") + weak(datum("overobject"))
    commands = 0
    ways = {"": ([], ["--table-base=5"], ["--export=dead", "--export=overobject"]),
            "pic": (["-shared"], ["-pie"], ["-shared", "-Bsymbolic"])}
    # Another module's variable has no address yet.
    far = " global.get far@GOT\n i32.add"
    for name, way in product(("notes", "llvm.func_attr.annotate.x"), ways):
        # The loader can replace the others.
        rest = source.replace(".hidden", ".globl").replace(".globl taken\n", ".hidden taken\n", 1) if way else source
        text = head + assembly("main", code("@TBREL", "@MBREL") + f"\n{far}" if way else code("", "")) + rest
        text += f'\n.section .custom_section.{name},"",@\n'
        text += "".join(f".int32 {f}{what}\n" for f in FUNCTIONS for what in ("", "+3", "@FUNCINDEX")) + "".join(f".int32 {o}+1\n" for o in OBJECTS)
        text += ".int32 far\n.int32 far+4\n" if way else ""
        (work / "a.s").write_text(text)
        (work / "b.s").write_text(assembly("over", "i32.const 7") + datum("overobject"))
        for unit in "ab":
            run(CLANG, "--target=wasm32", "-c", work / f"{unit}.s", "-o", work / f"{unit}.o")
        offsets = (work / "a.o").read_bytes()
        for form in (offsets, slots(offsets, name)):
            (work / "a.o").write_bytes(form)
            kind = ["--experimental-pic", "--unresolved-symbols=import-dynamic"] if way else []
            for options in ways[way]:
                args = ["--no-entry", *kind, "--export=main", "--allow-undefined", *options, work / "a.o", work / "b.o"]
                commands += 1
                for linker, path in ALL.items():
                    output = work / f"{linker}.wasm"
                    run(path, *args, "-o", output)
                    # wasm-ld gives a function that traps an offset where no body starts.
                    if (found := verdict(output, args)) != "right" and (linker != "lld" or form is not offsets):
                        ERRORS.append(f"{linker}, {name} {options}: {found}")
    print(f"{commands} commands with mentions in custom sections")


TWICE = """
#define HOST(name) __attribute__((import_module("m"), import_name(name)))
HOST("x") int one(int); HOST("x") int two(int); HOST("x") float typed(float);
int (*volatile f[])(int) = {one, two};
float (*volatile g)(float) = typed;
int run(void) { return f[0](1) + f[1](2) + (f[0] == f[1]) + (int)g(1); }
"""


def twice(work):
    """An imported function has one address, whatever names the program gives it."""
    (work / "twice.c").write_text(TWICE)
    for pic in [], ["-fPIC"]:
        run(CLANG, "--target=wasm32", "-O1", *pic, "-c", work / "twice.c", "-o", work / "twice.o")
        for options in (["-shared"], ["-pie"]) if pic else ([], ["--table-base=9"], ["--export-table", "--no-gc-sections"]):
            kind = ["--experimental-pic", "--unresolved-symbols=import-dynamic"] if pic else []
            args = ["--no-entry", *kind, "--export=run", *options, work / "twice.o"]
            for linker, path in ALL.items():
                output = work / f"{linker}.wasm"
                run(path, *args, "-o", output)
                # wasm-ld gives each name a table entry.
                if (found := verdict(output, args)) != "right" and (linker != "lld" or pic):
                    ERRORS.append(f"{linker}, two names of an import {args}: {found}")


# Code with a table of its own, which comes before the table of functions.
TABLED = """
	.tabletype mine, funcref
	.globl mine
mine:
	.globl f
	.type f,@function
f:
	.functype f () -> (i32)
	i32.const 7
	end_function
	.globl _start
	.type _start,@function
_start:
	.functype _start () -> ()
	i32.const 0
	table.get mine
	drop
	i32.const f
	call_indirect __indirect_function_table, () -> (i32)
	drop
	end_function
	.tabletype __indirect_function_table, funcref
"""


def tabled(work):
    """Files without tables leave the table of functions where it is. An old file that imports it needs it first."""
    (work / "own.s").write_text(TABLED)
    (work / "data.c").write_text("int value = 5;")
    (work / "old.c").write_text("static int g(void) { return 3; } int (*pointer)(void) = g;")
    for source in "own.s", "data.c", "old.c":
        run(CLANG, "--target=wasm32", *(["-mreference-types"] if source == "own.s" else []), "-c", work / source, "-o", (work / source).with_suffix(".o"))
    own, data, old = (work / name for name in ("own.o", "data.o", "old.o"))
    for linker, path in ALL.items():
        output = work / f"{linker}.wasm"
        for files in ([own, data], [own, old], [old, data, own]):
            run(path, *files, "-o", output)
            if (found := verdict(output, files)) != "right":
                ERRORS.append(f"{linker}, a table before that of functions, {files}: {found}")
        # Nothing refers to the old file, so only the table can be wrong. The Lean linker always has that of functions first.
        run(path, own, data, "-o", output)
        if linker != "lean" and "function addresses in table 0" not in (found := verdict(output, [own, data, old])):
            ERRORS.append(f"{linker}, an old file with another table 0: {found}")
    # `look` returns the size of table 0 of its file, by number. Nothing says so but the file, which every linker refuses.
    part = lambda id_, contents: bytes([id_, len(contents)]) + contents
    text = lambda name: bytes([len(name)]) + name
    look = work / "look.o"
    look.write_bytes(b"\0asm\1\0\0\0" + part(1, b"\1\x60\0\1\x7f") + part(3, b"\1\0") + part(4, b"\1\x70\0\3") + part(10, b"\1\5\0\xfc\x10\0\x0b")
                     + part(0, text(b"linking") + b"\2" + part(8, b"\1\0\0\0" + text(b"look"))))
    args = [look, "--no-entry", "--export=look"]
    for linker, path in ALL.items():
        if subprocess.run([path, *args, "-o", work / "look.wasm"], capture_output=True).returncode == 0:
            ERRORS.append(f"{linker} links a table without a symbol")
    # A module with a table of that size is as wrong.
    run(LINKERS["bald"], own, data, "-o", work / "look.wasm")
    if "a table has no symbol" not in (found := verdict(work / "look.wasm", args)):
        ERRORS.append(f"a table without a symbol: {found}")


DESCRIBED = """
int live = 5, dead = 6;
static const char *names[] = {"a", "b"};
_Thread_local int mine = 3;
__attribute__((noinline)) int unused(int x) { char b[64]; for (int i = 0; i < 64; i++) b[i] = x; return b[x]; }
__attribute__((noinline)) int helper(int x) { char b[64]; for (int i = 0; i < 64; i++) b[i] = x+i; return b[x&63]; }
int main(void) { live++; mine++; return helper(live) + names[live & 1][0]; }
"""


def described(work):
    """Debug information under other names: these sections mention each other, globals and 64-bit offsets, and have no special rules."""
    (work / "a.c").write_text(DESCRIBED)
    commands = 0
    for target in ("wasm32", "wasm64"):
        run(CLANG, f"--target={target}", "-matomics", "-mbulk-memory", "-O1", "-g", "-c", work / "a.c", "-o", work / "a.o")
        (work / "a.o").write_bytes((work / "a.o").read_bytes().replace(b".debug_", b"xdebug_"))
        # With --no-gc-sections, the checker would not find the variables that nothing but these sections names.
        for options in ([], ["--export=dead"], ["--shared-memory", "--max-memory=1048576"]):
            args = ["-m", target, "--no-entry", "--export=main", *options, work / "a.o"]
            commands += 1
            for linker, path in ALL.items():
                output = work / f"{linker}.wasm"
                run(path, *args, "-o", output)
                if (found := verdict(output, args)) != "right":
                    ERRORS.append(f"{linker}, {target} {options}: {found}")
    print(f"{commands} commands with debug information under other names")


def threads(work):
    """What a custom section holds for thread-local variables."""
    text = "".join(f"""
.section .tdata.{name},"T",@
.globl {name}
.hidden {name}
.type {name},@object
{name}:
  .int32 {k}
  .int32 {k}
  .size {name}, 8
""" for k, name in enumerate(("first", "second"), 1))
    code = "\n ".join(["global.get __tls_base", *(f"i32.const {name}@TLSREL\n i32.add" for name in ("first", "second")),
                       "i32.const object@MBREL\n i32.add"])
    # wasm-ld forgets that its flag for threads needs this alignment.
    aligned = datum("object").replace("\nobject:", "\n.p2align 2\nobject:")
    text = ".globaltype __tls_base, i32\n" + assembly("main", code) + aligned + text
    text += '.section .custom_section.notes,"",@\n.int32 second\n.int32 first+4\n.int32 object\n'
    text += '.section .custom_section.target_features,"",@\n.int8 2\n'
    text += "".join(f'.int8 43\n.int8 {len(name)}\n.ascii "{name}"\n' for name in ("atomics", "bulk-memory"))
    (work / "a.s").write_text(text)
    run(CLANG, "--target=wasm32", "-c", work / "a.s", "-o", work / "a.o")
    commands = 0
    for kind in ([], ["--experimental-pic", "--shared"], ["--experimental-pic", "-pie"]):
        for memory in ([], ["--shared-memory", "--max-memory=1048576"]):
            args = ["--no-entry", "--export=main", *kind, *memory, work / "a.o"]
            commands += 1
            for linker, path in ALL.items():
                output = work / f"{linker}.wasm"
                run(path, *args, "-o", output)
                # Without shared memory, wasm-ld does not move `__tls_base` with the module's memory.
                found = verdict(output, args)
                known = linker == "lld" and kind and not memory and "__tls_base" in found
                if found != "right" and not known:
                    ERRORS.append(f"{linker}, thread-locals {kind + memory}: {found}")
    print(f"{commands} commands with thread-locals in custom sections")


# Its segment is passive and has no name, and the code says number 0.
NUMBERED = """
.globl {name}
.section .text.{name},"",@
.type {name},@function
.export_name {name}, {name}
{name}:
  .functype {name} () -> ()
  i32.const 0
  i32.const 0
  i32.const 4
  memory.init 0, 0
  data.drop 0
  end_function
.section .rodata.{name},"p",@
  .ascii "{name}"
"""


def numbered(work):
    """The claim leaves out code that names a segment by its number, which changes. An archive member that isn't loaded doesn't count."""
    for name in ("some", "more"):
        (work / f"{name}.s").write_text(NUMBERED.format(name=name))
        run(CLANG, "--target=wasm32", "-mbulk-memory", "-c", work / f"{name}.s", "-o", work / f"{name}.o")
    (work / "main.c").write_text('__attribute__((export_name("one"))) int one(int x) { return x; }\n')
    run(CLANG, "--target=wasm32", "-c", work / "main.c", "-o", work / "main.o")
    run(AR, "rcs", work / "lib.a", work / "some.o")
    output = work / "out.wasm"
    for args, expected in ((["some.o", "more.o"], "outside: code in "), (["main.o", "lib.a"], "right")):
        args = ["--no-entry", *(work / name for name in args)]
        run(ALL["bald"], *args, "-o", output)
        if not (found := verdict(output, args)).startswith(expected):
            ERRORS.append(f"numbered segments: expected {expected}, got {found}")
    # Bald's module is one that an engine accepts, and the second function has the number 1.
    run(ALL["bald"], "--no-entry", work / "some.o", work / "more.o", "-o", output)
    if b"\xfc\x08\x01\x00\xfc\x09\x01" not in output.read_bytes():
        ERRORS.append("numbered segments: Bald did not change a number")
    print("2 commands with code that names segments by number")


def references(work):
    """Code that refers to a function that no table has. The module declares it in a segment that fills no table."""
    code = assembly("in_table", "local.get 0") + assembly("entry", "call named\n nop\n nop\n i32.const in_table")
    (work / "a.s").write_text(".functype named () -> ()\n.functype in_table (i32) -> (i32)\n" + code)
    (work / "b.c").write_text("int seen; void named(void) { seen = 1; }")
    run(CLANG, "--target=wasm32", "-mreference-types", "-c", work / "a.s", "-o", work / "a.o")
    run(CLANG, "--target=wasm32", "-mreference-types", "-O1", "-c", work / "b.c", "-o", work / "b.o")
    # Clang 18 has no `ref.func`, so make one from the call, then `ref.is_null` and `drop`.
    before, after = (work / "a.o").read_bytes().split(b"\x01\x01\x41")
    call = len(before) - 6
    if before[call] != 0x10:
        ERRORS.append("ref.func: other code than expected")
    referring = lambda rest: before[:call] + b"\xd2" + before[call + 1:] + rest + b"\x41" + after
    (work / "a.o").write_bytes(referring(b"\xd1\x1a"))
    args = ["--no-entry", "--export=entry", work / "a.o", work / "b.o"]
    # wasm-ld declares nothing, so engines refuse its module, and the Lean linker doesn't link this.
    output = work / "bald.wasm"
    run(ALL["bald"], *args, "-o", output)
    if (found := verdict(output, args)) != "right":
        ERRORS.append(f"ref.func: {found}")
    data = output.read_bytes()
    if data[sections(data)[9][0]] != 2:
        ERRORS.append("ref.func: expected a segment for the table and one that declares")
    # One table, of functions, with both limits.
    if (table := data[slice(*sections(data)[4])]) != b"\x01\x70\x01\x02\x02":
        ERRORS.append(f"ref.func: another table than expected: {table.hex()}")
    small = work / "small.wasm"
    small.write_bytes(with_section(data, 4, lambda c: c[:3] + b"\x01\x01"))
    if "functions outside the table" not in (found := verdict(small, args)):
        ERRORS.append(f"a table that is too small: {found}")
    # The function would leave a number behind. No linker looks at that.
    (work / "a.o").write_bytes(referring(b"\xd1\x01"))
    run(ALL["bald"], *args, "-o", output)
    if "an input is not valid" not in (found := verdict(output, args)):
        ERRORS.append(f"an object that is not valid: {found}")
    print("a function that no table has")


# Tables of strings, which linkers may merge, between `__start_` and `__stop_`.
BOUNDED = """
.section .text.main{i},"",@
.globl main{i}
.type main{i},@function
main{i}:
  .functype main{i} () -> (i32)
  i32.const __stop_table
  i32.const __start_table
  i32.sub
  end_function
.section table,"S",@
.Lnames{i}:
  .asciz "{first}"
  .asciz "{second}"
  .size .Lnames{i}, {size}
.section .data.use{i},"",@
.globl use{i}
use{i}:
  .int32 .Lnames{i}
  .size use{i}, 4
"""


def bounded(work):
    """What `__start_` and `__stop_` bound: strings that several files share, and not the thread-locals in a section of the same name."""
    files = []
    for i, (first, second) in enumerate((("hello", "!"), ("lo", "world"), ("world", "hello"))):
        source, object_ = work / f"strings{i}.s", work / f"strings{i}.o"
        source.write_text(BOUNDED.format(i=i, first=first, second=second, size=len(first + second) + 2))
        run(CLANG, "--target=wasm32", "-c", source, "-o", object_)
        files += [object_, f"--export=main{i}", f"--export=use{i}"]
    (work / "threads.c").write_text('''
extern int __start_table[], __stop_table[];
__attribute__((section("table"))) _Thread_local int mine = 3;
int count(void) { return __stop_table - __start_table + mine; }
''')
    (work / "plain.c").write_text('__attribute__((section("table"))) int one = 1, two = 2;\n')
    for name in ("threads", "plain"):
        run(CLANG, "--target=wasm32", "-matomics", "-mbulk-memory", "-O1", "-c", work / f"{name}.c", "-o", work / f"{name}.o")
    mixed = ["--export=count", "--export=one", work / "threads.o", work / "plain.o"]
    commands = 0
    for args in (*([*files, *options] for options in product(("-O0", "-O1", "-O2"), ("--gc-sections", "--no-gc-sections"))), mixed,
                 [*mixed, "--no-gc-sections"]):
        args = ["--no-entry", *args]
        commands += 1
        for linker, path in ALL.items():
            output = work / f"{linker}.wasm"
            run(path, *args, "-o", output)
            if (found := verdict(output, args)) != "right":
                ERRORS.append(f"{linker}, bounds of a section {args[-2:]}: {found}")
            elif files[0] in args:
                # Only the bounds lead to this string.
                data = output.read_bytes()
                output.write_bytes(replaced(data, data.index(b"!\0"), b"?"))
                if "a string is missing" not in (found := verdict(output, args)):
                    ERRORS.append(f"{linker}, another string between the bounds: {found}")
    print(f"{commands} commands with bounds of sections")


def disagreeing(item):
    """Files that put different functions into the COMDAT groups that they share. The first file with a group keeps its functions.
    Others drop theirs, so a name can need one more archive member."""
    root, seed = item
    work = root / f"groups{seed}"
    work.mkdir()
    rnd = random.Random(seed)
    objects = []
    for i in range(rnd.randint(2, 6)):
        lines, group = [], rnd.choice("GH")
        for n in NAMES:
            if rnd.random() < 0.45:
                bind = "weak" if rnd.random() < 0.85 else "globl"
                place = f'.section .text.{n},"G",@,{rnd.choice("GH") if rnd.random() < 0.2 else group},comdat' if rnd.random() < 0.8 \
                    else f'.section .text.{n},"",@'
                lines += [place, f".{bind} {n}", f".type {n},@function", f"{n}:", f".functype {n} () -> (i32)", f"i32.const {i}", "end_function"]
            else:
                lines += [f".functype {n} () -> (i32)"] + ([f".weak {n}"] if rnd.random() < 0.15 else [])
        lines += [f'.section .text.use{i},"",@', f".globl use{i}", f".type use{i},@function", f"use{i}:", f".functype use{i} () -> ()"]
        lines += [line for n in NAMES if rnd.random() < 0.4 for line in (f"call {n}", "drop")] + ["end_function"]
        path = work / f"m{i}.s"
        path.write_text("\n".join(lines) + "\n")
        run(CLANG, "--target=wasm32", "-c", path, "-o", path.with_suffix(".o"))
        objects.append(path.with_suffix(".o"))
    items, left = [], objects
    while left:
        n = rnd.choice((1, 1, 2, 3, 4))
        some, left = left[:n], left[n:]
        items += some if rnd.random() < 0.4 else ["--start-lib", *some, "--end-lib"]
    args = [*items, "--no-entry", "--export-dynamic", *(f"--undefined={rnd.choice(NAMES)}" for _ in range(rnd.randint(0, 2)))]
    results = {}
    for name, linker in ALL.items():
        output = work / f"{name}.wasm"
        made = subprocess.run([linker, *map(str, args), "-o", output], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        results[name] = verdict(output, args) if made.returncode == 0 else "refused"
    if results["bald"] == results["lean"] == "refused" and results["lld"].startswith("wrong"):
        # A weak definition was dropped and nothing else defines the name. wasm-ld says nothing and lets each call trap.
        results["lld"] = "refused"
    if len(set(results.values())) != 1 or results["bald"].startswith("wrong"):
        ERRORS.append(f"groups, seed {seed}: {results}")
    return results["bald"].split(":")[0]


def main():
    count = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        (root / "damage").mkdir()
        damage(root / "damage")
        (root / "options").mkdir()
        options(root / "options")
        (root / "mentions").mkdir()
        mentions(root / "mentions")
        (root / "twice").mkdir()
        twice(root / "twice")
        (root / "tabled").mkdir()
        tabled(root / "tabled")
        (root / "described").mkdir()
        described(root / "described")
        (root / "numbered").mkdir()
        numbered(root / "numbered")
        (root / "bounded").mkdir()
        bounded(root / "bounded")
        (root / "threads").mkdir()
        threads(root / "threads")
        (root / "references").mkdir()
        references(root / "references")
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            found = Counter(pool.map(one, ((root, seed) for seed in range(count))))
            groups = Counter(pool.map(disagreeing, ((root, seed) for seed in range(count))))
    print(f"random links: {dict(found)}, with groups that differ: {dict(groups)}")
    if min(found["right"], groups["right"]) < count // 3:
        ERRORS.append("too few links succeed")
    if ERRORS:
        sys.exit("\n".join(ERRORS))


if __name__ == "__main__":
    main()
