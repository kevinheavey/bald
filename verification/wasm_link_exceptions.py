#!/usr/bin/env python3
"""Compare how the Lean WebAssembly linker and LLD treat the tags of exceptions:
which definition wins, imports, exports, `-r` and missing or conflicting ones.
Then check that WasmLinkMeaningReplay refuses a module that throws or catches by
another tag. The programs that throw are in wasm_link_programs.py.
"""

import os
from pathlib import Path
import subprocess
import sys
import tempfile

from wasm_link_basic import ERRORS, LEAN, LLD, attempt, same
from wasm_link_meaning import CLANG, run

REPLAY = Path(os.environ["LEAN_PATH"], "WasmLinkMeaningReplay")

# A function that throws its argument by a tag, whose name and type vary.
THROW = """
.functype {function} (i32) -> ()
.tagtype {tag} {type}
{extra}
.globl {function}
.type {function},@function
{function}:
 .functype {function} (i32) -> ()
 local.get 0
 {convert}
 throw {tag}
 end_function
"""
DEFINE = "{binding} {tag}\n.tagtype {tag} {type}\n{tag}:\n"
# Reads an undefined global.
GLOBAL = """
.globaltype outside, i32
.globl start
.type start,@function
start:
 .functype start () -> (i32)
 global.get outside
 end_function
"""
# Both of these tags take a pointer. Clang calls them __cpp_exception and __c_longjmp.
TWO = """
extern "C" void first(void *p) { __builtin_wasm_throw(0, p); }
extern "C" void second(void *p) { __builtin_wasm_throw(1, p); }
"""
FRAME = "void use(int *); int start(int n) { volatile int a[4] = {n}; return a[n & 3]; }"


def assemble(work, name, text):
    source, out = work / f"{name}.s", work / f"{name}.o"
    source.write_text(text)
    # Clang 18 thinks that `throw` leaves its operand on the stack.
    run(CLANG, "--target=wasm32", "-mexception-handling", "-Wa,--no-type-check", "-c", source, "-o", out)
    return out


def objects(work):
    def throw(name, function="start", tag="__cpp_exception", type="i32", extra=""):
        convert = "i64.extend_i32_u" if type == "i64" else ""
        return assemble(work, name, THROW.format(function=function, tag=tag, type=type, extra=extra, convert=convert))

    def define(name, binding=".globl", type="i32", tag="__cpp_exception"):
        return assemble(work, name, DEFINE.format(binding=binding, type=type, tag=tag))

    named = ".import_module __cpp_exception, host\n.import_name __cpp_exception, boom"
    (work / "stub.so").write_text("#STUB\n__cpp_exception\n")
    (work / "frame.c").write_text(FRAME)
    run(CLANG, "--target=wasm32", "-O1", "-mno-mutable-globals", "-c", work / "frame.c", "-o", work / "frame.o")
    return {"use": throw("use"), "wide": throw("wide", "wide", type="i64"), "named": throw("named", extra=named),
            "define": define("define"), "again": define("again"), "weak": define("weak", ".weak"),
            "weak2": define("weak2", ".weak"), "define64": define("define64", type="i64"),
            "global": assemble(work, "global", GLOBAL), "stub": work / "stub.so", "frame": work / "frame.o"}


START = "--export=start"
TAG = "--export=__cpp_exception"
# What to link, and options. Both linkers must agree.
ALIKE = [
    ("use define", [START]), ("use weak weak2", [START]), ("use weak define", [START, TAG]), ("use define weak", [START, TAG]),
    ("use define again", [START]), ("define again", []), ("use", [START]), ("use", []), ("use define", ["--export-dynamic"]),
    ("use define", ["--export-all"]), ("use define", ["--no-gc-sections"]), ("define", ["--export-if-defined=__cpp_exception"]),
    ("use", ["--export-if-defined=__cpp_exception", START]), ("use define", [START, "--strip-all", "--compress-relocations"]),
    # The host can supply a tag if it is told to.
    ("use", [START, "--allow-undefined"]), ("named", [START]), ("use stub", [START]),
    ("use stub", [START, "--import-undefined"]),
    # This option is only for functions.
    ("use", [START, "--import-undefined"]), ("named", [START, "--import-undefined"]), ("global", [START, "--import-undefined"]),
    ("global", [START, "--allow-undefined", "--no-check-features"]), ("global", [START]),
    # Nothing that is kept uses the tag with another type.
    ("use wide", [START, "--allow-undefined"]),
    # The stack pointer is only exported if the inputs allow mutable globals, or if asked for.
    ("frame", ["--export-dynamic"]), ("frame", ["--export-all"]), ("frame", ["--export-all", "--no-check-features"]),
    ("frame", ["--export=__stack_pointer"]),
]
# LLD only warns of these and writes a module that no engine accepts.
CONFLICTS = [("use define64", [START]), ("use wide define", [START, "--export=wide"]),
             ("use wide", [START, "--export=wide", "--allow-undefined"])]


def tags(work):
    files = objects(work)
    pairs = []
    for i, (names, flags) in enumerate(ALIKE):
        inputs = [files[name] for name in names.split()]
        outputs = [work / f"alike{i}-{linker}.wasm" for linker in ("lld", "lean")]
        (lld, said), (lean, reply) = (attempt(path, ["--no-entry", *inputs, *flags], out) for path, out in zip((LLD, LEAN), outputs))
        if lld != lean:
            ERRORS.append(f"{names} {flags}: LLD {'accepts' if lld else 'refuses'} it\nLLD: {said}\nLean: {reply}")
        elif lld:
            pairs.append((f"{names} {' '.join(flags)}", outputs))
        # Say what is wrong, not that the result is.
        elif "the finished module" in reply:
            ERRORS.append(f"{names} {flags}: no reason given: {reply}")
    for names, flags in CONFLICTS:
        ok, reply = attempt(LEAN, ["--no-entry", *(files[name] for name in names.split()), *flags], work / "conflict.wasm")
        if ok or "tag type mismatch: __cpp_exception" not in reply:
            ERRORS.append(f"{names} {flags}: expected a conflict, but got {reply or 'a module'}")
    # Joined first, the tags must still be one.
    direct, joined = work / "direct.wasm", work / "joined.wasm"
    run(LLD, "--no-entry", "--export-dynamic", *(files[n] for n in ("use", "weak", "define")), "-o", direct)
    run(LEAN, "-r", files["use"], files["weak"], "-o", work / "half.o")
    run(LEAN, "--no-entry", "--export-dynamic", work / "half.o", files["define"], "-o", joined)
    pairs.append(("-r", (direct, joined)))
    same(pairs)
    print(f"tags: {len(pairs)} of {len(ALIKE) + 1} links succeed with both linkers")


def swapped(work, target):
    """Each `throw` with the other tag must be rejected, though it is valid."""
    source, out = work / "two.cc", work / "two.o"
    source.write_text(TWO)
    run(CLANG, f"--target={target}", "-O1", "-fwasm-exceptions", "-c", source, "-o", out)
    args = ["-m", target, "--no-entry", "--export=first", "--export=second", "--no-gc-sections", out]
    for linker in (LLD, LEAN, Path(os.environ["BALD_DIR"], "wasm-ld")):
        module = work / "two.wasm"
        run(linker, *args, "-o", module)
        run(REPLAY, module, *args)
        good = module.read_bytes()
        found = 0
        # local.get 0, then throw with a padded index.
        for tag in (0, 1):
            old = bytes([0x20, 0, 0x08, 0x80 | tag, 0x80, 0x80, 0x80, 0])
            at = good.index(old)
            assert good.count(old) == 1, f"{linker}: unexpected code"
            bad = bytearray(good)
            bad[at+3] ^= 1
            module.write_bytes(bad)
            result = subprocess.run([REPLAY, module, *args], text=True, capture_output=True)
            if not result.returncode:
                ERRORS.append(f"{linker}: accepted a throw by the wrong tag")
            found += 1
    print(f"tags: {found} swapped ones rejected in each linker's {target} module")


def main():
    with tempfile.TemporaryDirectory() as root:
        tags(Path(root))
        for target in ("wasm32", "wasm64"):
            swapped(Path(root), target)
    if ERRORS:
        sys.exit("\n".join(ERRORS))


if __name__ == "__main__":
    main()
