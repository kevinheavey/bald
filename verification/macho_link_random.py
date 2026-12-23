#!/usr/bin/env python3
"""Compare what random C programs print when `MachoLinkMain` and LLD link them.

Each program has a few files with functions and data that are weak, hidden,
common or thread-local, constructors, and pointers to all of these. Some of
the files are in an archive and some in a dylib.

    macho_link_random.py [FIRST LAST]    # the seeds, 0 to 80 by default. Odd ones are for x86-64
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import sys
import tempfile

import macho_link_programs as corpus

LINKERS = {"lld": Path(os.environ["LLD_DIR"], "ld64.lld").absolute(),
           "lean": Path(os.environ["LEAN_PATH"], "MachoLinkMain").resolve(strict=True)}
SDK = corpus.SOURCES / "sdk"
# Files of a later kind may use those of an earlier one.
KINDS = ["library", "archive", "program"]

DEFINE = {
    "function": "int s{k}(int x) {{ static int n = {k}; return n += x; }}",
    "weak": "__attribute__((weak)) int s{k}(int x) {{ return x * 3 + {k}; }}",
    "hidden": '__attribute__((visibility("hidden"))) int s{k}(int x) {{ return x - {k}; }}',
    "data": "int s{k} = {k} * 7;",
    "weak data": "__attribute__((weak)) int s{k} = {k} * 5;",
    "array": "int s{k}[{k} + 1];",
    "common": "__attribute__((common)) int s{k};",
    "thread": "_Thread_local int s{k} = {k} % 3 * 11;",
}
CALLED = ("function", "weak", "hidden")
# These can have several definitions.
SHARED = ("weak", "weak data", "common")


def use(r, k, kind):
    """A declaration, statements, and pointers for an initializer."""
    if kind in CALLED:
        return f"extern int s{k}(int);", f"a = a * 5 + s{k}(a & 7);", [f"(int *)s{k}"] if r.random() < .5 else []
    if kind == "thread":
        return f"extern _Thread_local int s{k};", f"s{k} += a & 3; a = a * 5 + s{k};", []
    if kind == "array":
        return f"extern int s{k}[];", f"s{k}[{k}] += a & 3; a = a * 5 + s{k}[{k}];", [f"s{k} + {r.randrange(k + 1)}"]
    return f"extern int s{k};", f"s{k} += a & 3; a = a * 5 + s{k};", [f"&s{k}"]


def generate(r, where):
    """Write the files, and return the kind of each."""
    libraries, archived = r.randint(0, 2), r.randint(0, 2)
    count = r.randint(max(3, libraries + archived + 1), 7)
    kinds = ["library"] * libraries + ["archive"] * archived + ["program"] * (count - libraries - archived)
    symbols = [(k, r.choice(list(DEFINE)), r.randrange(count)) for k in range(r.randint(8, 25))]
    texts = [["int printf(const char *, ...);"] for _ in kinds]
    for k, kind, owner in symbols:
        others = [r.randrange(count) for _ in range(2)] if kind in SHARED else []
        for i in {owner, *others}:
            texts[i].append(DEFINE[kind].format(k=k))
    for i, text in enumerate(texts):
        body, pointers = [], []
        for k, kind, owner in symbols:
            seen = KINDS.index(kinds[owner]) <= KINDS.index(kinds[i])
            if not seen or kind == "hidden" and kinds[owner] != kinds[i] or r.random() < .45:
                continue
            declaration, statement, more = use(r, k, kind)
            text.insert(1, declaration)
            body.append(statement)
            pointers += more
        if pointers:
            text.append(f"static int *pointers[] = {{{', '.join(pointers)}}};")
            body.append(f"for (int i = 0; i < {len(pointers)}; i++) a = a * 3 + (pointers[i] != 0);")
        if r.random() < .4:
            text.append(f"static int ready; __attribute__((constructor)) static void start(void) {{ ready = {i} + 4; }}")
            body.append("a += ready;")
        text.append(f'int run{i}(int a) {{ {" ".join(body)} printf("{i} %d %s\\n", a, "text {i % 3}"); return a; }}')
        if i == count - 1:
            text += [f"int run{j}(int);" for j in range(count)]
            calls = " ".join(f"a = run{j}(a & 0xffff);" for j in range(count))
            text.append(f"int main(void) {{ int a = 1; {calls} return a & 15; }}")
        (where / f"{i}.c").write_text("\n".join(text) + "\n")
    return kinds


def build(linker, where, kinds, arch, minimum, flags):
    out = where / linker
    out.mkdir()
    files = {kind: [f"../{i}.o" for i, k in enumerate(kinds) if k == kind] for kind in KINDS}
    command = [LINKERS[linker], "-arch", arch, "-platform_version", "macos", minimum, minimum, "-syslibroot", SDK]
    inputs = files["program"] + (["../libarchive.a"] if files["archive"] else [])
    if files["library"]:
        corpus.run([*command, "-dylib", "-install_name", "@rpath/liblibrary.dylib", *files["library"], "-lSystem",
                    "-o", "liblibrary.dylib"], out)
        inputs += ["liblibrary.dylib", "-rpath", "@executable_path"]
    corpus.run([*command, *flags, *inputs, "-lSystem", "-o", "out"], out)
    return out, ["liblibrary.dylib"] if files["library"] else []


def check(seed, setup, root):
    r = random.Random(seed)
    where = root / str(seed)
    where.mkdir()
    kinds = generate(r, where)
    arch = "x86_64" if seed % 2 else "arm64"
    minimum = r.choice(["11.0", "13.0"])
    level = r.choice([["-O0"], ["-O1"], ["-O2", "-ffunction-sections"]])
    names = [f"{i}.c" for i in range(len(kinds))]
    corpus.run(["clang", f"--target={arch}-apple-macos{minimum}", "-w", "-fwrapv", *level, "-c", *names], where)
    if "archive" in kinds:
        corpus.run(["llvm-ar", "rcs", "libarchive.a", *(f"{i}.o" for i, k in enumerate(kinds) if k == "archive")], where)
    flags = [f for f in ("-dead_strip", "-x", "-dead_strip_dylibs") if r.random() < .4]
    results = {}
    for linker in LINKERS:
        out, libraries = build(linker, where, kinds, arch, minimum, flags)
        results[linker] = setup.start(corpus.Program("random", "", [], libraries=libraries), arch, out)
    printed, _, error = results["lld"]
    if error or not printed or printed.count("\n") != len(kinds):
        raise corpus.Failure(f"seed {seed} does not run with LLD: {results['lld']}")
    if results["lean"] != results["lld"]:
        raise corpus.Failure(f"seed {seed} for {arch} with {flags}: {results}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("seeds", type=int, nargs="*", default=[0, 80])
    first, last = parser.parse_args().seeds
    with tempfile.TemporaryDirectory() as temporary, ThreadPoolExecutor() as pool:
        root = Path(temporary).resolve()
        (root / "setup").mkdir()
        setup = corpus.Setup(root / "setup", argparse.Namespace(clang="clang"))
        for job in [pool.submit(check, seed, setup, root) for seed in range(first, last)]:
            try:
                job.result()
            except corpus.Failure as error:
                sys.exit(str(error))
    print(f"{last - first} random programs behave as with LLD")


if __name__ == "__main__":
    main()
