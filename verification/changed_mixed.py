"""Change what inline, weak and strong functions call, at random, and compare each incremental link with a full one.

Here everything that keeps a function meets: nine functions that call imports or each other, some of them inline and so
in several files, weak in two files or strong in one. Tables hold some of them, some throw, some files have a constructor
or are in an archive. `changed_long.py` runs these programs too.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile

FUNCTIONS, FILES = 9, 6
IMPORTS = ['strverscmp("a", "a")', 'strcoll("a", "a")', '(int)strcspn("a", "a")', "abs(x)", "toupper(x)", '(int)strspn("ab", "a")', "ffs(x)"]
HEADERS = "".join(f"#include <{name}>\n" for name in ["cstdio", "cstring", "strings.h", "cstdlib", "cctype"]) + "struct E { int v; };\n"
MARKS = {"inline": "inline __attribute__((noinline))", "weak": "__attribute__((weak, noinline))", "strong": "__attribute__((noinline))"}


class Program:
    def __init__(self, seed, linker, objects, directory):
        self.random, self.objects, self.directory = random.Random(seed), objects, directory
        choice, likely, sample = self.random.choice, lambda chance: self.random.random() < chance, self.random.sample
        self.mode, self.kind, self.archive = choice(["bfd", "lld"]), choice(["-pie", "-pie", "-no-pie", "-shared"]), likely(.3)
        self.options = ["--hash-style=gnu"] + ["--gc-sections"] * likely(.8) + choice([[], ["--icf=all"], ["--icf=safe"]])
        self.options += ["-z", "now"] * likely(.2) + ["-E"] * likely(.15)
        (directory / f"ld.{self.mode}").symlink_to(linker.resolve())
        self.kinds = [choice(["inline", "inline", "weak", "strong"]) for _ in range(FUNCTIONS)]
        # The file with a strong definition, and those with a weak one.
        self.home, self.weak = [self.random.randrange(FILES) for _ in range(FUNCTIONS)], [set(sample(range(FILES), 2)) for _ in range(FUNCTIONS)]
        self.bodies = [self.body(i) for i in range(FUNCTIONS)]
        self.uses, self.value = [self.used() for _ in range(FILES)], [0] * FILES
        self.table, self.constructor = [likely(.3) for _ in range(FILES)], [likely(.15) for _ in range(FILES)]
        # Strong functions in a section with an identifier for a name. A link keeps the place of such sections.
        self.named = [likely(.15) for _ in range(FUNCTIONS)]
        self.main = sample(range(FILES), 3)

    def body(self, i):
        """What a function adds, the import and the function that it calls, and whether it can throw."""
        choice = self.random.choice
        return self.random.randrange(3), choice([None, None, *IMPORTS]), choice([None, None, *range(i + 1, FUNCTIONS)]), self.random.random() < .12

    def used(self):
        return sorted(self.random.sample(range(FUNCTIONS), self.random.randint(0, 3)))

    def edit(self):
        for _ in range(self.random.choice([1, 1, 1, 2])):
            kind, file, i = self.random.random(), self.random.randrange(FILES), self.random.randrange(FUNCTIONS)
            if kind < .4:
                self.uses[file] = self.used()
            elif kind < .55:
                self.value[file] = self.random.randrange(5)
            elif kind < .75:
                self.main = self.random.sample(range(FILES), self.random.randint(1, FILES))
            elif kind < .85:
                self.bodies[i] = self.body(i)
            elif kind < .9:
                self.weak[i] = set(self.random.sample(range(FILES), self.random.randint(1, 3)))
            elif kind < .95:
                self.table[file] = not self.table[file]
            else:
                self.kinds[i] = self.random.choice(["inline", "weak", "strong"])

    def definition(self, i):
        value, import_, callee, throws = self.bodies[i]
        result = f"{value}" + (f" + {import_}" if import_ else "") + (f" + 3 * f{callee}(x)" if callee is not None else "")
        section = '__attribute__((section("named"))) ' * (self.named[i] and self.kinds[i] == "strong")
        return f"{section}{MARKS[self.kinds[i]]} int f{i}(int x) {{ {'if (x == 77) throw E{x}; ' * throws}return {result}; }}\n"

    def source(self, file):
        needed = set(self.uses[file])
        defined = {i for i in range(FUNCTIONS) if self.kinds[i] == "strong" and self.home[i] == file or self.kinds[i] == "weak" and file in self.weak[i]}
        # A file has each inline function that it calls, and what those call.
        for i in range(FUNCTIONS):
            if (i in defined or i in needed and self.kinds[i] == "inline") and self.bodies[i][2] is not None:
                needed.add(self.bodies[i][2])
        defined |= {i for i in needed if self.kinds[i] == "inline"}
        text = "".join(f"{'inline ' * (self.kinds[i] == 'inline')}int f{i}(int);\n" for i in sorted(needed | defined))
        text += "".join(self.definition(i) for i in sorted(defined))
        body = "".join(f" r = r * 5 + f{i}(r & 7);" for i in self.uses[file])
        if self.table[file] and self.uses[file]:
            text += f"static int (*const table{file}[])(int) = {{{', '.join(f'f{i}' for i in self.uses[file])}}};\n"
            body = f" for (auto *p : table{file}) r = r * 5 + p(r & 7);"
        if self.constructor[file]:
            text += f"static int c{file};\n__attribute__((constructor)) static void k{file}() {{ c{file} = {self.value[file]} + 1; }}\n"
        start = f"{self.value[file]}" + f" + c{file}" * self.constructor[file]
        return f"{HEADERS}{text}int u{file}() {{ int r = {start}; try {{{body} }} catch (E &e) {{ r = e.v; }} return r; }}\n"

    def compile(self, text, out):
        key = {"-shared": "-fPIC", "-pie": "-fPIE"}.get(self.kind, "-fno-pic"), text
        if key not in self.objects:
            path = self.objects["directory"] / f"{len(self.objects)}.cc"
            path.write_text(text)
            subprocess.run(["g++", "-w", "-O1", key[0], "-fno-builtin", "-ffunction-sections", "-fdata-sections", "-c", path,
                            "-o", path.with_suffix(".o")], check=True)
            self.objects[key] = path.with_suffix(".o")
        shutil.copy(self.objects[key], self.directory / out)

    def write(self):
        for file in range(FILES):
            self.compile(self.source(file), f"{file}.o")
        shown = "".join(f' printf("%d ", u{file}());' for file in self.main)
        start = "int go();\nint main() { return go(); }\n"
        self.compile("#include <cstdio>\n" + "".join(f"int u{file}();\n" for file in range(FILES)) + start * (self.kind != "-shared") +
                     f"int go() {{{shown} return 0; }}\n", "main.o")
        self.compile(start, "start.o")
        if self.archive:
            (self.directory / "libx.a").unlink(missing_ok=True)
            subprocess.run(["ar", "rcsD", "libx.a", "4.o", "5.o"], cwd=self.directory, check=True)

    def run(self, *command, **more):
        return subprocess.run(command, cwd=self.directory, capture_output=True, text=True, **more)

    def link(self, out, cache):
        """What the program prints, its exit status and its dynamic symbols, or that the link failed, and its kind."""
        options = [*self.options, "--no-fork", *["--incremental", "--stats"] * (cache != "0")]
        objects = ["main.o", "0.o", "1.o", "2.o", "3.o", *(["libx.a"] if self.archive else ["4.o", "5.o"])]
        done = self.run("g++", "-B.", f"-fuse-ld={self.mode}", self.kind, *objects, "-Wl," + ",".join(options), "-o", out,
                        env=os.environ | {"BALD_CACHE": cache, "BALD_INTERNAL_REPLACE_SPACING": "0"})
        route = re.search(r"bald: (patch|replace|null)-link:", done.stderr)
        route = route[1] if route else "full"
        if done.returncode:
            return "no program", route
        program = out
        if self.kind == "-shared":
            program = f"start-{out}"
            ran = self.run("g++", "start.o", f"./{out}", "-o", program, "-Wl,-rpath,$ORIGIN,--unresolved-symbols=ignore-all")
            if ran.returncode:
                raise SystemExit(ran.stderr)
        ran = self.run(f"./{program}")
        rows = [row.split() for row in self.run("readelf", "--dyn-syms", "-W", out).stdout.splitlines()]
        symbols = sorted((*row[3:6], row[6] == "UND", row[7].split("@")[0]) for row in rows if len(row) >= 8 and row[0] != "Num:")
        return (ran.stdout, ran.returncode, symbols), route


def same(patched, fresh):
    """A patch can keep more dynamic symbols than a full link (link-cache.md, `Spare`)."""
    if "no program" in (patched, fresh):
        return patched == fresh
    return patched[:2] == fresh[:2] and all(symbol in patched[2] for symbol in fresh[2])


def check(seed, steps, linker, objects, keep):
    """The kinds of links that the program had, and what went wrong."""
    routes = []
    with tempfile.TemporaryDirectory(prefix="changed-mixed-") as directory:
        program = Program(seed, linker, objects, Path(directory))
        for step in range(steps):
            if step:
                program.edit()
            program.write()
            patched, route = program.link("out", f"{directory}/cache")
            fresh, _ = program.link("fresh", "0")
            routes.append(route)
            if not same(patched, fresh):
                if keep:
                    shutil.copytree(directory, keep / str(seed), symlinks=True)
                command = f"{program.kind} {program.mode} {program.options}"
                return routes, f"seed {seed} ({command}) after {routes}:\n  incremental: {patched}\n  full: {fresh}"
    return routes, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--first", type=int, default=0, help="the first seed")
    parser.add_argument("--programs", type=int, default=40)
    parser.add_argument("--steps", type=int, default=12)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--keep", type=Path, help="copy the files of a failure here")
    arguments = parser.parse_args()
    seeds = range(arguments.first, arguments.first + arguments.programs)
    with tempfile.TemporaryDirectory(prefix="changed-mixed-objects-") as directory, ThreadPoolExecutor(arguments.jobs) as pool:
        def run(job):
            objects = {"directory": Path(directory) / str(job)}
            objects["directory"].mkdir()
            return [check(seed, arguments.steps, arguments.linker, objects, arguments.keep) for seed in seeds[job::arguments.jobs]]
        results = [result for results in pool.map(run, range(arguments.jobs)) for result in results]
    routes = Counter(route for links, _ in results for route in links)
    failures = [failure for _, failure in results if failure]
    print("\n".join(failures) or f"{len(seeds)} programs: {dict(routes)}")
    if failures or routes["replace"] < sum(routes.values()) // 8:
        raise SystemExit("an incremental link differs from a full one" if failures else "too few links were patched")


if __name__ == "__main__":
    main()
