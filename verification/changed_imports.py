"""Change what functions call, at random, and compare each incremental link with a full one.

A name of a library stays bound as long as a function that a full link keeps calls it. An edit can take away what kept
that function, so that a patch has to find what else keeps it. Here most functions never change, some are weak, and many
have the same body, so that `--icf` folds them. Users call the functions, and `main` calls some of the users. The program
prints what the users return, and the imports have to be those of a full link.

A user or `main` can also have a weak copy of a function, which it calls by a local name. So the link keeps that copy even if
another definition wins. A user can have a constructor too, which runs also if nothing calls the user.

The output is a program, or a library with a small program that loads it. Such a library exports everything, or only `run`
by a version script or since the other names are hidden. In some programs, some files have all their functions in one section.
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

FUNCTIONS, DEEPER, USERS = 5, 3, 3
IMPORTS = ['strverscmp("a", "a")', 'strcoll("a", "a")', '(int)strcspn("a", "a")', "abs(x)", "toupper(x)"]
HEADERS = "#define _GNU_SOURCE\n#include <stdio.h>\n#include <string.h>\n#include <stdlib.h>\n#include <ctype.h>\n"
DECLARED = "".join(f"int f{i}(int);\n" for i in range(FUNCTIONS)) + "".join(f"int d{i}(int);\n" for i in range(DEEPER))


class Program:
    def __init__(self, seed, linker, objects, directory):
        self.random, self.objects, self.directory = random.Random(seed), objects, directory
        self.mode = self.random.choice(["bfd", "lld"])
        self.options = ["--gc-sections", *self.random.choice([[], ["--icf=all"], ["--icf=all"], ["--icf=safe"]])]
        # How the output is linked, how its files are compiled, and more options.
        self.kind, self.code, more = self.random.choice([("-pie", ["-fPIE"], []), ("-pie", ["-fPIE"], []), ("-no-pie", ["-fno-pie"], []),
            ("-pie", ["-fPIE"], ["-E"]), ("-shared", ["-fPIC"], ["--version-script=only-run"]), ("-shared", ["-fPIC"], []),
            ("-shared", ["-fPIC", "-fvisibility=hidden"], []), ("-shared", ["-fPIC"], ["-Bsymbolic"])])
        self.options += more
        (directory / "only-run").write_text("{ global: run; local: *; };\n")
        (directory / f"ld.{self.mode}").symlink_to(linker.resolve())
        self.functions = [self.function() for _ in range(FUNCTIONS)]
        self.deeper = [self.random.randrange(2) for _ in range(DEEPER)]
        self.users = [self.some(FUNCTIONS, 3) for _ in range(USERS)]
        self.main, self.own, self.shown, self.start = self.some(FUNCTIONS, 2), self.some(len(IMPORTS), 2), [0, 1, 2], 0
        self.together = {name for name in ["main", *(f"u{i}" for i in range(USERS))] if self.random.random() < self.random.choice([0, .5])}
        self.copies = {name: self.copy() for name in ["main", *(f"u{i}" for i in range(USERS))]}
        self.constructors = [self.constructor() for _ in range(USERS)]
        self.files = ["main", *(f"f{i}" for i in range(FUNCTIONS)), *(f"d{i}" for i in range(DEEPER)), *(f"u{i}" for i in range(USERS))]
        self.random.shuffle(self.files)

    def some(self, among, most):
        return self.random.sample(range(among), self.random.randint(0, most))

    def copy(self):
        """The function that a file has a copy of, what the copy calls and its import, or None."""
        if self.random.random() < .6:
            return None
        return self.random.randrange(FUNCTIONS), self.random.choice([None, 0, 1, 2]), self.random.randrange(len(IMPORTS))

    def constructor(self):
        """The function that a user calls at the start, by a constructor that is local or not, or None."""
        return None if self.random.random() < .7 else (self.random.randrange(FUNCTIONS), self.random.choice(["static ", ""]))

    def copied(self, name):
        """The text of the copy, and the call of it."""
        if not self.copies[name]:
            return "", ""
        function, deeper, import_ = self.copies[name]
        calls = f" + d{deeper}(x)" if deeper is not None else ""
        return (f"__attribute__((weak, noinline)) int f{function}(int x) {{ return {IMPORTS[import_]} + 7{calls}; }}\n"
                f'static int copy(int) __attribute__((alias("f{function}")));\n', " r = r * 3 + copy(r & 7);")

    def function(self):
        """What a function adds, whether it is weak, and what it calls."""
        return self.random.randrange(2), self.random.random() < .4, self.random.choice([None, 0, 1])

    def edit(self):
        kind = self.random.randrange(6)
        if kind < 3:
            self.start += self.random.randrange(2)
            self.own = self.some(len(IMPORTS), 2)
            self.copies["main"] = self.copy()
            self.shown = self.random.sample(range(USERS), self.random.randint(1, USERS))
        elif kind == 3:
            self.main = self.some(FUNCTIONS, 2)
        elif kind == 4:
            user = self.random.randrange(USERS)
            self.users[user], self.copies[f"u{user}"] = self.some(FUNCTIONS, 3), self.copy()
            self.constructors[user] = self.constructor()
        else:
            self.functions[self.random.randrange(FUNCTIONS)] = self.function()

    def sources(self):
        for i, (add, weak, deeper) in enumerate(self.functions):
            calls = f" + d{deeper}(x)" if deeper is not None else ""
            yield f"f{i}", f"{'__attribute__((weak)) ' * weak}int f{i}(int x) {{ return toupper(x) + {add}{calls}; }}"
        for i, import_ in enumerate(self.deeper):
            yield f"d{i}", f"int d{i}(int x) {{ return {IMPORTS[import_]} + 1; }}"
        calls = lambda functions: "".join(f" r = r * 3 + f{i}(r & 7);" for i in functions)
        for i, functions in enumerate(self.users):
            text, call = self.copied(f"u{i}")
            if self.constructors[i]:
                function, local = self.constructors[i]
                text += f'{local}__attribute__((constructor)) void start{i}(void) {{ printf("(%d)", f{function}(3)); }}\n'
            yield f"u{i}", f"{text}int u{i}(void) {{ int r = 0;{call}{calls(functions)} return r; }}"
        own = "".join(f' if (x > 9) printf("%d", {IMPORTS[i]});' for i in self.own)
        shown = "".join(f' printf(" %d", u{i}());' for i in self.shown)
        text, call = self.copied("main")
        yield "main", text + "".join(f"int u{i}(void);\n" for i in range(USERS)) + (
            f'{"__attribute__((visibility(\"default\"))) int run" if self.kind == "-shared" else "int main"}(int x, char **words) {{ int r = {self.start};{call}{calls(self.main)}{own} printf("%d", r);{shown} return 0; }}')

    def compile(self, text, out):
        sections = ["-fno-function-sections"] if out.removesuffix(".o") in self.together else ["-ffunction-sections"]
        key = *self.code, *sections, text
        if key not in self.objects:
            path = self.objects["directory"] / f"{len(self.objects)}.c"
            path.write_text(text)
            subprocess.run(["gcc", "-w", "-O1", *self.code, "-fno-builtin", *sections, "-fdata-sections", "-c", path,
                            "-o", path.with_suffix(".o")], check=True)
            self.objects[key] = path.with_suffix(".o")
        shutil.copy(self.objects[key], self.directory / out)

    def write(self):
        for name, text in self.sources():
            self.compile(f"{HEADERS}{DECLARED}{text}\n", f"{name}.o")
        self.compile("int run(int, char **);\nint main(int x, char **words) { return run(x, words); }\n", "start.o")

    def run(self, *command, **more):
        return subprocess.run(command, cwd=self.directory, capture_output=True, text=True, **more)

    def link(self, out, cache):
        """What the program prints and imports, and the kind of link."""
        options = [*self.options, "--no-fork", *["--incremental", "--stats"] * (cache != "0")]
        done = self.run("gcc", "-B.", f"-fuse-ld={self.mode}", self.kind, *(f"{name}.o" for name in self.files), "-Wl," + ",".join(options),
                        "-o", out, env=os.environ | {"BALD_CACHE": cache, "BALD_INTERNAL_REPLACE_SPACING": "0"})
        if done.returncode:
            raise SystemExit(done.stderr)
        route = re.search(r"bald: (patch|replace|null)-link:", done.stderr)
        program = out
        if self.kind == "-shared":
            program = f"start-{out}"
            ran = self.run("gcc", "start.o", f"./{out}", "-o", program, "-Wl,-rpath,$ORIGIN")
            if ran.returncode:
                raise SystemExit(ran.stderr)
        ran = self.run(f"./{program}")
        imports = sorted(row.split()[-1] for row in self.run("nm", "-D", "--undefined-only", out).stdout.splitlines())
        return (ran.stdout, ran.returncode, imports), route[1] if route else "full"


def check(seed, steps, linker, objects, keep):
    """The kinds of links that the program had, and what went wrong."""
    routes = []
    with tempfile.TemporaryDirectory(prefix="changed-imports-") as directory:
        program = Program(seed, linker, objects, Path(directory))
        for step in range(steps):
            if step:
                program.edit()
            program.write()
            patched, route = program.link("out", f"{directory}/cache")
            fresh, _ = program.link("fresh", "0")
            routes.append(route)
            if patched != fresh:
                if keep:
                    shutil.copytree(directory, keep / str(seed), symlinks=True)
                return routes, f"seed {seed} ({program.kind} {program.mode} {program.options}) after {routes}:\n  incremental: {patched}\n  full: {fresh}"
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
    with tempfile.TemporaryDirectory(prefix="changed-imports-objects-") as directory, ThreadPoolExecutor(arguments.jobs) as pool:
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
