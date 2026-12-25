"""Change which files have a copy of an inline function, at random, and compare each incremental link with a full one.

FirstCopy.lean says which copy of a COMDAT group a patch may keep: the first one, or one that is equal. Here seven files
share five inline functions, with different bodies, and up to three files change at once. The program prints what each
function returns, so another copy or a stale address shows. `changed_names.py` has the other kinds of names and outputs.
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

FILES, FUNCTIONS, MEMBERS = 7, 5, 3


def source(file, has, uses, value):
    """`has` gives each inline function its value and the one that it calls. `f{file}` calls those in `uses`."""
    text = [f"int g{i}();" for i in range(FUNCTIONS) if i not in has]
    text += [f"__attribute__((noinline)) inline int g{i}();" for i in sorted(has)]
    for i, (result, callee) in sorted(has.items()):
        more = f" + 10 * g{callee}()" if callee is not None and callee > i else ""
        text.append(f"inline int g{i}() {{ return {result}{more}; }}")
    calls = "".join(f" + {7 ** k} * g{i}()" for k, i in enumerate(uses))
    return "\n".join([*text, f"int f{file}() {{ return {value}{calls}; }}", ""])


class Objects:
    """Compiled sources. Most occur in many programs."""

    def __init__(self, directory):
        self.directory, self.known = directory, {}

    def of(self, text):
        if text not in self.known:
            path = self.directory / f"{len(self.known)}.cc"
            path.write_text(text)
            subprocess.run(["g++", "-w", "-O1", "-fPIE", "-ffunction-sections", "-c", path, "-o", path.with_suffix(".o")], check=True)
            self.known[text] = path.with_suffix(".o")
        return self.known[text]


class Program:
    def __init__(self, seed, linker, objects, directory):
        self.random, self.objects, self.directory = random.Random(seed), objects, directory
        choice = self.random.choice
        self.mode, self.collect, self.archive = choice(["bfd", "lld"]), choice([True, False]), choice([True, False, False])
        self.values = choice([1, 2, 2, 3])
        # With few values many functions are the same, so that this folds them.
        self.fold = self.random.random() < .3
        (directory / f"ld.{self.mode}").symlink_to(linker.resolve())
        self.files = [{i: self.body() for i in range(FUNCTIONS) if self.random.random() < .45} for _ in range(FILES)]
        self.uses, self.value = [self.used(has) for has in self.files], [1] * FILES

    def body(self):
        return self.random.randint(1, self.values), self.random.choice([None, None, *range(FUNCTIONS)])

    def used(self, has):
        return sorted(self.random.sample(sorted(has), self.random.randint(0, len(has))))

    def edit(self):
        for file in self.random.sample(range(FILES), self.random.choice([1, 1, 2, 2, 3])):
            has = self.files[file]
            for _ in range(self.random.randint(1, 2)):
                kind, i = self.random.random(), self.random.randrange(FUNCTIONS)
                if kind < .35:
                    has[i] = self.body()
                elif kind < .6:
                    has.pop(i, None)
                elif kind < .8:
                    self.value[file] = self.random.randint(1, 9)
                elif kind < .9:
                    has.update({i: self.body() for i in has})
                else:
                    has.update({i: other[i] for other in [self.random.choice(self.files)] if i in other})
            self.uses[file] = self.used(has)

    def write(self):
        shutil.copy(self.objects.of("".join(["#include <cstdio>\n", *(f"int f{i}();\n" for i in range(FILES)), "int main() {\n",
                                             *(f'  printf("%d ", f{i}());\n' for i in range(FILES)), "}\n"])), self.directory / "main.o")
        for file, has in enumerate(self.files):
            # A function that calls one of another file would be undefined without it.
            has = {i: (value, callee if callee in has else None) for i, (value, callee) in has.items()}
            text = source(file, has, self.uses[file], self.value[file])
            shutil.copy(self.objects.of(text), self.directory / f"{file}.o")
        if self.archive:
            (self.directory / "libx.a").unlink(missing_ok=True)
            subprocess.run(["ar", "rcsD", "libx.a", *(f"{i}.o" for i in range(FILES - MEMBERS, FILES))], cwd=self.directory, check=True)

    def link(self, out, cache):
        objects = [f"{i}.o" for i in range(FILES - (MEMBERS if self.archive else 0))]
        options = ["--no-fork", *["--gc-sections"] * self.collect, *["--icf=all"] * self.fold, *["--incremental", "--stats"] * (cache != "0")]
        command = ["g++", "-B.", f"-fuse-ld={self.mode}", "-pie", "main.o", *objects, *["libx.a"] * self.archive, "-o", out,
                   "-Wl," + ",".join(options)]
        environment = os.environ | {"BALD_CACHE": cache, "BALD_INTERNAL_REPLACE_SPACING": "0"}
        done = subprocess.run(command, cwd=self.directory, env=environment, capture_output=True, text=True)
        if done.returncode:
            raise AssertionError(f"the link failed: {done.stderr}")
        ran = subprocess.run([self.directory / out], capture_output=True, text=True)
        route = re.search(r"bald: (patch|replace|null)-link:", done.stderr)
        return (ran.stdout, ran.returncode), route[1] if route else "full"


def check(seed, steps, linker, objects, keep):
    """The kinds of links that the program had, and what went wrong."""
    routes = []
    with tempfile.TemporaryDirectory(prefix="changed-copies-") as directory:
        program = Program(seed, linker, objects, Path(directory))
        for step in range(steps):
            if step:
                program.edit()
            program.write()
            try:
                patched, route = program.link("out", f"{directory}/cache")
                fresh, _ = program.link("fresh", "0")
                routes.append(route)
                if patched != fresh:
                    raise AssertionError(f"the program printed {patched}, and that of a full link {fresh}")
            except AssertionError as error:
                if keep:
                    shutil.copytree(directory, keep / str(seed), symlinks=True)
                return routes, f"seed {seed} after {routes}: {error}"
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
    with tempfile.TemporaryDirectory(prefix="changed-copies-objects-") as directory, ThreadPoolExecutor(arguments.jobs) as pool:
        def run(job):
            objects = Path(directory) / str(job)
            objects.mkdir()
            objects = Objects(objects)
            return [check(seed, arguments.steps, arguments.linker, objects, arguments.keep) for seed in seeds[job::arguments.jobs]]
        results = [result for results in pool.map(run, range(arguments.jobs)) for result in results]
    routes = Counter(route for links, _ in results for route in links)
    failures = [failure for _, failure in results if failure]
    print("\n".join(failures) or f"{len(seeds)} programs: {dict(routes)}")
    if failures or routes["replace"] < sum(routes.values()) // 3:
        raise SystemExit("an incremental link differs from a full one" if failures else "too few links were patched")


if __name__ == "__main__":
    main()
