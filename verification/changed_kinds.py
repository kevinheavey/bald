"""Change how files define or use names, at random, and compare each incremental link with a full one.

ChangedNames.lean says that a patch gives each name the meaning that a full link gives it. `changed_names.py` tests that
with functions and tables, and `changed_copies.py` with inline functions. Here a name is a variable, a thread-local
variable or a function. A file defines it as strong, weak, common or an alias, refers to it strongly or weakly, or has
nothing of it. A library and an archive can have it too. The program prints the value that each file sees, also through
pointers and after writes. A file with an alias also reads its own definition by the local name, whichever definition wins.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import tempfile

FILES, NAMES = 5, 8
KINDS = ["data", "data", "tls", "function", "function", "data", "function", "data"]
DEFINITIONS = ("strong", "weak", "common", "alias", "weak alias")


@dataclass
class File:
    # Of each name how the file has it, its value and its visibility.
    names: dict = field(default_factory=dict)
    read: set = field(default_factory=set)
    written: set = field(default_factory=set)
    pointed: set = field(default_factory=set)
    local: set = field(default_factory=set)
    padding: int = 0

    def defines(self, name):
        return name in self.names and self.names[name][0] in DEFINITIONS


def declaration(name, how, value, visibility):
    """The C text that defines or declares a name."""
    marks = [f'visibility("{visibility}")'] * bool(visibility) + ["weak"] * (how in ("weak", "weak alias", "weak reference"))
    marks += [f'alias("l{name}")'] * (how in ("alias", "weak alias"))
    marks = f"__attribute__(({', '.join(marks)})) " if marks else ""
    if KINDS[name] == "function":
        body = f"(void) {{ return {value}; }}"
        if "alias" in how:
            return f"static __attribute__((noinline)) int l{name}{body}\n{marks}int n{name}(void);"
        return f"{marks}__attribute__((noinline)) int n{name}{body if how in DEFINITIONS else '(void);'}"
    kind = "__thread int" if KINDS[name] == "tls" else "int"
    if "alias" in how:
        return f"static {kind} l{name} = {value};\nextern {marks}{kind} n{name};"
    if how in ("reference", "weak reference"):
        return f"extern {marks}{kind} n{name};"
    # A third of the values are zero, so that the variable has no bytes in the file.
    return f"{marks}{kind} n{name}" + ("" if how == "common" else f" = {value if value % 3 else 0}") + ";"


def source(number, file):
    text, body = ["void say(int file, int name, int value);"], [*['  __asm__ volatile("nop");'] * file.padding]
    for name, (how, value, visibility) in sorted(file.names.items()):
        text.append(declaration(name, how, value, visibility))
        function, thread_local = KINDS[name] == "function", KINDS[name] == "tls"
        use = f"n{name}()" if function else f"n{name}"
        if name not in file.read or how == "weak reference" and thread_local:
            continue
        if how == "weak reference":
            body.append(f"  say({number}, {name}, &n{name} ? {use} : -1);")
            continue
        body.append(f"  say({number}, {name}, {use});")
        if name in file.written and not function:
            body.append(f"  n{name} += {number + 1};")
        if name in file.pointed and not thread_local:
            text.append(f"int (*volatile q{name})(void) = n{name};" if function else f"int *volatile q{name} = &n{name};")
            text[-1] = "static " + text[-1]
            body.append(f"  say({number}, {name}, {f'q{name}()' if function else f'*q{name}'} + 100);")
        if "alias" in how and name in file.local:
            body.append(f"  say({number}, {name}, {f'l{name}()' if function else f'l{name}'} + 200);")
    return "\n".join([*text, f"void run{number}(void) {{", *body, "}", ""])


class Program:
    def __init__(self, seed, linker, objects, directory):
        self.random, self.objects, self.directory = random.Random(seed), objects, directory
        choice, likely = self.random.choice, lambda chance: self.random.random() < chance
        self.kind, self.mode = choice(["-pie", "-pie", "-no-pie", "-static", "-shared"]), choice(["bfd", "lld"])
        self.archive, self.commons = likely(.3), likely(.1)
        self.options = ["--gc-sections"] * likely(.5) + ["-E"] * likely(.2) + ["-z", "now"] * likely(.2)
        self.options += ["--icf=all"] * likely(.2) + ["-Bsymbolic"] * (self.kind == "-shared" and likely(.3))
        self.code = {"-shared": "-fPIC", "-pie": "-fPIE"}.get(self.kind, "-fno-pic")
        self.library = {} if self.kind == "-static" else {i: self.random.randint(1, 99) for i in range(NAMES) if likely(.35)}
        (directory / f"ld.{self.mode}").symlink_to(linker.resolve())
        self.files = [File() for _ in range(FILES)]
        for file in self.files:
            for name in range(NAMES):
                if likely(.5):
                    self.change(file, name)
        self.complete()
        self.prepare()

    def change(self, file, name):
        """Give a file another definition of a name, or another reference to it."""
        strong = any(other is not file and other.names.get(name, " ")[0] in ("strong", "alias") for other in self.files)
        kinds = ["reference"] * 4 + ["weak reference", "weak", "weak", "weak alias"] + ["common"] * self.commons
        # A second strong definition is an error, which a patch has to report as well.
        if not strong or self.random.random() < .03:
            kinds += ["strong"] * 3 + ["alias"]
        visibility = file.names.get(name, ("", 0, ""))[2]
        if self.random.random() < .03:
            visibility = self.random.choice(["", "hidden", "protected"])
        file.names[name] = self.random.choice(kinds), self.random.randint(1, 99), visibility
        for uses, chance in [(file.read, .8), (file.written, .2), (file.pointed, .25), (file.local, .5)]:
            (uses.add if self.random.random() < chance else uses.discard)(name)

    def complete(self):
        """Define most of the names that nothing defines, since the full link would only report them."""
        for name in range(NAMES):
            if name not in self.library and self.random.random() < .97 and not any(file.defines(name) for file in self.files):
                file = self.random.choice(self.files)
                file.names[name] = "strong", self.random.randint(1, 99), ""

    def edit(self):
        for file in self.random.sample(self.files, self.random.choice([1, 1, 1, 2, 2, 3])):
            for _ in range(self.random.choice([1, 1, 2])):
                name, kind, other = self.random.randrange(NAMES), self.random.random(), self.random.choice(self.files)
                if kind < .45:
                    self.change(file, name)
                elif kind < .6:
                    file.names.pop(name, None)
                elif kind < .75:
                    file.padding = self.random.randint(0, 40)
                elif name in file.names and kind < .9:
                    how, _, visibility = file.names[name]
                    file.names[name] = how, self.random.randint(1, 99), visibility
                elif name in file.names and other is not file:
                    other.names[name] = file.names.pop(name)
                    other.read.add(name)
        self.complete()

    def compile(self, text, out):
        key = self.code, text
        if key not in self.objects:
            path = self.objects["directory"] / f"{len(self.objects)}.c"
            path.write_text(text)
            subprocess.run(["gcc", "-w", "-O1", "-fcommon", self.code, "-ffunction-sections", "-fdata-sections", "-c", path,
                            "-o", path.with_suffix(".o")], check=True)
            self.objects[key] = path.with_suffix(".o")
        shutil.copy(self.objects[key], self.directory / out)

    def prepare(self):
        """The files that stay."""
        text = ["int printf(const char *, ...);", *(f"void run{i}(void);" for i in range(FILES)),
                'void say(int file, int name, int value) { printf("%d.%d=%d ", file, name, value); }',
                "int go(void) {", *(f"  run{i}();" for i in range(FILES)), "  return 0;", "}"]
        start = "int go(void);\nint main(void) { return go(); }\n"
        self.compile("\n".join(text + [start] * (self.kind != "-shared")), "main.o")
        self.compile(start, "start.o")
        if self.library:
            text = [f"int n{i}(void) {{ return {value}; }}" if KINDS[i] == "function" else
                    f"{'__thread ' * (KINDS[i] == 'tls')}int n{i} = {value};" for i, value in self.library.items()]
            (self.directory / "libs.c").write_text("\n".join(text) + "\n")
            subprocess.run(["gcc", "-shared", "-fPIC", "libs.c", "-o", "libs.so"], cwd=self.directory, check=True)
        self.shared = ["./libs.so"] * bool(self.library)

    def write(self):
        for number, file in enumerate(self.files):
            self.compile(source(number, file), f"{number}.o")
        if self.archive:
            (self.directory / "libx.a").unlink(missing_ok=True)
            subprocess.run(["ar", "rcsD", "libx.a", "3.o", "4.o"], cwd=self.directory, check=True)

    def run(self, *command, **more):
        return subprocess.run(command, cwd=self.directory, capture_output=True, text=True, **more)

    def link(self, out, cache):
        """What the program prints, its libraries and its dynamic symbols, or only that the link failed, and its kind."""
        options = [*self.options, "-rpath", "$ORIGIN", "--no-fork", *["--incremental", "--stats"] * (cache != "0")]
        objects = ["main.o", "0.o", "1.o", "2.o", *(["libx.a"] if self.archive else ["3.o", "4.o"]), *self.shared]
        done = self.run("gcc", "-B.", f"-fuse-ld={self.mode}", self.kind, *objects, "-Wl," + ",".join(options), "-o", out,
                        env=os.environ | {"BALD_CACHE": cache, "BALD_INTERNAL_REPLACE_SPACING": "0"})
        route = re.search(r"bald: (patch|replace|null)-link:", done.stderr)
        route = route[1] if route else "full"
        if done.returncode:
            return "no program", route
        program = out
        if self.kind == "-shared":
            program = f"start-{out}"
            ran = self.run("gcc", "start.o", f"./{out}", *self.shared, "-o", program, "-Wl,-rpath,$ORIGIN,--unresolved-symbols=ignore-all")
            if ran.returncode:
                raise SystemExit(ran.stderr)
        ran = self.run(f"./{program}")
        needed = re.findall(r"NEEDED.*\[(.*)\]", self.run("readelf", "-dW", out).stdout)
        rows = [row.split() for row in self.run("readelf", "--dyn-syms", "-W", out).stdout.splitlines()]
        # Kind, binding, visibility, whether the file defines it, and the name.
        symbols = [(*row[3:6], row[6] == "UND", row[7].split("@")[0]) for row in rows if len(row) >= 8 and re.match(r"n\d|run\d|go|say", row[7])]
        return (ran.stdout, ran.returncode, sorted(needed), sorted(symbols)), route


def check(seed, steps, linker, objects, keep):
    """The kinds of links that the program had, and what went wrong."""
    routes = []
    with tempfile.TemporaryDirectory(prefix="changed-kinds-") as directory:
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
    with tempfile.TemporaryDirectory(prefix="changed-kinds-objects-") as directory, ThreadPoolExecutor(arguments.jobs) as pool:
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
