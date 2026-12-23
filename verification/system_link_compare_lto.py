#!/usr/bin/env python3
"""Check links with link-time optimization, by GNU ld, LLD and Bald.

The compiler's native objects take the place of the files that it compiled. The
rest is a plain link, so `LinkReferenceCompare` and `SystemLinkCompareDebugMain`
check it. Neither says whether the compiler did its part: `bald-validate-lto`
checks which definitions the linker told it to use."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import itertools
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from link_reference_tools import driver_arguments, require, run
from system_link_compare_debug import flipped, section, symbol

MAIN = """
extern int putchar(int), native(int), scale(int);
int seen;
int main(void) { int v = native(scale(7)); seen = v; putchar(v); return v != 65 && v != 66; }
"""
# LLVM must not use its copy of `native`, since the linker found a strong one.
WEAK = "__attribute__((weak)) int native(int x) { return x; }\n"
SCALE = """
static __thread int calls;
int (*volatile hook)(int);
int scale(int x) { calls++; if (hook) return hook(x); return x*3+calls-DELTA; }
int unused(int x) { return scale(x)+7; }
"""
NATIVE = "extern int putchar(int);\nint native(int x) { return x < 0 ? putchar(x) : x+44; }\n"


class Case:
    """One link in its own directory. `delta` changes what the program prints."""

    def __init__(self, bench, where, cc, mode, who, archive, delta=1):
        self.bench, self.cc, self.mode, self.who, self.archive = bench, cc, mode, who, archive
        self.here = here = where/"-".join(map(str, (Path(cc).name, mode, who, archive, delta))).replace(" ", "_")
        here.mkdir()
        (here/"main.c").write_text(MAIN)
        (here/"scale.c").write_text((WEAK if mode != "gcc" else "")+SCALE.replace("DELTA", str(delta)))
        (here/"native.c").write_text(NATIVE)
        lto = "-flto" if mode == "gcc" else f"-flto={mode}"
        # GCC gives the debug information of an archive member a name that varies.
        self.flags = ["-O2", *([] if mode == "gcc" and archive else ["-g"])]
        self.run(cc, *self.flags, lto, "-c", "main.c", "scale.c")
        self.run(cc, *self.flags, "-c", "native.c")
        self.run("gcc-ar" if mode == "gcc" else "llvm-ar", "rcs", "libscale.a", "scale.o")
        files = ["main.o", "native.o", "libscale.a"] if archive else ["main.o", "scale.o", "native.o"]
        linker = bench[who]
        (here/"tools").mkdir()
        tool = here/"tools"/("ld.lld" if "lld" in who else "ld.bfd")
        tool.symlink_to(Path(linker).resolve())
        self.own = ["--no-incremental", "--no-fork"] if who.startswith("bald") else []
        options = [*self.flags, lto, "-pie", *files, "-Wl,--build-id=none", "-o", "app"]
        if mode == "gcc":
            # Only GCC's own wrapper can start its compiler again.
            (here/"tools/ld").write_text(f'#!/bin/sh\nexec "{tool}" {" ".join(self.own)} "$@"\n')
            (here/"tools/ld").chmod(0o755)
            self.run(cc, f"-B{here/'tools'}/", "-save-temps", *options)
        else:
            save = "-plugin-opt=save-temps" if who == "gnu" else "--save-temps"
            argv = self.arguments([f"-fuse-ld={'lld' if 'lld' in who else 'bfd'}", *options], plugin=True)
            self.run(str(tool), *self.own, *argv, save)
        shown = subprocess.run(["./app"], cwd=here, capture_output=True)
        require(shown.returncode == 0 and shown.stdout == bytes([66-delta]), (here.name, shown))
        self.objects = self.compiled()

    def run(self, *args):
        p = subprocess.run(args, cwd=self.here, text=True, capture_output=True, timeout=120)
        require(p.returncode == 0, (self.here.name, args, p.stdout, p.stderr))

    def arguments(self, options, plugin=False):
        here = os.path.abspath(self.here)
        argv = driver_arguments(self.cc, *[f"{here}/{o}" if o.endswith((".o", ".a")) else o for o in options])
        if plugin:
            return argv
        # The compiler's plugin has nothing left to do.
        return [a for i, a in enumerate(argv) if not a.startswith("-plugin") and (i == 0 or argv[i-1] != "-plugin")]

    def compiled(self):
        """Copies of the native objects in link order. The linkers' names for them vary."""
        if self.mode == "gcc":
            files = sorted(self.here.glob("app.ltrans*.ltrans.o"))+[self.here/f"{n}.o.debug.temp.o" for n in ("main", "scale") if "-g" in self.flags]
        else:
            files = sorted(self.here.glob("app.lto.*"), key=lambda p: ("scale" in p.name, p.name))
        require(len(files) == {"full": 1, "thin": 2, "gcc": 3 if "-g" in self.flags else 1}[self.mode], files)
        out = []
        for i, file in enumerate(files):
            out.append(f"compiled{i}.o")
            shutil.copy(file, self.here/out[-1])
        return out

    def command(self, objects=None):
        """The link as if someone had compiled its files before."""
        objects = objects or self.objects
        # LLD puts them behind all others. It cannot read those of GCC, and Bald leaves these in place.
        first = "lld" not in self.who or self.mode == "gcc"
        argv = self.arguments([*self.flags, "-pie", *(objects if first else []), "native.o", "-Wl,--build-id=none", "-o", "app"])
        argv += [] if first else [str(self.here.resolve()/o) for o in objects]
        return [*(["--flavor=ld.lld"] if self.who == "bald as lld" else []), *argv]


class Checker:
    def __init__(self, reference):
        folder = Path(reference).resolve().parent
        self.compare, self.debug = str(folder/"LinkReferenceCompare"), str(folder/"SystemLinkCompareDebugMain")
        self.accepted = self.rejected = 0

    def __call__(self, case, file="app", objects=None, wrong=False, debug=True):
        argv = case.command(objects)
        style = f"--linker={case.who if case.who in ('gnu', 'lld') else 'bald'}"
        tools = [([self.compare, file, *argv], "link-reference: ")]
        if debug:
            tools.append(([self.debug, style, file, *argv], "wrong "))
        for args, start in tools:
            p = subprocess.run(args, cwd=case.here, text=True, capture_output=True, timeout=300)
            what = (case.here.name, file, p.returncode, p.stdout, p.stderr, args)
            if wrong:
                require(p.returncode == 1 and p.stderr.startswith(start) and "unsupported" not in p.stderr and "no such file" not in p.stderr, what)
            else:
                require(p.returncode == 0 and not p.stderr, what)
        if wrong:
            self.rejected += 1
        else:
            self.accepted += 1


def check(checker, bench, where, clang, job):
    mode, who, archive = job
    cc = "gcc" if mode == "gcc" else clang
    case = Case(bench, where, cc, mode, who, archive)
    checker(case)
    data = (case.here/"app").read_bytes()
    bad = case.here/"bad"
    # A changed instruction.
    text = section(data, ".text")
    bad.write_bytes(flipped(data, text[4]+symbol(data, "main")[0]-text[3]))
    checker(case, "bad", wrong=True)
    # The objects of another link, whose only difference is one constant.
    other = Case(bench, where, cc, mode, who, archive, delta=0)
    checker(other)
    names = []
    for name in other.objects:
        names.append(f"other-{name}")
        shutil.copy(other.here/name, case.here/names[-1])
    checker(case, objects=names, wrong=True, debug=False)
    # The program of the other link, with the objects of this one.
    shutil.copy(other.here/"app", bad)
    checker(case, "bad", wrong=True, debug=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference")
    parser.add_argument("--bald", required=True, help="a Bald with the `lto` feature")
    parser.add_argument("--clang", default="clang")
    args = parser.parse_args()
    lld = run(args.clang, "-print-prog-name=ld.lld").strip()
    bench = {"gnu": "/usr/bin/ld.bfd", "lld": shutil.which(lld) or lld, "bald": args.bald, "bald as lld": args.bald}
    # LLD does not read what GCC writes.
    jobs = [j for j in itertools.product(("full", "thin", "gcc"), bench, (False, True)) if j[:2] != ("gcc", "lld")]
    checker = Checker(args.reference)
    with tempfile.TemporaryDirectory(prefix="system-link-lto-") as d, ThreadPoolExecutor(os.cpu_count()) as pool:
        list(pool.map(lambda job: check(checker, bench, Path(d), args.clang, job), jobs))
    require(checker.accepted == 2*len(jobs) and checker.rejected == 3*len(jobs), (checker.accepted, checker.rejected))
    print(f"accepted {checker.accepted} links and rejected {checker.rejected} wrong ones")


if __name__ == "__main__":
    main()
