"""Make many patches in a row, and compare each with a full link.

A patch builds on what earlier ones left. The other testers seldom get far: an edit that needs a full link starts afresh.
Here such an edit is taken back, with the program and the cache as they were before it, and another one is tried. The
programs and edits are those of `changed_imports.py`, `changed_copies.py` and `changed_mixed.py`.

Bald knows its last output by the inode and the times. A file that was put back keeps the inode and the time of the last
write, and a small library that Bald is started with hides the change time.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import copy
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import changed_copies
import changed_imports
import changed_mixed

TESTERS = {"imports": changed_imports, "copies": changed_copies, "mixed": changed_mixed}
HIDE = r"""
#define _GNU_SOURCE
#include <dlfcn.h>
#include <sys/stat.h>
/* The file was not changed since the last write, and nothing else links to it. */
int statx(int directory, const char *restrict path, int flags, unsigned mask, struct statx *restrict to) {
    int (*real)(int, const char *, int, unsigned, struct statx *) = dlsym(RTLD_NEXT, "statx");
    int result = real(directory, path, flags, mask, to);
    if (!result && S_ISREG(to->stx_mode)) { to->stx_ctime = to->stx_mtime; to->stx_nlink = 1; }
    return result;
}
#define HIDDEN(name, kind, parameters, arguments) \
    int name parameters { \
        int (*real) parameters = dlsym(RTLD_NEXT, #name); \
        int result = real arguments; \
        if (!result && S_ISREG(to->st_mode)) { to->st_ctim = to->st_mtim; to->st_nlink = 1; } \
        return result; \
    }
HIDDEN(stat, stat, (const char *restrict path, struct stat *restrict to), (path, to))
HIDDEN(lstat, stat, (const char *restrict path, struct stat *restrict to), (path, to))
HIDDEN(fstat, stat, (int file, struct stat *to), (file, to))
HIDDEN(stat64, stat64, (const char *restrict path, struct stat64 *restrict to), (path, to))
HIDDEN(lstat64, stat64, (const char *restrict path, struct stat64 *restrict to), (path, to))
HIDDEN(fstat64, stat64, (int file, struct stat64 *to), (file, to))
"""


def wrap(linker, directory):
    """A linker that is started with the library above."""
    (directory / "hide.c").write_text(HIDE)
    subprocess.run(["gcc", "-shared", "-fPIC", "-O1", "-w", "hide.c", "-o", "hide.so", "-ldl"], cwd=directory, check=True)
    path = directory / "linker"
    path.write_text(f'#!/bin/bash\nLD_PRELOAD="{directory}/hide.so" exec -a "$0" "{linker.resolve()}" "$@"\n')
    path.chmod(0o755)
    return path


def written(directory):
    return [path for path in directory.iterdir() if path.is_file() and (path.name == "out" or path.name.startswith("cache"))]


class Saved:
    """A program and what the last link wrote, to go back to."""

    def __init__(self, program, directory):
        self.program, self.directory = program, directory
        self.state = {name: copy.deepcopy(value) for name, value in vars(program).items() if name not in ("random", "objects", "directory")}
        shutil.rmtree(directory, ignore_errors=True)
        directory.mkdir()
        for path in written(program.directory):
            shutil.copy2(path, directory / path.name)
            os.link(path, directory / f"{path.name}.same")

    def restore(self):
        vars(self.program).update(self.state)
        self.program.write()
        for path in written(self.program.directory):
            path.unlink()
        for path in self.directory.iterdir():
            if path.suffix != ".same":
                same, times = self.directory / f"{path.name}.same", path.stat()
                same.write_bytes(path.read_bytes())
                os.utime(same, ns=(times.st_atime_ns, times.st_mtime_ns))
                same.rename(self.program.directory / path.name)


def check(job):
    """How many links of each kind a program had, and what went wrong."""
    kind, seed, steps, linker, keep = job
    tester, routes = TESTERS[kind], Counter()
    with tempfile.TemporaryDirectory(prefix="changed-long-") as root:
        root = Path(root)
        directory, compiled = root / "program", root / "objects"
        directory.mkdir()
        compiled.mkdir()
        objects = tester.Objects(compiled) if kind == "copies" else {"directory": compiled}
        program = tester.Program(seed, linker, objects, directory)
        program.write()
        program.link("out", f"{directory}/cache")
        for _ in range(steps):
            saved = Saved(program, root / "saved")
            program.edit()
            program.write()
            try:
                patched, route = program.link("out", f"{directory}/cache")
            except AssertionError as error:
                patched, route = str(error), "full"
            if route == "full":
                routes["taken back"] += 1
                saved.restore()
                continue
            routes[route] += 1
            fresh, _ = program.link("fresh", "0")
            if not (changed_mixed.same if kind != "copies" else tuple.__eq__)(patched, fresh):
                if keep:
                    shutil.copytree(directory, keep / f"{kind}-{seed}", symlinks=True)
                return routes, f"{kind}, seed {seed}, after {routes['replace']} patches:\n  incremental: {patched}\n  full: {fresh}"
    return routes, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--kind", choices=TESTERS, help="only one kind of program")
    parser.add_argument("--first", type=int, default=0, help="the first seed")
    parser.add_argument("--programs", type=int, default=8, help="of each kind")
    parser.add_argument("--steps", type=int, default=30)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--keep", type=Path, help="copy the files of a failure here")
    arguments = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="changed-long-linker-") as directory, ProcessPoolExecutor(arguments.jobs) as pool:
        linker = wrap(arguments.linker, Path(directory))
        seeds = range(arguments.first, arguments.first + arguments.programs)
        jobs = [(kind, seed, arguments.steps, linker, arguments.keep) for kind in TESTERS if arguments.kind in (None, kind) for seed in seeds]
        results = list(pool.map(check, jobs))
    routes = sum((links for links, _ in results), Counter())
    failures = [failure for _, failure in results if failure]
    print("\n".join(failures) or f"{len(jobs)} programs: {dict(routes)}")
    if failures or routes["replace"] < sum(routes.values()) // 4:
        raise SystemExit("an incremental link differs from a full one" if failures else "too few links were patched")


if __name__ == "__main__":
    main()
