"""Check ld64 archive membership, repeated path identity, and whole versus lazy input scopes."""
import argparse
import errno
from collections import Counter
from itertools import product
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from reference_lld import reference_lld


def occurrence(path, forced):
    return ["-force_load", path] if forced else [path]


def cases(native_names):
    # apple.a contains two members. A demand for apple must leave pippin lazy.
    triples = product((False, True), repeat=3)
    for first, other, repeated in triples:
        for controls in ([], ["-all_load"], ["-noall_load"], ["-all_load", "-noall_load"], ["-noall_load", "-all_load"]):
            for gap in range(4 if controls else 1):
                slots = [occurrence("apple.a", first), occurrence("pear.a", other), occurrence("apple.a", repeated)]
                slots.insert(gap, controls)
                words = [word for group in slots for word in group]
                all_load = controls[-1:] == ["-all_load"]
                for demand in (False, True):
                    expected = {"_anchor"}
                    if first or all_load:
                        expected.update(("_apple", "_pippin"))
                    if demand:
                        expected.add("_apple")
                    if other or all_load:
                        expected.add("_pear")
                    yield "repeated", demand, words, expected, 0

    for physical_archive, forced, global_load, scoped, demand in product((False, True), repeat=5):
        path = "apple.a" if physical_archive else "apple.o"
        words = occurrence(path, forced)
        if scoped:
            words = ["--start-lib", *words, "--end-lib"]
        if global_load:
            words.append("-all_load")
        eager = forced or global_load
        expected = {"_anchor"}
        if eager or demand or (not physical_archive and not scoped):
            expected.add("_apple")
        if physical_archive and eager:
            expected.add("_pippin")
        yield "lazy scope", demand, [*words, "pear.a"], expected | ({"_pear"} if global_load else set()), 0

    # Distinct resolved spellings can denote the same inode. Force-loading
    # both exposes their two competing definitions. The two archives here
    # hold a single member to keep the winning error independent of ordering.
    aliases = ["./pear.a", "dir/../pear.a"]
    if os.name != "nt":
        aliases.extend([".//pear.a", "././pear.a", "alias.a"])
    for alias in aliases:
        for other in (False, True):
            for first, second in dict.fromkeys((("./pear.a", alias), (alias, "./pear.a"))):
                words = [*occurrence(first, other), *occurrence(second, True)]
                if first == second and not other:
                    expected = {"_anchor"}
                elif first != second and other:
                    expected = "duplicate"
                else:
                    expected = {"_anchor", "_pear"}
                yield "path identity", False, words, expected, 0

    for first, second, fatal in product((False, True), repeat=3):
        words = [*occurrence("mixed.a", first), *occurrence("mixed.a", second)]
        if fatal:
            words.append("-fatal_warnings")
        expected = "invalid member" if first and fatal else ({"_anchor", "_pear"} if first else {"_anchor"})
        yield "member diagnostic", False, words, expected, int(first)
    if native_names:
        native = os.fsdecode(b"pear\xff.a")
        for path in [native, "-all_load", "--bald-internal-native-file=61ff"]:
            words = [*occurrence(path, True), *occurrence(path, True), "apple.a"]
            # For literal internal marker text, activate transport independently.
            if path.startswith("--bald-"):
                words.append(os.fsdecode(b"anchor\xfe.a"))
            yield "literal pathname", False, words, {"_anchor", "_pear"}, 0


def survey(linker, work):
    def command(argv, **kwargs):
        return subprocess.run(argv, cwd=work, capture_output=True, timeout=20, **kwargs)

    for name, code in (("apple", "int apple;"), ("pear", "int pear;"), ("pippin", "int pippin;"),
                       ("unused", "int anchor;"), ("needed", "extern int apple; int *anchor = &apple;")):
        command(["clang", "-target", "arm64-apple-macos11", "-x", "c", "-c", "-", "-o", name + ".o"],
                input=code.encode(), check=True)
    (work / "marker.txt").write_bytes(b"archive metadata")
    for archive, members in (("apple.a", ["apple.o", "pippin.o"]), ("pear.a", ["pear.o"]),
                             ("mixed.a", ["pear.o", "marker.txt"])):
        command(["llvm-ar", "rcs", archive, *members], check=True)
    (work / "dir").mkdir()
    named = work / ("ld64.lld.exe" if os.name == "nt" else "ld64.lld")
    native_names = False
    if os.name == "nt":
        shutil.copy2(linker, named)
    else:
        named.symlink_to(linker)
        (work / "alias.a").symlink_to("pear.a")
        try:
            for name in (os.fsdecode(b"pear\xff.a"), "-all_load", "--bald-internal-native-file=61ff"):
                shutil.copyfile(work / "pear.a", work / name)
            shutil.copyfile(work / "apple.a", work / os.fsdecode(b"anchor\xfe.a"))
            native_names = True
        except OSError as error:
            if error.errno != errno.EILSEQ:
                raise

    output = work / "image"
    drivers = (reference_lld("ld64.lld"), named, linker)
    checked = 0
    failures = []
    for category, demand, words, expected, warnings in cases(native_names):
        for driver in drivers:
            output.unlink(missing_ok=True)
            inputs = ["needed.o" if demand else "unused.o", *words]
            argv = [driver, "-arch", "arm64", "-dylib", "-platform_version", "macos", "11", "11", *inputs, "-o", output]
            result = command(argv)
            err = result.stderr.decode(errors="backslashreplace")
            checked += 1
            observed = err
            if isinstance(expected, str):
                message = "duplicate symbol: _pear" if expected == "duplicate" else "marker.txt"
                ok = result.returncode > 0 and not output.exists() and message in err
            else:
                ok = result.returncode == 0 and output.is_file()
                if ok:
                    names = set(command(["llvm-nm", "-j", "--defined-only", output], check=True).stdout.decode().split())
                    names.discard("__mh_dylib_header")
                    observed = (sorted(names), err)
                    ok = names == expected and output.read_bytes()[:4] == b"\xcf\xfa\xed\xfe"
                if ok:
                    lines = err.splitlines()
                    ok = len(lines) == warnings and all("warning" in line and "marker.txt" in line for line in lines)
            if not ok:
                failures.append((category, os.fspath(driver), words, expected, result.returncode, observed))
    if failures:
        counts = Counter((case[0], case[1]) for case in failures)
        first = {key: next(case[2:] for case in failures if case[:2] == key) for key in counts}
        raise ValueError(f"{len(failures)} of {checked} links disagreed: {counts}; examples: {first!r}")
    return checked


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True, help="universal Bald executable")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(f"Verified {survey(args.linker.resolve(strict=True), Path(directory))} Mach-O archive links.")
