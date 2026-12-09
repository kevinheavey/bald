"""Check which definitions survive positional archive options in a relocatable Wasm output."""
import argparse
from itertools import product
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile

from reference_lld import reference_lld


SWITCHES = ("--start-lib", "--end-lib", "--whole-archive", "--no-whole-archive")


def expected(words, needs_pear):
    lazy = whole = False
    included = {"anchor"}
    for word in words:
        if word.endswith((".a", ".o")):
            # Whole-archive controls physical archives. Start-lib controls loose objects.
            eager = whole if word.endswith(".a") else not lazy
            if eager:
                included.add(Path(word).stem)
        elif word.endswith("start-lib"):
            if lazy:
                return "nested --start-lib"
            lazy = True
        elif word.endswith("end-lib"):
            if not lazy:
                return "stray --end-lib"
            lazy = False
        else:
            whole = word.lstrip("-") == "whole-archive"
    if needs_pear:
        included.add("pear")
    if "pear" in included:
        included.add("apple")
    return included


def histories():
    # One control on each side of the first input, plus simultaneous settings,
    # restoration, malformed nesting, and spelling aliases at the same boundaries.
    controls = [()] + [(switch,) for switch in SWITCHES]
    gaps = list(product(controls, repeat=2))
    gaps.extend([
        (("--start-lib", "--whole-archive"), ("--end-lib", "--no-whole-archive")),
        (("-whole-archive", "-start-lib"), ("-no-whole-archive", "-end-lib")),
        (("--whole-archive", "--start-lib"), ("--no-whole-archive",)),
        (("--start-lib", "--whole-archive"), ("--end-lib",)),
        (("--start-lib",), ("--start-lib", "--end-lib")),
    ])
    for first, second in product(("apple.a", "apple.o"), ("pear.a", "pear.o")):
        for a, b in gaps:
            yield (*a, first, *b, second)
            yield (*a, second, *b, first)


def competing_providers():
    def presentations(name):
        return (
            (True, [name + ".o"]),
            (False, [name + ".a"]),
            (True, ["--whole-archive", name + ".a", "--no-whole-archive"]),
            (False, ["--start-lib", name + ".o", "--end-lib"]),
        )

    for first, last in (("left", "right"), ("right", "left")):
        for (first_eager, a), (last_eager, b) in product(presentations(first), presentations(last)):
            for root_slot in range(3):
                groups = [a, b]
                groups.insert(root_slot, ["request.o"])
                # When the second provider arrives eager, an earlier lazy one
                # has already been pulled exactly if the root was seen by then.
                if last_eager and (first_eager or root_slot < 2):
                    want = "duplicate symbol chosen"
                else:
                    winner = last if last_eager else first
                    want = {"anchor", "chosen", winner}
                yield [word for group in groups for word in group], want


def run(linker, work):
    reference = reference_lld("wasm-ld")

    def command(args, **kwargs):
        return subprocess.run(args, cwd=work, capture_output=True, text=True, timeout=20, **kwargs)

    for name, source, archive in (
        ("apple", "int apple(void) {return 1;}", True),
        ("pear", "int apple(void); int pear(void) {return apple();}", True),
        ("unused_root", "int anchor(void) {return 0;}", False),
        ("needed_root", "int pear(void); int anchor(void) {return pear();}", False),
        ("left", "int chosen(void) {return 1;} int left(void) {return 1;}", True),
        ("right", "int chosen(void) {return 2;} int right(void) {return 2;}", True),
        ("request", "int chosen(void); int anchor(void) {return chosen();}", False),
    ):
        command(["clang", "--target=wasm32", "-c", "-x", "c", "-", "-o", name + ".o"], input=source, check=True)
        if archive:
            command(["llvm-ar", "rcs", name + ".a", name + ".o"], check=True)
    named = work / ("wasm-ld.exe" if os.name == "nt" else "wasm-ld")
    if os.name == "nt":
        shutil.copy2(linker, named)
    else:
        named.symlink_to(linker)
    output = work / "linked.o"
    cases = []
    for words in histories():
        for needs_pear in (False, True):
            root = "needed_root.o" if needs_pear else "unused_root.o"
            cases.append(([root, *words], expected(words, needs_pear)))
    cases.extend(competing_providers())
    succeeded = rejected = 0
    for words, want in cases:
        for driver in (linker, named, reference):
            output.unlink(missing_ok=True)
            argv = [driver, "-r", *words, "-o", output]
            proc = command(argv)
            if isinstance(want, str):
                lines = proc.stderr.splitlines()
                message = re.sub(r"^.*?: error(?:\[[^]]+\])?: ", "", lines[0]) if lines else ""
                if want == "duplicate symbol chosen":
                    matches = re.fullmatch(r"duplicate symbol:? chosen(?: in .+)?", message) is not None
                else:
                    matches = message == want
                if proc.returncode <= 0 or output.exists() or not matches:
                    raise ValueError((argv, want, proc.returncode, proc.stderr))
                rejected += 1
                continue
            if proc.returncode or proc.stderr:
                raise ValueError((argv, want, proc.returncode, proc.stderr))
            if output.read_bytes()[:8] != b"\0asm\x01\0\0\0":
                raise ValueError((argv, "expected a Wasm module"))
            listing = command(["llvm-nm", "--format=posix", output], check=True).stdout
            symbols = sorted(tuple(row.split()[:2]) for row in listing.splitlines())
            if symbols != sorted((name, "T") for name in want):
                raise ValueError((argv, want, symbols))
            succeeded += 1
    return succeeded, rejected


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True, help="universal bald executable")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        ok, errors = run(args.linker.resolve(strict=True), Path(directory))
    print(f"Verified {ok} relocatable symbol tables and {errors} rejected links.")
