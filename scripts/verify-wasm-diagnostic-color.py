"""Compare WebAssembly diagnostic color selection with LLVM wasm-ld on piped stderr."""
import argparse
from itertools import product
from pathlib import Path
import shutil
import subprocess
import tempfile


def outcome(driver, flags, obj, output):
    output.unlink(missing_ok=True)
    command = [driver, *flags, "-o", output, obj]
    result = subprocess.run(command, capture_output=True, cwd=output.parent, timeout=10)
    if result.returncode not in (0, 1):
        raise ValueError((command, result.returncode, result.stderr))
    invalid = b"unknown option: --color-diagnostics="
    values = [line.split(invalid, 1)[1] for line in result.stderr.splitlines() if invalid in line]
    return (result.returncode, bool(result.stdout), output.is_file(), values,
            b"\x1b[" in result.stderr, b"undefined symbol: missing" in result.stderr)


def compare(linker, reference, work):
    obj = work / "root.o"
    subprocess.run(["clang", "--target=wasm32", "-c", "-x", "c", "-", "-o", obj], check=True,
                   input=b"extern int missing(void); int root(void) { return missing(); }")
    settings = [(), ("--color-diagnostics",), ("-no-color-diagnostics",), ("--color-diagnostics=auto",),
                ("-color-diagnostics=bad",), ("--color-diagnostics=",), ("-o", "--color-diagnostics=bad"),
                ("--entry", "--color-diagnostics"), ("-ojoined", "--color-diagnostics=never")]
    phases = [("--help",), ("--version",), ("--no-entry", "--export=root", "--warn-unresolved-symbols")]
    count = 0
    for first, second, phase in product(settings, settings, phases):
        flags = (*first, *second, *phase)
        expected = outcome(reference, flags, obj, work / "reference.wasm")
        got = outcome(linker, flags, obj, work / "bald.wasm")
        if got != expected:
            raise ValueError((flags, expected, got))
        count += 1
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path, help="path to bald-wasm")
    parser.add_argument("--reference", default="wasm-ld")
    args = parser.parse_args()
    reference = shutil.which(args.reference)
    if reference is None:
        parser.error(f"cannot find reference linker {args.reference}")
    with tempfile.TemporaryDirectory() as directory:
        count = compare(args.linker.resolve(strict=True), Path(reference).absolute(), Path(directory))
    print(f"Verified {count} WebAssembly diagnostic color command lines on both linkers.")
