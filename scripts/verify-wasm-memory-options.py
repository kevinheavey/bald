"""Compare resolved linear-memory descriptors and rejected requests with LLVM wasm-ld."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from reference_lld import reference_lld


def memory_type(image):
    yaml = subprocess.check_output(["obj2yaml", image], text=True)
    # obj2yaml puts these fields together in both a memory import and a definition.
    descriptor = re.search(r"(?:Kind:\s+MEMORY\n\s+Memory:|Type:\s+MEMORY\n\s+Memories:)\n"
                           r"((?:[ -]+(?:Flags|Minimum|Maximum|PageSize):[^\n]*\n)+)", yaml)
    if not descriptor or "Minimum:" not in descriptor[1]:
        raise ValueError(f"missing memory descriptor in {yaml}")
    fields = dict(re.findall(r"(Flags|Minimum|Maximum|PageSize):\s+([^\n]+)", descriptor[1]))
    return descriptor[0].startswith("Kind:"), fields


def outcome(driver, flags, obj, image):
    image.unlink(missing_ok=True)
    p = subprocess.run([driver, *flags, obj, "-o", image], text=True, capture_output=True, timeout=10)
    if p.returncode < 0:
        raise ValueError((driver, flags, p.returncode))
    if p.returncode:
        if image.exists():
            raise ValueError((driver, flags, "wrote output after rejection"))
        numeric = re.search(r"(--(?:initial-heap|initial-memory|max-memory|page-size)=\S*): number expected", p.stderr)
        if numeric:
            return "invalid numeric operand", numeric[1]
        for diagnostic in ("incompatible with --no-growable-memory", "maximum memory too small",
                           "initial memory too small", "initial memory too large", "initial heap too large", "maximum memory too large"):
            if diagnostic in p.stderr:
                return diagnostic
        if "either 1 or 65536" in p.stderr or "must be 1 or 65536" in p.stderr:
            return "invalid page size"
        if "unknown argument" in p.stderr:
            return "unknown argument"
        raise ValueError((driver, flags, p.stderr))
    if "--help" in flags or "--version" in flags:
        if image.exists() or not p.stdout:
            raise ValueError((driver, flags, "expected information without a linked module"))
        return "information"
    return memory_type(image)


def compare(linker, reference, work):
    count = 0
    thread_flags = ["--shared-memory"]
    if "--cooperative-threading" in subprocess.check_output([reference, "--help"], text=True):
        thread_flags.append("--cooperative-threading")
    for width in (32, 64):
        obj = work / f"data{width}.o"
        subprocess.run(["clang", f"--target=wasm{width}", "-fPIC", "-matomics", "-mbulk-memory",
                        "-x", "c", "-c", "-", "-o", obj], input="int data = 7;", text=True, check=True)
        base = ["--no-entry", f"-mwasm{width}"]

        def check(options):
            nonlocal count
            flags = [*base, *options]
            expected = outcome(reference, flags, obj, work / "ref.wasm")
            got = outcome(linker, flags, obj, work / "bald.wasm")
            if got != expected:
                raise ValueError((flags, expected, got))
            count += 1

        for mode in ([], ["-r"], ["--shared", "--experimental-pic"], ["--pie", "--experimental-pic"]):
            for imported in ([], ["--import-memory"]):
                for sizes in ([], ["--initial-heap=65536", "--max-memory=262144"], ["--no-growable-memory"],
                              ["--page-size=1", "--initial-memory=131072", "--max-memory=262144"]):
                    check([*mode, *imported, *sizes])
        # Compare the actual shared flag and limits for imports and definitions.
        for flag in thread_flags:
            for mode in ([], ["--pie", "--experimental-pic"], ["--shared", "--experimental-pic"]):
                for imported in ([], ["--import-memory=host,heap"]):
                    check([*mode, flag, *imported, "--max-memory=262144"])
        for key, repair in (("page-size", "1"), ("initial-heap", "0"), ("initial-memory", "0"), ("max-memory", "0")):
            bad, good = f"--{key}=bad", f"--{key}={repair}"
            for flags in ([bad, good], [good, bad], [bad, "--help"], [bad, "--version"], [f"--{key}", good]):
                check(flags)
        for key in ("initial-heap", "initial-memory", "max-memory"):
            for value in ("-0", "-1", "-9223372036854775808", "9223372036854775807", "9223372036854775808", "-9223372036854775809"):
                check(["--page-size=1", f"--{key}={value}"])
        for flags in (
            ["--shared-memory"], ["--shared-memory", "--no-growable-memory"],
            ["--shared-memory", "--pie", "--experimental-pic"],
            ["--page-size=2"], ["--page-size=0", "--page-size=1"],
            ["--max-memory=131072", "--no-growable-memory", "--max-memory=0"],
            ["--max-memory=0", "--no-growable-memory", "--max-memory=131072"],
            ["--no-growable-memory", "--max-memory=131072", "--version"],
            ["--no-growable-memory", "--max-memory=131072", "--help"],
            ["--max-memory=65536", "--initial-memory=131072"],
            ["--initial-memory=0", "--initial-heap=18446744073709551615", "--page-size=1"],
            ["--initial-memory=bad", "--max-memory=0"],
            ["--page-size=1", "--initial-heap=-8"],
            ["--initial-heap=-8", "--version"],
        ):
            check(flags)
    return count


def layout_reports(driver, flags, obj, image):
    image.unlink(missing_ok=True)
    result = subprocess.run([driver, *flags, obj, "-o", image], text=True, capture_output=True, timeout=10)
    if result.returncode <= 0 or result.stdout or image.exists():
        raise ValueError((driver, flags, result.returncode, result.stdout, result.stderr))
    return [re.sub(r"^(?:wasm-ld(?:\.exe)?: error: |bald: error\[[^]]+\]: )", "", line)
            for line in result.stderr.splitlines()]


def compare_limit_reports(linker, reference, work):
    count = 0
    for width in (32, 64):
        obj = work / f"data{width}.o"
        cap = 1 << (32 if width == 32 else 34)
        histories = (
            ["--initial-heap=1", "--initial-memory=1", "--max-memory=1"],
            ["--initial-heap=131072", "--initial-memory=65536", "--max-memory=1"],
            ["--initial-memory=65537", "--max-memory=65536"],
            [f"--initial-heap={cap + 65536}", f"--initial-memory={cap + 1}", f"--max-memory={cap + 3}"],
            ["--page-size=1", "--initial-heap=-1", "--max-memory=1"],
            [f"--max-memory={cap + 65536}", "--initial-memory=1"],
            ["--initial-memory=-1", "--max-memory=1"],
        )
        for mode in ([], ["-r"]):
            for history in histories:
                for ordered in (history, history[::-1]):
                    base = ["--no-entry", f"-mwasm{width}", *mode, *ordered]
                    unlimited = layout_reports(reference, [*base, "--error-limit=0"], obj, work / "ref.wasm")
                    if len(unlimited) < 2 or not all(re.match(r"(initial (heap|memory)|maximum memory) ", s)
                                                     for s in unlimited):
                        raise ValueError((base, unlimited))
                    for limit in sorted({0, 1, 2, len(unlimited), len(unlimited) + 1}):
                        flags = [*base, f"--error-limit={limit}"]
                        expected = unlimited if limit == 0 or limit >= len(unlimited) else [
                            *unlimited[:limit], "too many errors emitted, stopping now (use -error-limit=0 to see all errors)"]
                        actual = layout_reports(linker, flags, obj, work / "bald.wasm")
                        reference_reports = layout_reports(reference, flags, obj, work / "ref.wasm")
                        if actual != expected or reference_reports != expected:
                            raise ValueError((flags, expected, actual, reference_reports))
                        count += 1
    return count


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True, help="path to bald-wasm")
    parser.add_argument("--reference", help="override the pinned wasm-ld")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        linker = args.linker.absolute()
        reference = args.reference or reference_lld("wasm-ld")
        pairs = compare(linker, reference, Path(directory))
        reports = compare_limit_reports(linker, reference, Path(directory))
    print(f"Verified {pairs} memory configurations and {reports} ordered error reports on both linkers.")
