"""Compare WebAssembly output-kind diagnostics and linked artifacts with LLVM wasm-ld."""
import argparse
from itertools import permutations, product
from pathlib import Path
import re
import subprocess
import tempfile


def artifact(image):
    yaml = subprocess.check_output(["obj2yaml", image], text=True)
    if not yaml.startswith("--- !WASM"):
        raise ValueError(f"expected a WebAssembly file at {image}")
    sections = re.split(r"^  - Type:\s+", yaml, flags=re.M)[1:]
    metadata, imports, exports = set(), set(), set()
    for section in sections:
        kind, _, contents = section.partition("\n")
        if kind == "CUSTOM":
            name = re.search(r"^    Name:\s+(\S+)", contents, re.M)[1]
            if name in ("linking", "dylink.0"):
                metadata.add(name)
        elif kind == "IMPORT":
            imports.update(re.findall(r"- Module:\s+(\S+)\n\s+Field:\s+(\S+)\n\s+Kind:\s+(\S+)", contents))
        elif kind == "EXPORT":
            exports.update(re.findall(r"- Name:\s+(\S+)\n\s+Kind:\s+(\S+)", contents))
    return frozenset(metadata), frozenset(imports), frozenset(exports)


def outcome(driver, flags, obj, image):
    image.unlink(missing_ok=True)
    command = [driver, *flags, obj, "-o", image]
    result = subprocess.run(command, capture_output=True, text=True, timeout=15)
    if result.returncode < 0:
        raise ValueError((command, result.returncode))
    if result.returncode:
        if image.exists():
            raise ValueError((command, "rejected link produced a file"))
        # Strip only the driver-specific error prefix. Keep every diagnostic in order.
        lines = result.stderr.strip().splitlines()
        return result.returncode, tuple(re.sub(r"^.*?: error(?:\[[^]]+\])?: ", "", line) for line in lines)
    if result.stderr:
        raise ValueError((command, result.stderr))
    if "--help" in flags or "--version" in flags:
        if image.exists() or not result.stdout:
            raise ValueError((command, "expected information without a linked file"))
        return "information"
    return artifact(image)


def compare(linker, reference, work):
    flags = ("-r", "--shared", "--pie", "--no-pie")
    cases = {seq for length in range(4) for seq in product(flags, repeat=length)}
    cases.update(permutations(flags))
    for reloc in ("-r", "-relocatable", "--relocatable"):
        for shared in ("-shared", "--shared"):
            for pie in ("-pie", "--pie"):
                for cancel in ("-no-pie", "--no-pie"):
                    cases.add((reloc, shared, pie, cancel))
                    cases.add((cancel, shared, reloc, pie))
    for mode in ((), ("-r",), ("--shared",), ("--pie",), ("-r", "--shared")):
        for option in ("--no-entry", "--no-gc-sections", "--export-dynamic", "--no-export-dynamic"):
            cases.add((*mode, option))
    for opt in ("--version", "--help", "--error-limit=0", "--error-limit=1", "--error-limit=2"):
        cases.add(("--pie", "--shared", "-r", opt))
    cases = {("--experimental-pic", *seq) for seq in cases}
    # LLD 22 additionally warns that PIC is experimental. Bald follows the
    # pinned LLD 23 here, including when warnings are promoted to errors.
    reference_version = subprocess.check_output([reference, "--version"], text=True)
    if not re.search(r"\bLLD 22\.", reference_version):
        for seq in ((), ("-r",), ("--shared",), ("--pie",), ("-r", "--shared"), ("-r", "--pie", "--shared"),
                    ("--pie", "--no-pie", "-r")):
            cases.add(seq)
            cases.add((*seq, "--fatal-warnings"))
    for width in (32, 64):
        obj = work / f"start{width}.o"
        subprocess.run(["clang", f"--target=wasm{width}", "-fPIC", "-x", "c", "-c", "-", "-o", obj],
                       input='void _start(void) {} __attribute__((visibility("default"))) int visible(void) { return 7; }',
                       text=True, check=True)
        canonical = {}
        for seq in sorted(cases):
            args = (f"-mwasm{width}", *seq)
            expected = outcome(reference, args, obj, work / "ref.wasm")
            got = outcome(linker, args, obj, work / "bald.wasm")
            if got != expected:
                raise ValueError((args, expected, got))
            if seq[:1] == ("--experimental-pic",) and seq[1:] in ((), ("-r",), ("--shared",), ("--pie",), ("-r", "--shared")):
                canonical[seq[1:]] = expected
        if len(set(canonical.values())) != 5 or canonical["-r", "--shared"][0] != {"linking", "dylink.0"}:
            raise ValueError(("the fixture must distinguish all five output kinds", canonical))
    return len(cases) * 2


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", type=Path, required=True)
    parser.add_argument("--reference", default="wasm-ld")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        count = compare(args.linker.resolve(strict=True), args.reference, Path(directory))
    print(f"Verified {count} WebAssembly output-kind command lines on both linkers.")
