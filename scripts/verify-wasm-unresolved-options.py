"""Compare undefined-symbol diagnostics and emitted WebAssembly imports with wasm-ld."""
import argparse
from itertools import product
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def outcome(driver, flags, work):
    image = work / ("partial.o" if "-r" in flags else "image.wasm")
    sentinel = b"previous output"
    image.write_bytes(sentinel)
    result = subprocess.run([driver, "-s", *flags, "input.o", "-o", image], cwd=work, capture_output=True,
                            text=True, timeout=10)
    if result.returncode not in (0, 1):
        raise RuntimeError((driver, flags, result))
    diagnostics = []
    for line in result.stderr.splitlines():
        # Bald renders grouped configuration errors with one driver prefix.
        prefixed = re.fullmatch(r".*?: (error|warning)(?:\[[^]]+\])?: (.*)", line)
        if line.startswith("note: "):
            continue  # Bald adds explanatory notes to some LLVM diagnostics.
        if prefixed:
            diagnostics.append(prefixed.groups())
        else:
            diagnostics.append(("error", line))
    if not image.exists():
        output = "removed"
    elif image.read_bytes() == sentinel:
        output = "preserved"
    else:
        if "-r" in flags:
            # A partial link keeps both relocations alive. Observe the host
            # imports that its consumer ultimately needs from the final module.
            final = work / "final.wasm"
            subprocess.run([driver, "-s", "--experimental-pic", "--shared", "--no-entry", "--export=call", "--export=data",
                            "--unresolved-symbols=import-dynamic", image, "-o", final], check=True, cwd=work)
            image = final
        yaml = subprocess.check_output(["obj2yaml", image], text=True)
        imports = re.findall(r"- Module:\s+(\S+)\n\s+Field:\s+(\S+)\n\s+Kind:\s+(\S+)", yaml)
        output = sorted((module, field, kind) for module, field, kind in imports
                        if field in {"missing_fn", "missing_data"})
    return result.returncode, bool(result.stdout), diagnostics, output


def compare(linker, reference, work):
    subprocess.run(["clang", "--target=wasm32", "-ffunction-sections", "-fPIC", "-c", "-x", "c", "-",
                    "-o", work / "input.o"], check=True, text=True,
                   input="extern int missing_fn(void); extern int missing_data;"
                         "int call(void) {return missing_fn();} int data(void) {return missing_data;}")
    # LLVM 22 warns that shared libraries and dynamic imports are experimental.
    # LLVM 23 dropped the warning and still accepts this switch.
    version = subprocess.check_output([reference, "--version"], text=True)
    common = ("--experimental-pic",) if int(re.search(r"LLD (\d+)", version)[1]) < 23 else ()
    settings = [(), ("-warn-unresolved-symbols",), ("--error-unresolved-symbols",), ("--allow-undefined",),
                ("--import-undefined",), ("--unresolved-symbols=report-all",), ("--unresolved-symbols=ignore-all",),
                ("-unresolved-symbols=import-dynamic",), ("--unresolved-symbols=first-invalid",)]
    cases = [(*common, "--no-entry", f"--export={root}", *a, *b)
             for root, a, b in product(("call", "data"), settings, settings)]
    for mode in [("--shared",), ("-r",), ("--fatal-warnings",), ("--fatal-warnings", "--no-fatal-warnings")]:
        for flags in settings:
            cases.append((*common, "--no-entry", "--export=call", *mode, *flags))
    for info in ["--help", "--version"]:
        for tail in [(), ("--allow-undefined",), ("-unresolved-symbols", "report-all"),
                     ("--unresolved-symbols=",), ("--lto-partitions=bad", "--threads=0", "--max-memory=x"),
                     ("--lto-partitions=bad", "--threads=0", "--max-memory=x", "--error-limit=2")]:
            cases.append(("--unresolved-symbols=bad", *tail, info))
        cases.append(("--unresolved-symbols", info, "--version"))
    for flags in cases:
        expected = outcome(reference, flags, work)
        got = outcome(linker, flags, work)
        if expected != got:
            raise ValueError((flags, expected, got))
    return len(cases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    parser.add_argument("--reference", default="wasm-ld")
    args = parser.parse_args()
    reference = shutil.which(args.reference)
    if reference is None:
        parser.error(f"cannot find reference linker {args.reference}")
    with tempfile.TemporaryDirectory() as directory:
        count = compare(args.linker.resolve(strict=True), Path(reference).absolute(), Path(directory))
    print(f"Verified {count} WebAssembly unresolved-symbol command lines on both linkers.")
