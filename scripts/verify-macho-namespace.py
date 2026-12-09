"""Compare Mach-O namespace and undefined-symbol policies through diagnostics, header flags and nlist ordinals."""
import argparse
from itertools import product
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

from reference_lld import reference_lld


NAMESPACES = ("-flat_namespace", "-twolevel_namespace")
TREATMENTS = ("error", "dynamic_lookup", "suppress", "warning")


def image(path):
    data = path.read_bytes()
    magic, cpu, _, kind, count, length, flags = struct.unpack_from("<7I", data)
    if (magic, cpu, kind) != (0xfeedfacf, 0x0100000c, 6):
        raise ValueError("expected an arm64 dylib")
    at = 32
    symbols = []
    for _ in range(count):
        cmd, size = struct.unpack_from("<II", data, at)
        if size < 8 or at + size > 32 + length:
            raise ValueError("invalid load command size")
        if cmd == 2:
            symtab, nsyms, strings, string_size = struct.unpack_from("<4I", data, at + 8)
            for index in range(nsyms):
                name, symtype, _, desc, _ = struct.unpack_from("<IBBHQ", data, symtab + 16 * index)
                if data[strings + name:data.index(0, strings + name, strings + string_size)] == b"_missing":
                    symbols.append((symtype & 0xf, desc >> 8))
        at += size
    if at != 32 + length or len(symbols) != 1:
        raise ValueError(("unexpected symbol table", symbols))
    return bool(flags & 0x80), bool(flags & 1), symbols[0]


def check(driver, obj, history, fatal, exempt, work, defined, llvm):
    flat = False
    policy = "error"
    flags = []
    for token in history:
        if token in NAMESPACES:
            flat = token == "-flat_namespace"
            flags.append(token)
        else:
            policy = token
            flags.extend(("-undefined", token))
    if fatal:
        flags.append("-fatal_warnings")
    if exempt:
        flags.extend(("-U", "_missing"))
    invalid = not flat and policy in ("warning", "suppress")
    missing = not defined and not exempt
    warn = not invalid and missing and policy == "warning"
    reject = invalid or missing and (policy == "error" or warn and fatal)
    out = work / "out"
    out.unlink(missing_ok=True)
    args = [*driver, "-arch", "arm64", "-platform_version", "macos", "11", "11", "-dylib", *flags, obj, "-o", out]
    result = subprocess.run(args, capture_output=True, text=True, timeout=20)
    if result.returncode < 0 or bool(result.returncode) != reject or out.exists() == reject:
        raise ValueError((result.returncode, out.exists(), result.stderr))
    if invalid:
        if f"'-undefined {policy}' only valid with '-flat_namespace'" not in result.stderr:
            raise ValueError(result.stderr)
    elif warn or reject:
        # Repeated relocations to the same symbol require one diagnostic.
        severity = "error" if reject else "warning"
        lines = [line for line in result.stderr.splitlines() if severity in line and "undefined symbol" in line
                 and "_missing" in line]
        if len(lines) != 1:
            raise ValueError(result.stderr)
    elif result.stderr:
        raise ValueError(result.stderr)
    if not reject:
        # An unresolved dynamic import has the flat-lookup ordinal, even in a
        # two-level image. A definition is an external section symbol.
        # Bald also sets MH_NOUNDEFS for a flat image with zero imports.
        # ld64.lld clears it for every flat image in this survey.
        expected = (not flat, not flat or (defined and not llvm), (0xf, 0) if defined else (1, 0xfe))
        if image(out) != expected:
            raise ValueError((image(out), expected))


def configuration_conflicts(drivers, obj, work, failures):
    cases = 0
    for bundle, export, hide, version, flat, policy in product(
        (False, True), (False, True), (False, True), ((), ("-current_version", "2"), ("-compatibility_version", "1")),
        (False, True), ("suppress", "warning", "dynamic_lookup"),
    ):
        flags = ["-bundle" if bundle else "-dylib", "-flat_namespace" if flat else "-twolevel_namespace",
                 "-undefined", policy, *version]
        if export:
            flags.extend(("-exported_symbol", "_ptrs"))
        if hide:
            flags.extend(("-unexported_symbol", "_private"))
        if not flat and policy in ("suppress", "warning"):
            first = f"'-undefined {policy}' only valid"
        elif version and bundle:
            first = version[0]
        elif export and hide:
            first = "cannot use both"
        else:
            first = None
        for driver in drivers:
            cases += 1
            out = work / "configuration"
            out.unlink(missing_ok=True)
            result = subprocess.run([*driver, "-arch", "arm64", "-platform_version", "macos", "11", "11",
                                     *flags, obj, "-o", out], capture_output=True, text=True, timeout=20)
            errors = [line for line in result.stderr.splitlines() if "error" in line]
            if (result.returncode < 0 or bool(result.returncode) != bool(first) or out.exists() != (first is None)
                or first and (not errors or first not in errors[0]) or not first and result.stderr):
                failures.append((driver[0], flags, result.returncode, result.stderr))
    return cases


def survey(linker, work):
    alias = work / ("ld64.lld.exe" if os.name == "nt" else "ld64.lld")
    if os.name == "nt":
        shutil.copy2(linker, alias)
    else:
        alias.symlink_to(linker)
    drivers = ([reference_lld("ld64.lld")], [alias, "--no-fork"], [linker, "--no-fork"])
    histories = [history for length in range(3) for history in product((*NAMESPACES, *TREATMENTS), repeat=length)]
    for first, last in product(TREATMENTS, repeat=2):
        histories.extend([(first, "-flat_namespace", last), ("-flat_namespace", first, last)])
    histories.extend([("-flat_namespace", treatment, "-twolevel_namespace") for treatment in TREATMENTS])
    cases = 0
    failures = []
    for defined in (False, True):
        obj = work / ("defined.o" if defined else "missing.o")
        decl = "int missing = 7;" if defined else "extern int missing;"
        subprocess.run(["clang", "-target", "arm64-apple-macos11", "-c", "-x", "c", "-", "-o", obj],
                       input=decl + "int *ptrs[2] = {&missing, &missing};", text=True, check=True)
        for history, (fatal, exempt) in product(histories, [(False, False), (True, False), (False, True), (True, True)]):
            for index, driver in enumerate(drivers):
                cases += 1
                try:
                    check(driver, obj, history, fatal, exempt, work, defined, index == 0)
                except ValueError as error:
                    failures.append((driver[0], obj.name, history, fatal, exempt, str(error)))
    cases += configuration_conflicts(drivers, work / "defined.o", work, failures)
    if failures:
        raise ValueError(f"{len(failures)} of {cases} links disagreed; first cases: {failures[:6]}")
    return cases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--linker", required=True, type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(f"Verified {survey(args.linker.resolve(strict=True), Path(directory))} Mach-O namespace links.")
