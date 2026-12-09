#!/usr/bin/env python3
"""Extract prefix and arity facts from LLVM Options.td and include Bald's extensions.

Supply ELF.td, MachO.td, COFF.td and MinGW.td from the LLVM revision below.
Use --check to compare the results with the checked-in tables without writing them.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

REVISION = "1b9c0d5ff9bbe7634aead059efe6b11a7eeba145"
KINDS = {"KIND_FLAG": 0, "KIND_SEPARATE": 1, "KIND_JOINED": 2, "KIND_JOINED_OR_SEPARATE": 3}
EXTENSIONS = {
    "ELF": {"--plugin-opt": 1, "-plugin-opt": 1},
    "MachO": {"-deduplicate": 0, "-no_warn_unused_dylibs": 0, "-warn_duplicate_libraries": 0,
              "-warn_unused_dylibs": 0, "-tvos_simulator_version_min": 1, "-watchos_simulator_version_min": 1},
    "COFF": {},
    "MinGW": {"--no-high-entropy-va": 0, "--no-nxcompat": 0, "-no-high-entropy-va": 0, "-no-nxcompat": 0},
}


def spellings(driver, row):
    for prefix in row["Prefixes"]:
        word = prefix + row["Name"]
        yield word.lower() if driver == "COFF" else word


def fixed_aliases(driver, data):
    for key in data["!instanceof"]["Option"]:
        row = data[key]
        if not row["AliasArgs"]:
            continue
        target = data[row["Alias"]["def"]]
        # This fixture represents flags that expand to one joined argument.
        if (row["Kind"]["def"] != "KIND_FLAG" or len(row["AliasArgs"]) != 1
                or target["Kind"]["def"] != "KIND_JOINED" or target["Alias"]):
            raise ValueError(f"{driver}: review fixed alias operands for {key}")
        canonical = next(spellings(driver, target)) + row["AliasArgs"][0]
        yield (driver, canonical, *sorted(spellings(driver, row)))


def alias_groups(driver, data):
    groups = {}
    for key in data["!instanceof"]["Option"]:
        row = data[key]
        if row["Kind"]["def"] in ("KIND_INPUT", "KIND_UNKNOWN"):
            continue
        target = key
        seen = set()
        while alias := data[target]["Alias"]:
            if target in seen:
                raise ValueError(f"cyclic LLVM option alias: {target}")
            seen.add(target)
            target = alias["def"]
        groups.setdefault(target, set()).update(spellings(driver, row))
    return sorted(sorted(words) for words in groups.values())


def reviewed_spellings(driver, fields):
    if driver != "COFF":
        yield from fields[1:]  # Skip the operand form.
        return
    for form in fields:
        if form.startswith("/"):
            for prefix in ("/", "-", "/?", "-?"):
                yield prefix + form[1:]
        elif not form.startswith("+/"):  # Bald-only slash handler
            yield form


def check_alias_families(driver, groups):
    inventory = (Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data"
                 / f"{driver.lower()}-option-effects.txt")
    families = {}
    for line in inventory.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        family, *fields = line.split()
        for word in reviewed_spellings(driver, fields):
            if word in families:
                raise ValueError(f"{driver}: duplicate reviewed spelling {word}")
            families[word] = family

    for group in groups:
        words = set(group)
        if not words <= families.keys():
            raise ValueError(f"{driver}: missing effect families for {sorted(words - families.keys())}")
        if len({families[word] for word in words}) != 1:
            raise ValueError(f"{driver}: inconsistent effect families for equivalent spellings {sorted(words)}")


def render(driver, source, data):
    rules = {}
    for key in data["!instanceof"]["Option"]:
        row = data[key]
        kind = row["Kind"]["def"]
        if kind in ("KIND_INPUT", "KIND_UNKNOWN"):
            continue
        arity = 4 + row["NumArgs"] if kind == "KIND_MULTIARG" else KINDS[kind]
        for token in spellings(driver, row):
            if rules.setdefault(token, arity) != arity:
                raise ValueError(f"{driver} declares conflicting arities for {token}")
    extensions = EXTENSIONS[driver]
    if overlap := rules.keys() & extensions.keys():
        raise ValueError(f"{driver} now declares Bald extensions upstream: {sorted(overlap)}")
    rules.update(extensions)
    # Preserve the table layouts used in the checkout. Mach-O groups operand kinds.
    # MinGW keeps its compatibility aliases after the list extracted from LLVM.
    if driver == "MachO":
        words = sorted(rules, key=lambda word: (rules[word], word))
    elif driver == "MinGW":
        words = sorted(rules, key=lambda word: (word in extensions, word))
    else:
        words = sorted(rules)
    url = f"https://github.com/llvm/llvm-project/blob/{REVISION}/lld/{driver}/Options.td"
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    return f"# {url}\n# source SHA256 {digest}\n" + "".join(f"{rules[word]} {word}\n" for word in words)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source-dir", type=Path, required=True)
    parser.add_argument("--llvm-include", type=Path, default=Path("/usr/lib/llvm-18/include"))
    crate = Path(__file__).resolve().parents[1] / "crates/bald-driver-options"
    parser.add_argument("--output", type=Path, default=crate / "src")
    parser.add_argument("--alias-output", type=Path, help="directory for test-only alias groups (default: crate tests/data with the default --output)")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    alias_dir = args.alias_output
    if alias_dir is None and args.output.resolve() == crate / "src":
        alias_dir = crate / "tests/data"
    outputs = {}
    fixed = []
    for driver in EXTENSIONS:
        source = args.source_dir / (driver + ".td")
        data = json.loads(subprocess.check_output(["llvm-tblgen", "--dump-json", "-I", str(args.llvm_include), str(source)]))
        outputs[args.output / (driver.lower() + ".txt")] = render(driver, source, data)
        groups = alias_groups(driver, data)
        if args.check:
            check_alias_families(driver, groups)
        if alias_dir is not None:
            fixed.extend(fixed_aliases(driver, data))
            path = alias_dir / (driver.lower() + "-alias-groups.txt")
            outputs[path] = (f"# Generated from lld/{driver}/Options.td at {REVISION}.\n"
                             + "".join(" ".join(words) + "\n" for words in groups if len(words) > 1))
    if alias_dir is not None:
        outputs[alias_dir / "llvm-fixed-aliases.txt"] = (
            f"# Driver, expanded argument, equivalent flag spellings. LLVM {REVISION}.\n"
            + "".join(" ".join(row) + "\n" for row in sorted(fixed)))
    for path, result in outputs.items():
        if args.check:
            if not path.exists() or path.read_text() != result:
                raise SystemExit(f"{path} differs from the LLVM table and Bald extensions")
        else:
            path.write_text(result)


if __name__ == "__main__":
    main()
