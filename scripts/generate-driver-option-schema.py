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


def alias_groups(data):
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
        groups.setdefault(target, set()).update(prefix + row["Name"] for prefix in row["Prefixes"])
    return sorted(sorted(words) for words in groups.values())


def check_alias_families(driver, groups):
    inventory = (Path(__file__).resolve().parents[1] / "crates/bald-driver-options/tests/data"
                 / f"{driver.lower()}-option-effects.txt")
    families = {}
    for line in inventory.read_text().splitlines():
        if not line or line.startswith("#"):
            continue
        family, _, *words = line.split()
        for word in words:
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
        for prefix in row["Prefixes"]:
            token = prefix + row["Name"]
            if driver == "COFF":
                token = token.lower()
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
    for driver in EXTENSIONS:
        source = args.source_dir / (driver + ".td")
        data = json.loads(subprocess.check_output(["llvm-tblgen", "--dump-json", "-I", str(args.llvm_include), str(source)]))
        outputs = {args.output / (driver.lower() + ".txt"): render(driver, source, data)}
        if driver in ("ELF", "MachO"):
            groups = alias_groups(data)
            if args.check:
                check_alias_families(driver, groups)
            if alias_dir is not None:
                path = alias_dir / (driver.lower() + "-alias-groups.txt")
                outputs[path] = (f"# Generated from lld/{driver}/Options.td at {REVISION}.\n"
                                 + "".join(" ".join(words) + "\n" for words in groups if len(words) > 1))
        for path, result in outputs.items():
            if args.check:
                if not path.exists() or path.read_text() != result:
                    raise SystemExit(f"{path} differs from the LLVM table and Bald extensions")
            else:
                path.write_text(result)


if __name__ == "__main__":
    main()
