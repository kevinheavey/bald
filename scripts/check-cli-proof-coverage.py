"""Audit the CLI milestone's family-to-evidence index against the spelling inventories."""

import argparse
import ast
from collections import defaultdict
from functools import cache
from pathlib import Path
import re
import tomllib


ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "clanker-docs/cli-proof-coverage.md"
NATIVE = ROOT / "crates/bald-driver-options/tests/data"
LINK = re.compile(r"\[([\w.-]+)\]\(\.\./([\w./-]+)\)")
# Allow an explanatory line comment between the proof and its unwind attribute.
PROOF = re.compile(r"^\s*#\[kani::proof\]\s*(?:(?:#\[[^\n]+\]|//[^\n]*)\s*)*fn\s+(\w+)\s*\(", re.MULTILINE)


def inventories():
    files = {p.name.removesuffix("-option-effects.txt"): p for p in NATIVE.glob("*-option-effects.txt")}
    files["wasm"] = ROOT / "crates/bald-wasm-args/tests/data/option-effects.txt"
    return {grammar: {line.split()[0] for line in path.read_text().splitlines()
                      if line.strip() and not line.lstrip().startswith("#")} for grammar, path in files.items()}


@cache
def functions(path, proof):
    if proof:
        return set(PROOF.findall(path.read_text()))
    return {node.name for node in ast.parse(path.read_text()).body if isinstance(node, ast.FunctionDef)}


@cache
def lean_runners():
    workflow = (ROOT / ".github/workflows/aeneas.yml").read_text()
    return [set(re.findall(r"\w+", path.read_text()))
            for path in (ROOT / "scripts").glob("check-*aeneas.sh")
            if f"scripts/{path.name}" in workflow]


@cache
def cataloged():
    """The theorems whose axioms check-crates-aeneas.py checks in CI."""
    workflow = (ROOT / ".github/workflows/aeneas.yml").read_text()
    # Each job runs one shard of the catalogs that its matrix row names.
    shards = {}
    for formats, index, count in re.findall(r"^ *- \{formats: ([\w ]+), shard: (\d+)/(\d+)\}$", workflow, re.M):
        for name in formats.split():
            shards.setdefault(name, []).append((int(index), int(count)))
    if "scripts/check-crates-aeneas.py" not in workflow or not shards:
        raise ValueError("missing the catalog job in aeneas.yml")
    for name, found in shards.items():
        if sorted(found) != [(i, len(found)) for i in range(1, len(found) + 1)]:
            raise ValueError(f"aeneas.yml does not run every shard of the {name} catalog once")
    stems = ["crates-aeneas" if name == "shared" else f"crates-aeneas-{name}" for name in shards]
    return {(module, theorem) for stem in stems
            for crate in tomllib.loads((ROOT / f"scripts/{stem}.toml").read_text()).values()
            for module, theorems in crate.get("modules", {}).items() for theorem in theorems}


@cache
def cli_targets():
    audit = (ROOT / "verification/aeneas/CliAudit.lean").read_text()
    body = re.search(r"\blet\s+targets\s*:\s*List\s+Name\s*:=\s*\[([^\]]*)\]", re.sub(r"--.*", "", audit))
    if not body:
        raise ValueError("missing list of CLI axiom checks")
    return set(re.findall(r"``([\w.]+)", body[1]))


def check_lean(path, name):
    if path.parent != ROOT / "verification/aeneas" or not re.fullmatch(r"(?:[\w.]+\.)?\w+", name):
        raise ValueError(f"unexpected Lean proof link {name} in {path}")
    source = path.read_text()
    namespace, _, theorem = name.rpartition(".")
    if namespace:
        # The CLI checks all of its public contracts in one Lean command.
        block = re.search(rf"^namespace {namespace}\n(.*?)^end {namespace}$", source, re.M | re.S)
        source = block.group(1) if block else ""
        audited = name in cli_targets()
        runner_target = "CliAudit"
    else:
        audited = f"#print axioms {name}" in source.splitlines()
        runner_target = name
    if not re.search(rf"^theorem {theorem}\b", source, re.M):
        raise ValueError(f"missing Lean theorem {name} in {path.name}")
    checked = (path.stem, name) in cataloged() or any({path.stem, runner_target} <= runner for runner in lean_runners())
    if not audited or not checked:
        raise ValueError(f"{path.stem}.{name} is missing from the axiom checks")


def check_link(cell, proof):
    match = LINK.fullmatch(cell)
    if not match:
        raise ValueError(f"expected a linked function, got {cell!r}")
    name, relative = match.groups()
    path = (ROOT / relative).resolve()
    if proof and path.suffix == ".lean":
        check_lean(path, name)
        return
    directory = ROOT / ("crates" if proof else "scripts")
    if not path.is_relative_to(directory) or path.suffix != (".rs" if proof else ".py"):
        raise ValueError(f"unexpected evidence path {relative}")
    if name not in functions(path, proof):
        raise ValueError(f"missing {'Kani proof' if proof else 'survey function'} {name} in {relative}")


def audit():
    families = inventories()
    indexed = defaultdict(set)
    seen = set()
    for number, line in enumerate(DOC.read_text().splitlines(), 1):
        if not line.startswith("|") or line.startswith(("| Grammar ", "| ---")):
            continue
        try:
            grammars, names, rule, proof, survey = (s.strip() for s in line.strip("|").split("|"))
            check_link(proof, True)
            check_link(survey, False)
            if not rule or (grammars, names, proof, survey) in seen:
                raise ValueError("empty rule or duplicate evidence")
            seen.add((grammars, names, proof, survey))
            if grammars == "auto" and names == "dispatch":
                continue
            for grammar in grammars.split(", "):
                if grammar not in families:
                    raise ValueError(f"unknown grammar {grammar}")
                for name in names.split(", "):
                    if name not in families[grammar]:
                        raise ValueError(f"unknown {grammar} family {name}")
                    indexed[grammar].add(name)
        except (ValueError, OSError) as error:
            raise SystemExit(f"{DOC.name}:{number}: {error}") from error
    if set(indexed) != set(families) or not any(g == "auto" for g, _, _, _ in seen):
        raise SystemExit("missing a grammar or automatic dispatch in the evidence index")
    return families, indexed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--unindexed", action="store_true", help="list families without an indexed evidence pair")
    args = parser.parse_args()
    families, indexed = audit()
    for grammar, names in sorted(families.items()):
        print(f"{grammar}: {len(indexed[grammar])}/{len(names)} families with indexed evidence")
        if args.unindexed:
            print("  " + ", ".join(sorted(names - indexed[grammar])))
    print(f"Total: {sum(map(len, indexed.values()))}/{sum(map(len, families.values()))}; dispatch checked separately")
