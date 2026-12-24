"""Check the finite Kani milestone and its source references without running Kani."""

import argparse
from collections import Counter
import csv
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
DOC = ROOT / "clanker-docs/kani-roadmap.md"
STATES = ("Open", "Partial", "Sufficient", "Lean", "Unsuitable")
CLOSED = {"Sufficient", "Lean"}
LEAN_LINK = re.compile(r"\[(\w+)\]\(\.\./verification/aeneas/(\w+)\.lean#L(\d+)\)")
LINK = re.compile(r"\[([\w:-]+)\]\(\.\./(crates/[\w./-]+\.rs)#L(\d+)\)")
# Changing this inventory is a milestone change. Splitting a proof does not add a row.
FAMILIES = {
    "PUB": 8, "MEM": 10, "RES": 9, "LAY": 7, "ELF": 10, "PE": 8, "PDB": 5,
    "MAC": 6, "WAS": 7, "DRV": 7, "INIT": 28, "OPT": 6, "ALT": 6,
}
# Keep stable IDs when upstream removes a production path.
RETIRED = {"PUB7"}  # PE graph cache removed in 99d9fe471e.


def moved_lines(text):
    """Point each link at the line that now holds its function or theorem, if just one does."""
    def move(match):
        name, relative, number = match.groups()
        name = re.escape(name.rpartition("::")[2])
        declared = re.compile(rf"theorem {name}\b" if relative.endswith(".lean") else rf".*\bfn\s+{name}\b")
        try:
            lines = (ROOT / relative).read_text().splitlines()
        except OSError:
            return match[0]
        found = [index for index, line in enumerate(lines, 1) if declared.match(line)]
        if int(number) in found or len(found) != 1:
            return match[0]
        return f"[{match[1]}](../{relative}#L{found[0]})"

    return re.sub(r"\[([\w:-]+)\]\(\.\./((?:crates|verification)/[\w./-]+\.(?:rs|lean))#L(\d+)\)", move, text)


def check_source(link, proof):
    match = LINK.fullmatch(link)
    if not match:
        raise ValueError(f"invalid source link {link}")
    label, relative, number = match.groups()
    path = (ROOT / relative).resolve()
    if not path.is_relative_to(ROOT / "crates"):
        raise ValueError(f"unexpected source path {relative}")
    lines = path.read_text().splitlines()
    index = int(number) - 1
    owner, _, name = label.rpartition("::")
    if not proof and f"bald-{owner}" != Path(relative).parts[1]:
        raise ValueError(f"wrong crate for {label}")
    if not 0 <= index < len(lines) or not re.search(rf"\bfn\s+{re.escape(name)}\b", lines[index]):
        raise ValueError(f"stale location for {label} at {relative} line {number}")
    if proof:
        for line in reversed(lines[:index]):
            if line.strip() == "#[kani::proof]":
                return
            if line.strip() and not line.lstrip().startswith(("#[", "//")):
                break
        raise ValueError(f"{label} has no proof annotation")


def check_lean(link, runner):
    match = LEAN_LINK.fullmatch(link)
    if not match:
        raise ValueError(f"invalid Lean proof link {link}")
    name, module, number = match.groups()
    lines = (ROOT / "verification/aeneas" / f"{module}.lean").read_text().splitlines()
    index = int(number) - 1
    if not 0 <= index < len(lines) or not re.match(rf"theorem {name}\b", lines[index]):
        raise ValueError(f"stale Lean theorem {name} at {module}.lean line {number}")
    if module not in runner or name not in runner or f"#print axioms {name}" not in lines:
        raise ValueError(f"{module}.{name} is missing from the axiom checks")


def replay_source(suite, row):
    if suite == "crates":
        # An edit of another crate is written crate:path.
        crate, _, file = row["file"].rpartition(":")
        return ROOT / "crates" / f"bald-{crate or row['crate']}" / file
    if suite == "dense":
        return ROOT / "crates/bald-ragged-table/src/dense.rs"
    if suite == "relr":
        if file := re.fullmatch(r"encoder/(\w+\.rs)", row["crate"]):
            return ROOT / "crates/bald-elf-relr/src" / file[1]
        if row["crate"] == "auth":
            return ROOT / "crates/bald-aarch64-auth-relr/src/lib.rs"
    elif suite == "wasm" and row["file"] == "common":
        return ROOT / "crates/bald-wasm-memory-layout/src/common.rs"
    elif suite == "wasm-reuse":
        files = runpy.run_path(str(ROOT / "scripts/extract-aeneas-wasm-reuse.py"))["FILES"]
        if row["file"] in files:
            return ROOT / "crates" / files[row["file"]]
    raise SystemExit(f"unknown Lean replay source for {row['case']}")


def lean_replays():
    # Record the suite as well as the ID. Its check script must audit
    # the specific theorems cited in the corresponding roadmap entry.
    cases = {}
    seen = set()
    tables = [(suite, ROOT / f"scripts/{suite}-aeneas-mutations.tsv") for suite in ("relr", "wasm", "wasm-reuse", "dense")]
    # The crates suite has one table for each format.
    tables += [("crates", path) for path in sorted((ROOT / "scripts").glob("crates-aeneas*-mutations.tsv"))]
    for suite, table in tables:
        with table.open(newline="") as stream:
            for row in csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE):
                key = row["case"]
                family = re.fullmatch(r"([A-Z]+)[0-9]+", key.partition(".")[0])
                if suite == "crates" and (not family or family[1] not in FAMILIES):
                    continue
                # These checks exercise encoders outside the fixed roadmap.
                if key.startswith("X") or key in {
                    "PaddedCode", "PaddedData", "RoomStep", "ExactFit",
                    "UlebPair", "UlebFinal", "CommandLocal", "CommandTarget", "CommandDispatch",
                    "MemoryFlags", "MemoryMaximum", "MemoryExponent",
                }:
                    continue
                if key in seen or row["before"] == row["after"] or row["clean"] == row["mutant"]:
                    raise SystemExit(f"invalid Lean replay for {key}")
                if replay_source(suite, row).read_text().count(row["before"]) != 1:
                    raise SystemExit(f"stale Lean mutation for {key}")
                seen.add(key)
                root, suffix, _ = key.partition(".")
                if suffix:
                    if cases.get(root) != suite:
                        raise SystemExit(f"missing primary Lean replay for {key}")
                else:
                    cases[key] = suite
    return cases


def audited_names(suite):
    if suite == "crates":
        return {name for path in (ROOT / "scripts").glob("crates-aeneas*.toml")
                for crate in tomllib.loads(path.read_text()).values()
                for module, theorems in crate.get("modules", {}).items() for name in (module, *theorems)}
    return set((ROOT / f"scripts/check-{suite}-aeneas.sh").read_text().split())


def audit():
    expected = {f"{prefix}{i}" for prefix, size in FAMILIES.items() for i in range(1, size + 1)}
    expected -= RETIRED
    rows = {}
    replays = lean_replays()
    runners = {suite: audited_names(suite) for suite in set(replays.values())}
    text = DOC.read_text()
    for number, line in enumerate(text.splitlines(), 1):
        if not line.startswith("|") or line.startswith(("| ID ", "| ---")):
            continue
        try:
            key, tier, state, target, evidence, claim = (s.strip() for s in line.strip("|").split("|"))
            if key in rows or key not in expected or not claim:
                raise ValueError(f"duplicate, unknown or empty entry {key}")
            allowed = {"B"} if key.startswith("OPT") else {"C"} if key.startswith("ALT") else {"S", "A"}
            if tier not in allowed or state not in STATES:
                raise ValueError(f"invalid tier or state for {key}")
            check_source(target, False)
            if state == "Lean":
                if key not in replays:
                    raise ValueError(f"no Lean replay for {key}")
                runner = runners[replays[key]]
                for link in evidence.split(" · "):
                    check_lean(link, runner)
            elif evidence == "—":
                if state in {"Partial", "Sufficient"}:
                    raise ValueError(f"missing Kani evidence for {key}")
            else:
                for link in evidence.split(" · "):
                    # A row that no proof can settle may still cite Lean.
                    if LEAN_LINK.fullmatch(link):
                        check_lean(link, audited_names("crates"))
                    else:
                        check_source(link, True)
            rows[key] = (tier, state, target.split("]")[0][1:])
        except (ValueError, OSError) as error:
            hint = " (check-kani-roadmap.py --fix updates moved lines)" if "stale" in str(error) else ""
            raise SystemExit(f"{DOC.name} line {number} — {error}{hint}") from error
    if missing := expected - rows.keys():
        raise SystemExit(f"missing IDs {sorted(missing)}")
    lean = {key for key, (_, state, _) in rows.items() if state == "Lean"}
    if mismatch := lean ^ replays.keys():
        raise SystemExit(f"Lean evidence and mutation cases disagree for {sorted(mismatch)}")
    first = text.split("## Original work order", 1)[1].split("## Accounting", 1)[0]
    priority = re.findall(r"\b[A-Z]+[0-9]+\b", first)
    if len(priority) != len(set(priority)) or set(priority) - expected:
        raise SystemExit("duplicate or unknown ID in the starting sequence")
    remaining = sorted((key for key in rows if key not in priority), key=lambda key: "SABC".index(rows[key][0]))
    return {key: rows[key] for key in priority + remaining}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--open", action="store_true", help="list outstanding core properties")
    parser.add_argument("--fix", action="store_true", help="first update the line numbers of moved functions")
    args = parser.parse_args()
    if args.fix:
        DOC.write_text(moved_lines(DOC.read_text()))
    rows = audit()
    # Reject stale edits and newly closed rows with no replay case. This
    # checks the catalog only, never launching a solver during the audit.
    check = subprocess.run(
        [sys.executable, ROOT / "scripts/kani-mutations.py", "--check"], stdout=subprocess.DEVNULL
    )
    if check.returncode:
        raise SystemExit(check.returncode)
    for tier in "SABC":
        counts = Counter(state for t, state, _ in rows.values() if t == tier)
        print(tier, counts.total(), " · ".join(f"{state} {counts[state]}" for state in STATES))
    core = [(key, *row) for key, row in rows.items() if row[0] in {"S", "A"}]
    done = sum(state in CLOSED for _, _, state, _ in core)
    print(f"Core {done}/{len(core)} sufficient, {len(core) - done} outstanding")
    print("Retired " + ", ".join(sorted(RETIRED)))
    if args.open:
        for key, tier, state, target in core:
            if state not in CLOSED:
                print(key, tier, state, target)


if __name__ == "__main__":
    main()
