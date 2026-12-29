"""Check the Lean inventory against source, without building Lean or Aeneas."""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
STATUS = ROOT / "clanker-docs/lean-proof-status.md"
# Each of these records (or sums) needs explicit coverage in the first column.
TRACK = {
    "DriverScopeDisk": "Reads Scope",
    "DriverScopeDiskClaim": "Obligations obligations_iff",
    "DriverProductionObserveInput": "Intake",
    "DriverProductionObserveResolve": "Prepared",
    "DriverProductionObserveCalls": "Entry Gates Output",
    "aeneas/DriverClashNative": "Forks premises",
    "aeneas/DriverSuccessGatesReturn": "Forks Delivered",
    "aeneas/DriverPlacedCommitPublish": "Selected Published",
    "aeneas/DriverPlacedCommitReader": "ReadAt Seen",
    "DriverStages": "DrivesFor driver_system",
    "ClaimStages": "join Pipeline Correct Meanings Chose SelectClaim ScanClaim Ready Completes Stage",
    "LinkReferenceSystemEquivalence": "SystemEquivalentIfFor ClashesFor",
    "LinkRoutes": "Calls Faithful Threads",
    "ArgumentStage": "Settings.ClaimFor Settings.PatternClaimFor",
    "LibraryStage": "LibraryClaim",
    "aeneas/BaldStages": "ParseClaim",
    "SelectionStage": "Chosen.Claim",
    "SlotStage": "Slots.Claim",
    "TablesStage": "TablesClaim",
    "ImageStage": "LayoutClaim",
    "ContentsStage": "ContentsClaim",
    "UnwindStage": "UnwindClaim",
}
LINK = re.compile(r"\[([^]]+)\]\(\.\./verification/([\w/]+)\.lean\)")


def declarations(source):
    """Conventions of these files, including multiline headers and doc comments."""
    source = re.sub(r"/-.*?-/", "", source, flags=re.S)
    names = set()
    fields = {}
    scopes = []
    record = None
    for line in source.splitlines():
        line = line.partition("--")[0].rstrip()
        if not line:
            continue
        if line.startswith(" "):
            if record:
                pattern = r"  (\w+)\s*:" if kind == "structure" else r"  \| (\w+)"
                if match := re.match(pattern, line):
                    field = record + "." + match[1]
                    names.add(field)
                    fields[record].add(field)
            continue
        record = None
        if line.startswith(("namespace ", "section ")):
            scopes.append(line.split()[1] if line.startswith("namespace ") else "")
        elif line == "section":
            scopes.append("")
        elif line.split()[0] == "end" and scopes:
            scopes.pop()
        elif match := re.match(
            r"(?:noncomputable )?(def|abbrev|theorem|structure|inductive) ([\w.']+)", line
        ):
            kind, local = match.groups()
            name = ".".join(filter(None, [*scopes, local]))
            names.add(name)
            if kind in ("structure", "inductive"):
                record = name
                fields[name] = set()
    return names, fields


def check(markdown):
    required = set()
    sources = {}
    for module, records in TRACK.items():
        names, fields = declarations((ROOT / f"verification/{module}.lean").read_text())
        sources[module] = names
        for record in records.split():
            hits = [n for n in names if n == record or n.endswith("." + record)]
            if len(hits) != 1:
                yield f"{module}: tracked {record} has {len(hits)} matches"
                continue
            name = hits[0]
            if name in fields and not fields[name]:
                yield f"{module}: no fields recognized for {name}"
            for item in fields.get(name, {name}):
                required.add((module, item))

    for number, line in enumerate(markdown.splitlines(), 1):
        for match in LINK.finditer(line):
            label, module = match.groups()
            path = ROOT / f"verification/{module}.lean"
            if not path.is_file():
                yield f"{number}: missing {path}"
                continue
            if module not in sources:
                sources[module] = declarations(path.read_text())[0]
            for ref in label.split(", "):
                hits = [n for n in sources[module] if n == ref or n.endswith("." + ref)]
                if len(hits) != 1:
                    yield f"{number}: {module}: {ref} has {len(hits)} matches"
                elif line.startswith("| ") and line[:match.start()].count("|") == 1:
                    required.discard((module, hits[0]))
    for module, name in sorted(required):
        yield f"untracked {module}: {name}"


if __name__ == "__main__":
    errors = list(check(STATUS.read_text()))
    if errors:
        sys.exit("\n".join(errors))
    print("Lean proof inventory references and field coverage OK")
