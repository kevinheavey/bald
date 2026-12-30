#!/usr/bin/env python3
"""List the audited theorems of the proofs that have no example.

A theorem whose hypotheses contradict each other says nothing. An example shows that they don't: a theorem
without hypotheses whose proof hands them all to it, so that the kernel checks that they hold together. The
hypotheses may not rest on anything that this proof only assumes itself.

  scripts/unshown.py --count DIR ~/aeneas   compile all proofs, write what each theorem uses to the new directory
                                            DIR, then the lists. This takes about two hours.
  scripts/unshown.py DIR                    write the lists from such a directory

The lists are verification/aeneas/unshown.tsv and if-it-returns.tsv. clanker-docs/aeneas.md explains them.
"""

import argparse
from collections import defaultdict
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "verification"
CLAIMS = [ROOT / "clanker-docs" / name for name in ("claim-stages.md", "link-claim.md")]
FORMATS = ["shared", "elf", "relink", "pe", "args", "macho", "wasm", "driver"]
# These prove something only if a function returns.
PARTIAL = {"Every", "Gives", "Passed"}
# Stream 130 takes the theorems whose commits name no stream.
UNNAMED = "130"


class Graph:
    """What aeneas-chain.lean writes with `#graph`. A theorem is named MODULE:NAME."""

    def __init__(self, folders):
        self.kind, self.why, self.result, self.entries = {}, {}, {}, defaultdict(set)
        self.uses, self.applies = defaultdict(set), defaultdict(set)
        for folder in folders:
            for path in [folder] if folder.is_file() else sorted(Path(folder).glob("*.tsv")):
                for line in path.read_text().splitlines():
                    name, module, kind, uses, why, result, applies = line.split("\t")
                    key = f"{module}:{name}"
                    self.kind[key], self.why[key], self.result[key] = kind, why.split(), result
                    self.uses[key] |= {*uses.split()}
                    self.applies[key] |= {*applies.split()}
                    self.entries[key].add((folder.name, path.stem))

    def below(self, tops, edges):
        """All that these use, at any distance."""
        found, todo = set(), [*tops]
        while todo:
            if (key := todo.pop()) not in found:
                found.add(key)
                todo += edges.get(key, ())
        return found

    def examples(self, key):
        """The theorems without hypotheses that apply this one, also through others."""
        return sorted(top for top, kind in self.kind.items() if kind in ("closed", "inner") and key in self.below([top], self.applies))

    def shown(self):
        """What the theorems without hypotheses apply."""
        return self.below((key for key, kind in self.kind.items() if kind in ("closed", "inner")), self.applies)


def audited(graph, texts):
    """The theorems whose axioms a file prints."""
    names = {(module, name) for module, text in texts.items() for name in re.findall(r"^#print axioms (\S+)", text, re.M)}
    ends = {(module, name.split(".")[-1]) for module, name in names}

    def listed(key):
        module, name = key.split(":", 1)
        parts = name.split(".")
        return (module, parts[-1]) in ends and any((module, ".".join(parts[i:])) in names for i in range(len(parts)))
    return {key for key in graph.kind if listed(key)}


def unshown(graph, texts, documents):
    """The rows of the first list: priority, theorem, hypotheses and what is known about an example."""
    ours, shown = audited(graph, texts), graph.shown()
    # What an audited theorem uses is no end: an example of that one covers it.
    used = graph.below({other for key in ours for other in graph.uses[key]}, graph.uses)
    words = {*re.findall(r"[\w.'₂]+", documents)}
    proved = predicates(graph, shown)
    rows = []
    for key in ours - shown:
        module, name = key.split(":", 1)
        named = module in words and name.split(".")[-1] in words
        # Ranges and functions that return contradict each other only if the function never returns.
        if graph.kind[key] != "open" or not graph.why[key] or key in used and not named:
            continue
        strong = any(why.partition(":")[0] in ("own", "data", "quantifier") for why in graph.why[key])
        priority = 1 if named else 2 if module in words else 3 if strong else 4
        rows.append((priority, key, " ".join(graph.why[key]), example(graph.why[key], proved)))
    return rows


def predicates(graph, shown):
    """The predicates that some theorem proves without a condition: as its conclusion, or by building the structure."""
    proved = {graph.result[key] for key in shown if graph.kind.get(key) == "closed"}
    return proved | {key.split(":", 1)[1][:-3] for key in shown if key.endswith(".mk")}


def example(why, proved):
    """What the theorem still needs, if other theorems prove its predicates."""
    ours = [word.partition(":")[2] for word in why if word.startswith(("own:", "data:"))]
    if missing := [name for name in ours if name not in proved]:
        return "missing: " + " ".join(name.split(".")[-1] for name in missing)
    if not ours:
        return "none"
    return "partly" if any(word != "shared" and not word.startswith(("own:", "data:")) for word in why) else "apply"


def streams(keys, texts, paths):
    """The stream whose commit first printed the axioms of each theorem, or else most of those in its file. The history is slow to read."""
    if not keys:
        return {}
    files = sorted({paths[key.split(":")[0]] for key in keys})
    log = subprocess.run(["git", "log", "--reverse", "-U0", "-p", "--format=@@@%(trailers:key=Stream,valueonly,separator=%x2C)", "--", *files],
                         cwd=ROOT, stdout=subprocess.PIPE, check=True).stdout.decode(errors="replace")
    first, most, stream, module = {}, defaultdict(lambda: defaultdict(int)), "", ""
    for line in log.splitlines():
        if line.startswith("@@@"):
            stream = line[3:]
        elif line.startswith("+++ "):
            module = Path(line[4:]).stem
        elif line.startswith("+#print axioms "):
            first.setdefault((module, line.split()[2].split(".")[-1]), stream)
            if stream:
                most[module][stream] += 1
    found = {}
    for key in keys:
        module = key.split(":")[0]
        found[key] = first.get((module, key.split(".")[-1].split(":")[-1])) or max(most[module], key=most[module].get, default=UNNAMED)
    return found


def write(graph, out):
    paths = {path.stem: path for path in PROOFS.rglob("*.lean")}
    known = {key.split(":")[0] for key in graph.kind}
    texts = {module: path.read_text() for module, path in paths.items() if module in known}
    rows = unshown(graph, texts, "".join(path.read_text() for path in CLAIMS))
    returns = sorted(key for key in audited(graph, texts)
                     if graph.kind[key] in ("closed", "inner") and graph.result[key].split(".")[-1] in PARTIAL)
    # Rows that stay keep their streams.
    owners = {}
    for name in ("unshown.tsv", "if-it-returns.tsv"):
        if (out / name).exists():
            for line in (out / name).read_text().splitlines()[1:]:
                parts = line.split("\t")
                owners[f"{parts[-4]}:{parts[-3]}" if name == "unshown.tsv" else parts[-2]] = parts[1 if name == "unshown.tsv" else 0]
    owners |= streams([key for key in [*(row[1] for row in rows), *returns] if key not in owners], texts, paths)
    # An entry is named with its catalog, and a module outside of the catalogs with neither.
    entry = lambda key: ",".join(sorted(f"{form} {name}" for form, name in graph.entries[key] if form != "main")) or "main"
    number = lambda stream: (not stream.isdigit(), int(stream) if stream.isdigit() else 0, stream)
    rows.sort(key=lambda row: (row[0], number(owners[row[1]]), entry(row[1]), row[1]))
    (out / "unshown.tsv").write_text("priority\tstream\tentry\tmodule\ttheorem\thypotheses\texample\n" + "".join(
        "\t".join([str(priority), owners[key], entry(key), *key.split(":", 1), why, example]) + "\n" for priority, key, why, example in rows))
    (out / "if-it-returns.tsv").write_text("stream\tentry\ttheorem\tpredicate\n" + "".join(
        "\t".join([owners[key], entry(key), key, graph.result[key]]) + "\n" for key in returns))
    ours = audited(graph, texts)
    opened = {key for key in ours if graph.kind[key] == "open"}
    print(f"{len(ours)} audited theorems, {len(opened)} with hypotheses, {len(opened - graph.shown())} of these without an example. "
          f"{len(rows)} are listed. {len(returns)} others prove something only if a function returns.")


def count(folder, fork):
    """Compile all proofs and write what they use."""
    folder.mkdir(parents=True)
    script = ROOT / "scripts/check-crates-aeneas.py"
    for form in FORMATS:
        subprocess.run([sys.executable, script, "--format", form, "--graph", folder / form, fork], check=True)
    spec = importlib.util.spec_from_file_location("check_crates", script)
    check = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(check)
    # The modules outside of the catalogs, except for the older dynamic linker.
    names = [path.stem for path in sorted(PROOFS.glob("*.lean")) if not path.stem.startswith(("Dyn", "Relr"))
             and (re.search(r"Witness|Example|^SystemClash", path.stem) or re.search(r"^#print axioms", path.read_text(), re.M))]
    modules = folder / "modules"
    modules.mkdir()
    env = os.environ | {"LEAN_PATH": str(modules)}
    subprocess.run([sys.executable, "../scripts/compile-lean.py", "--deps", *names], cwd=PROOFS, env=env, check=True, stdout=subprocess.DEVNULL)
    compiled = [path.stem for path in sorted(modules.glob("*.olean"))]
    (modules / "AeneasChain.lean").write_text((ROOT / "scripts/aeneas-chain.lean").read_text())
    subprocess.run(["lean", "-o", "AeneasChain.olean", "-i", "AeneasChain.ilean", "AeneasChain.lean"], cwd=modules, env=env, check=True)
    (folder / "main").mkdir()
    imports = {name: {*re.findall(r"^import (\S+)", (PROOFS / f"{name}.lean").read_text(), re.M)} for name in compiled}
    left, groups = {*compiled}, 0
    while left:
        # Two modules can define the same name, if none imports both. The later one waits for another group, with those that import it.
        group = {*left}
        while clash := check.write_graph("lean", modules, str(modules), sorted(group), folder / f"main/modules-{groups}.tsv"):
            above = {clash}
            while more := {name for name in group - above if imports[name] & above}:
                above |= more
            if above >= group:
                raise ValueError(f"{clash} cannot be imported")
            group -= above
        left, groups = left - group, groups + 1


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--count", action="store_true", help="compile the proofs first, with this built Aeneas fork")
    parser.add_argument("folder", type=Path)
    parser.add_argument("fork", type=Path, nargs="?")
    args = parser.parse_args()
    folder = args.folder.resolve()
    if args.count:
        if not args.fork:
            parser.error("--count needs the path to a built Aeneas fork")
        count(folder, args.fork.resolve())
    write(Graph([folder / form for form in [*FORMATS, "main"]]), PROOFS / "aeneas")


if __name__ == "__main__":
    main()
