#!/usr/bin/env python3
"""Prove properties of small workspace crates on fresh Aeneas translations.

Usage: scripts/check-crates-aeneas.py [--format F] PATH_TO_BUILT_AENEAS_FORK [CRATE...]

scripts/crates-aeneas.toml lists each crate's extraction roots and Lean
modules. Charon reads the crates through Cargo, so the source is the shipped
one, in two builds: with overflow checks and debug assertions, and with
neither. Where both translate to the same Lean code, Lean checks it once.
Proof modules that import no translation are compiled once for all crates.
Each edit in scripts/crates-aeneas-mutations.tsv is applied to a copy of its
crate, must change the named observation as predicted and must leave the named
theorem without a proof. The proofs that this theorem does not rest on are
skipped there. With --format, the catalog is scripts/crates-aeneas-F.toml and
the edits are in its own mutation file.
--shard I/N checks one of N parts of a catalog, which should take about as long.

With --try, CRATE is one crate of the workspace and the other names are its
functions. The script only translates them and lists what Aeneas rejects:

  scripts/check-crates-aeneas.py --try --keep out ~/aeneas gc-closure crate::drain_pre

With --share TYPE, the script runs no Lean either. It writes that Rust type (such as
bald_elf_abi.Sym), as the given CRATEs have it in Lean, to verification/aeneas/SharedTypes.lean,
and brings the types that are already there up to date.

With --compare REV, the script runs no Lean. It names the crates whose translation is not
the one of the commit REV. changed-proofs.py lists the crates for which that is worth a run.
"""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import FIRST_EXCEPTION, Future, ThreadPoolExecutor, wait
from contextlib import contextmanager
import csv
import importlib.util
import os
from pathlib import Path
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import tomllib

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "verification/aeneas"
REFERENCE = ROOT / "verification"
PROCESSES = 4
# What parallel operations do, and lemmas about them, for entries with `parallel = true`.
PARALLEL = ["ParModel", "ParSum", "ParLaws", "ParMore", "ParWrites"]
# Types that entries with `shared = true` take from here, so that they are the same types in Lean.
TYPES = "SharedTypes"
CHAIN = ROOT / "scripts/aeneas-chain.lean"
# The theorems of today without an example, with the stream that owes it. Only the formats that it names are checked.
LISTED = SRC / "without-example.tsv"
# What the theorems of an entry leave open, since the runs reach something without a meaning, with the stream that looks after it and the reason.
OPEN_RUNS = SRC / "without-meaning.tsv"
FORMATS = ["pe", "macho", "wasm", "args", "elf", "relink", "driver"]
# The lists of theorems without an example or a meaning leave these catalogs out.
UNLISTED = {"driver"}
FIELDS = ["case", "crate", "file", "before", "after", "clean", "mutant", "module", "theorem"]
TOOLCHAIN = "nightly-2026-11-25"
AXIOMS = re.compile(r"(?:does not depend on any axioms|depends on axioms: "
                    r"\[(?:propext|Classical\.choice|Quot\.sound)(?:, (?:Classical\.choice|Quot\.sound))*\])")
# A model that may always fail. Lean finds out which functions that stops.
FAILS = re.compile(r"\bfail\b")
FORBIDDEN = re.compile(r"(?:^|\s)(?:axiom|opaque|sorry|admit|native_decide|bv_decide)\b", re.M)


def borrow(crates, read):
    """Put the entries that these use from other catalogs, written FORMAT/ENTRY, in front of them."""
    found = {}
    for name, crate in crates.items():
        for used in crate.get("uses", []):
            form, _, entry = used.rpartition("/")
            if form:
                others = catalog(None if form == "shared" else form, read)[0]
                deep = [*others[entry]["uses"], entry]
                # Proofs that an entry shares with another name that one's translation.
                for other in [*(others[one]["like"] for one in deep if "like" in others[one]), *deep]:
                    if other in crates or found.setdefault(other, others[other] | {"borrowed": form})["borrowed"] != form:
                        raise ValueError(f"{name} uses {used}, but two catalogs have an entry {other}")
        crate["uses"] = [used.rpartition("/")[2] for used in crate.get("uses", [])]
    return found | crates


def catalog(form, read=None):
    """Share validated dependencies only within this batch of catalogs."""
    if read is None:
        read = {}
    if form in read:
        return read[form]
    stem = f"crates-aeneas-{form}" if form else "crates-aeneas"
    mutations = ROOT / f"scripts/{stem}-mutations.tsv"
    crates = tomllib.loads((ROOT / f"scripts/{stem}.toml").read_text())
    models = crates.pop("models", {})
    with mutations.open(newline="") as stream:
        reader = csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)
        rows = list(reader)
    if reader.fieldnames != FIELDS or len({row["case"] for row in rows}) != len(rows):
        raise ValueError(f"unexpected columns or duplicate cases in {mutations.name}")
    crates = borrow(crates, read)
    for i, (name, crate) in enumerate(crates.items()):
        if "borrowed" in crate:
            continue
        # An entry can replace a shared model, or leave the item arbitrary.
        own = models | crate.get("models", {})
        crate["models"] = {item: body for item, body in own.items() if body != "arbitrary"}
        if not set(crate.setdefault("uses", [])) <= set(list(crates)[:i]):
            raise ValueError(f"{name} uses a crate without an earlier entry")
        # The proofs of a used crate import those of the crates it uses itself.
        crate["uses"] = list(dict.fromkeys(deep for used in crate["uses"] for deep in [*crates[used]["uses"], used]))
        if set(crate) - {"include", "exclude", "types", "functions", "uses", "models", "parallel", "opaque", "labels", "arbitrary", "zeroed", "seconds", "shared", "like"} != {"roots", "cases", "modules"}:
            # An entry can also just join the proofs of others, whose edits cover the code.
            if set(crate) != {"uses", "models", "modules"} or not crate["uses"]:
                raise ValueError(f"unexpected keys for {name}")
            crate["roots"], crate["cases"] = [], None
        if (like := crate.get("like")) and like not in list(crates)[:i]:
            raise ValueError(f"{name} is like a crate without an earlier entry")
        crate["name"] = name
        if any(row["crate"] == name for row in rows) != bool(crate["roots"]):
            raise ValueError(f"no mutation for {name}" if crate["roots"] else f"a mutation for {name}, which has no code")
        there = {module for other in crate["uses"] for module in crates[other]["modules"]} | {
            generated_name(other) for other in [name, *crate["uses"]]} | {*PARALLEL, TYPES}
        # The report about the axioms finds a theorem by its name alone.
        if repeated := [theorem for theorem, times in Counter(sum(crate["modules"].values(), [])).items() if times > 1]:
            raise ValueError(f"{name} has several theorems named {', '.join(repeated)}")
        for j, (module, theorems) in enumerate(crate["modules"].items()):
            text = (SRC / f"{module}.lean").read_text()
            imported = set(IMPORTS.findall(text))
            if late := set(list(crate["modules"])[j:]) & imported:
                raise ValueError(f"{name} lists {module} before {sorted(late)}, which it imports")
            # Another crate's entry would compile it only if both are in the same shard.
            if absent := {other for other in imported
                          if (SRC / f"{other}.lean").exists()} - {*crate["modules"], *there}:
                raise ValueError(f"{name} does not list {sorted(absent)}, which {module} imports")
            check_theorems(module, theorems, text)
    for row in rows:
        source = (ROOT / "crates" / source_crate(row) / row["file"].rpartition(":")[2]).read_text()
        theorems = crates[row["crate"]]["modules"].get(row["module"], [])
        if (not all(row.values()) or row["before"] == row["after"] or row["clean"] == row["mutant"]
                or source.count(row["before"]) != 1 or row["theorem"] not in theorems):
            raise ValueError(f"invalid, stale or ambiguous mutation {row['case']}")
    read[form] = crates, rows
    return read[form]


@contextmanager
def compile_references(crates, out, shared=None):
    modules = references(crates)
    if not modules:
        yield
        return
    cmd = [sys.executable, ROOT / "scripts/compile-lean.py", "--deps", *modules]
    with subprocess.Popen(cmd, cwd=REFERENCE, env={**os.environ, "LEAN_PATH": str(out)}) as build:
        try:
            if shared:
                shared.start(build, modules)
            yield
            if build.wait():
                raise subprocess.CalledProcessError(build.returncode, cmd)
        finally:
            # Interrupt the scheduler, which drains its active Lean children on exit.
            # Popen.__exit__ alone can return early on KeyboardInterrupt.
            if build.poll() is None:
                build.send_signal(signal.SIGINT)
                build.wait()


def shard(crates, rows, index, parts):
    """The names of the crates of part `index`, `crates` with only the modules that it proves, and
    `rows` with only the edits that it makes. `parts` has the seconds of each part, from which
    later catalogs of the same job continue."""
    def size(path):
        return path.stat().st_size / 1_000_000
    # Fitted to a run of 135 crates. Edits read the modules of verification/, which CI keeps compiled.
    costs = {name: {module: 550 * size(SRC / f"{module}.lean") for module in crate["modules"]}
             for name, crate in crates.items()}
    proofs = {name: sum(modules.values()) for name, modules in costs.items()}
    cases = {name: [] for name in crates}
    for row in rows:
        cases[row["crate"]].append(row)
    edits = {name: len(cases[name])
             * (7 + 10 * sum(size(REFERENCE / f"{module}.lean") for module in sorted(references([crate]))))
             for name, crate in crates.items()}
    # A few have slow proofs, and an entry gives the time of all.
    edits |= {name: max(crate["seconds"] - proofs[name], 0) for name, crate in crates.items() if "seconds" in crate}
    linked = {used for crate in crates.values() for used in crate["uses"]}

    def divide(name):
        """Yield the proof modules, mutations and mutation time of each piece."""
        crate, own = crates[name], cases[name]
        count = 1 + int(edits[name] // 1000)
        if count == 1:
            yield crate["modules"], own, edits[name]
            return
        listed = list(crate["modules"])
        proof = costs[name]
        modules = {module: {module, *dependencies(module, listed)} for module in dict.fromkeys(
            row["module"] for row in own)}
        share = {module: sum(proof[m] for m in listed if m in used) / proofs[name] for module, used in modules.items()}
        # The time to translate an edit does not depend on its proofs, and is about half of it.
        work = {row["case"]: 1.5 + share[row["module"]] for row in own}
        own.sort(key=lambda row: (share[row["module"]], row["module"]))
        found, done, total = [[] for _ in range(count)], 0, sum(work.values())
        for row in own:
            found[int((done + work[row["case"]] / 2) * count / total)].append(row)
            done += work[row["case"]]
        # The last nonempty part proves the whole crate, the others only what their edits rest on.
        found = [part for part in found if part]
        for part in found:
            # Every part observes the cases.
            needed = set(dependencies(crate["cases"], listed)).union(*(modules[row["module"]] for row in part))
            yield (listed if part is found[-1] else [m for m in listed if m in needed],
                   part, edits[name] * sum(work[row["case"]] for row in part) / total)

    # Pieces can share some proof modules. A dependent always needs the full crate.
    jobs = []
    for name, crate in crates.items():
        if "borrowed" in crate:
            continue
        dependencies_cost = {(used, m): cost for used in crate["uses"] for m, cost in costs[used].items()}
        for modules, mutations, seconds in divide(name):
            required = dependencies_cost | {(name, m): costs[name][m] for m in modules}
            jobs.append((name, required, mutations, seconds))

    def rank(job):
        name = job[0]
        uses = max((proofs[used] for used in crates[name]["uses"]), default=proofs[name] if name in linked else 0)
        return -uses, -proofs[name] - edits[name]

    def duration(job):
        _, required, _, seconds = job
        return sum(required.values()) + seconds

    def split(order, together):
        seconds, chosen, proved = list(parts), [], [set() for _ in parts]
        for name, required, mutations, edit_time in order:
            needs = [sum(cost for module, cost in required.items() if module not in done) for done in proved]
            i = min(range(len(parts)), key=lambda i: seconds[i] + together * needs[i])
            seconds[i] += needs[i] + edit_time
            proved[i].update(required)
            if i == index - 1:
                chosen.append((name, mutations))
        return seconds, chosen, proved[index - 1]

    # Group users of expensive proofs, or place the longest individual pieces first
    # so small independent jobs can fill the gaps. Try different costs for repeated proofs.
    orders = [sorted(jobs, key=rank), sorted(jobs, key=duration, reverse=True)]
    candidates = (split(order, weight) for order in orders for weight in range(1, 9))
    parts[:], chosen, proved = min(candidates, key=lambda found: (max(found[0]), sum(found[0])))
    wanted = {name for name, _ in chosen}
    return wanted, {name: crate if name not in wanted else {**crate, "modules": {
        module: theorems for module, theorems in crate["modules"].items() if (name, module) in proved}}
        for name, crate in crates.items()}, [row for _, mutations in chosen for row in mutations]


def shard_number(text):
    match = re.fullmatch(r"([1-9]\d*)/([1-9]\d*)", text)
    if not match or int(match[1]) > int(match[2]):
        raise argparse.ArgumentTypeError("expected I/N with 1 <= I <= N")
    return int(match[1]), int(match[2])


def source_crate(row):
    """The edited crate: the translated one, unless the file names another as `crate:path`."""
    return f"bald-{row['file'].rpartition(':')[0] or row['crate']}"


IMPORTS = re.compile(r"^(?:public |meta )*import\s+(?:all\s+)?(\w+)", re.M)


def imports(path):
    return IMPORTS.findall(path.read_text())


def check_theorems(module, theorems, text):
    """Index exact audit lines and declaration names once per module."""
    if not theorems:
        return
    lines = set(text.splitlines())
    declared = {match[1] for line in lines if line.startswith("theorem ") and (match := re.match(r"theorem (\S+)", line))}
    for theorem in theorems:
        # Quoted Lean identifiers can contain spaces.
        if not theorem or re.search(r"\s", theorem):
            pattern = re.compile(rf"theorem {re.escape(theorem)}(?:\s|$)")
            if any(map(pattern.match, lines)):
                declared.add(theorem)
        if theorem not in declared or f"#print axioms {theorem}" not in lines:
            raise ValueError(f"{module}.{theorem} is missing or unaudited")


def header(path):
    """The full names of all modules that a file imports."""
    lines = re.match(r"(?:(?:module|(?:public |meta )*import .*|--.*|)\n)*", path.read_text())[0]
    return re.findall(r"^(?:public |meta )*import\s+(?:all\s+)?(\S+)", lines, re.M)


def references(crates):
    """The modules of verification/ that the crates' proofs import, in import order."""
    found, own = [], {module for crate in crates for module in crate["modules"]}

    def visit(name):
        path = REFERENCE / f"{name}.lean"
        if name not in found and path.exists():
            for other in imports(path):
                visit(other)
            found.append(name)
    for module in own:
        for name in imports(SRC / f"{module}.lean"):
            if name not in own:
                visit(name)
    if clash := set(found) & own:
        raise ValueError(f"both proof directories have {sorted(clash)}")
    return found


def generated_name(crate):
    return "".join(part.capitalize() for part in crate.split("-"))


def proof(crate, module):
    """The text of a proof module. If it is about the entry that this one is `like`, it is about this one instead."""
    text = (SRC / f"{module}.lean").read_text()
    if like := crate.get("like"):
        text = re.sub(rf"^import {generated_name(like)}$", f"import {generated_name(crate['name'])}", text, flags=re.M)
        text = re.sub(rf"\bbald_{like.replace('-', '_')}\b", f"bald_{crate['name'].replace('-', '_')}", text)
    return text


def dependencies(target, modules):
    needed, todo = set(), [target]
    while todo:
        for name in imports(SRC / f"{todo.pop()}.lean"):
            if name in modules and name not in needed:
                needed.add(name)
                todo.append(name)
    return [name for name in modules if name in needed]


def reads_code(module, generated, known):
    """Whether a proof module imports a translation, directly or through another one."""
    if module not in known:
        path = SRC / f"{module}.lean"
        known[module] = module in generated or path.exists() and any(
            [reads_code(name, generated, known) for name in imports(path)])
    return known[module]


def split_blocks(text):
    """The text up to the namespace, its declarations with their comments, and the end."""
    start, end = re.search(r"^namespace .*\n", text, re.M).end(), text.rindex("\nend ")
    return text[:start], re.split(r"\n(?=/-- )", text[start:end]), text[end:]


def declaration(block):
    """The kind and name of a declaration, and its text without comments and line breaks."""
    code = " ".join(re.sub(r"/-.*?-/", "", block, flags=re.S).split())
    found = re.match(r"(?:@\[.*?\] ?)*(axiom|def|abbrev|structure|inductive|impl_def) ([\w.«»']+)", code)
    return (*found.groups(), code) if found else ("", "", code)


class SharedTypes:
    """What SharedTypes.lean declares. Aeneas wrote its structures, enumerations and newtypes. The class `Foreign` there has
    the types without a definition, and functions about them. An entry takes from it all that it would declare itself."""

    def __init__(self, root=ROOT):
        self.path = root / f"verification/aeneas/{TYPES}.lean"
        if not self.path.exists():
            raise ValueError(f"there is no {TYPES}.lean")
        self.head, _, self.body = self.path.read_text().partition("\nvariable {σ : Type} [Foreign σ]\n")
        self.declared, self.foreign = {}, {}
        for block in self.body.split("\n\n"):
            kind, name, code = declaration(block)
            if not name:
                continue
            if foreign := re.search(r"^(?:@\[.*?\] ?)*(?:abbrev|def) \S+(.*?) := Foreign\.\w+$", code):
                self.foreign[name] = foreign[1].removeprefix(" :").strip()
            self.declared[name] = code
        self.words = {name: set(re.findall(r"[\w«»'][\w.«»']*", code)) & set(self.declared) - {name}
                      for name, code in self.declared.items()}

    def needs(self, names):
        """These declarations and those that they name."""
        found, todo = set(), list(names)
        while todo:
            if (name := todo.pop()) not in found:
                found.add(name)
                todo += self.words[name]
        return found

    def text(self, names):
        """What an entry that takes these names reads from the file."""
        return "\n".join([self.head, *(self.declared[name] for name in sorted(self.needs(names)))])

    def renew(self, paths, added):
        """Take the declarations here, and `added`, from these translations, so that each follows those that it names."""
        found = {}
        for path in paths:
            for block in split_blocks(path.read_text())[1]:
                kind, name, code = declaration(block)
                if name in {*self.declared, *added} - set(self.foreign) and kind != "axiom":
                    if found.setdefault(name, (code, block))[0] != code:
                        raise ValueError(f"{name} in {path.name} differs from another translation")
        if absent := set(added) - set(found):
            raise ValueError(f"no translation defines {sorted(absent)}")
        blocks = {name: block for block in self.body.split("\n\n") if (name := declaration(block)[1])}
        blocks |= {name: re.sub(r"/-.*?-/\n?", "", block, flags=re.S).strip() for name, (_, block) in found.items()}
        order = []

        def place(name):
            if name in blocks and name not in order:
                words = re.findall(r"[\w«»'][\w.«»']*", blocks[name])
                for other in words:
                    if other != name:
                        place(other)
                order.append(name)
        for name in list(blocks):
            place(name)
        self.path.write_text("\n\n".join([f"{self.head}\nvariable {{σ : Type}} [Foreign σ]", *(blocks[name] for name in order),
                                          f"end {TYPES}\n"]))

    def bound(self):
        """The declarations that depend on the class of foreign types."""
        return {name for name in self.declared if self.needs([name]) & set(self.foreign)}

    def aliases(self, names):
        """The names under which proofs know these declarations: with constructors, fields and what Lean derives."""
        found = []
        for name in names:
            code = self.declared[name]
            found.append(name)
            kind, _, _ = declaration(code)
            if kind == "structure":
                body = code.partition(" where ")[2]
                found += [f"{name}.{part}" for part in ["mk", "mk.inj", "mk.injEq", "casesOn", "rec", *re.findall(r"([\w«»']+) :(?!=)", body)]]
            elif kind == "inductive":
                found += [f"{name}.casesOn", f"{name}.rec"]
                for part, rest in re.findall(r"\| ([\w«»']+) ([^|]*)", code.partition(" where ")[2]):
                    found += [f"{name}.{part}"] + [f"{name}.{part}.inj", f"{name}.{part}.injEq"] * (":" in rest and not re.fullmatch(rf": {re.escape(name)}\s*", rest))
        return found

    def take(self, path, models):
        """Remove the shared declarations from a translation. Each must be the text that Aeneas just wrote, and a foreign type
        may have no definition or model here, so that every entry means the same by it. Return the names."""
        head, blocks, end = split_blocks(path.read_text())
        kept, taken = [], set()
        for block in blocks:
            kind, name, code = declaration(block)
            if name not in self.declared:
                kept.append(block)
                continue
            if name in self.foreign:
                signature = re.search(rf"axiom {re.escape(name)}(.*)$", code)
                if name in models:
                    raise ValueError(f"{path.name} has a model of {name}, which is arbitrary in {TYPES}.lean")
                if not signature:
                    raise ValueError(f"{path.name} defines {name}, which is arbitrary in {TYPES}.lean")
                if (signature := signature[1].strip().removeprefix(":").strip()) != (self.foreign[name] or "Type"):
                    raise ValueError(f"{name} has the type {signature} in {path.name}, but {self.foreign[name]} in {TYPES}.lean")
            elif kind == "axiom":
                raise ValueError(f"{path.name} leaves {name} without a definition, but {TYPES}.lean has one: include it")
            elif code != self.declared[name]:
                raise ValueError(f"{name} differs from {TYPES}.lean in {path.name}. Translate the shared types again.\n"
                                 f"{TYPES}.lean: {self.declared[name]}\n{path.name}: {code}")
            taken.add(name)
        # A type can only be the same if all that it consists of is.
        if absent := self.needs(taken) - taken:
            raise ValueError(f"{path.name} takes types from {TYPES}.lean, but not {sorted(absent)}, which they need")
        head = head.replace("public import Aeneas\n", f"public import Aeneas\npublic import {TYPES}\n", 1)
        listed = " ".join(self.aliases(name for name in self.declared if name in taken))
        # `x.f` looks for the function next to the type of `x`.
        own, functions = re.search(r"^namespace (\S+)$", head, re.M)[1], {}
        for block in kept:
            kind, name, _ = declaration(block)
            owner, _, function = name.rpartition(".")
            if owner in taken and kind in {"def", "axiom"}:
                # Some are words of Lean, such as `at`.
                functions.setdefault(owner, []).append(f"«{function.strip('«»')}»")
        end = f"{end.rstrip()}\n" + "".join(
            f"\nnamespace {TYPES}.{owner}\nexport {own}.{owner} ({' '.join(names)})\nend {TYPES}.{owner}\n"
            for owner, names in functions.items())
        path.write_text(f"{head}export {TYPES} ({listed})\n" + "\n".join(kept) + end)
        return taken


def late_calls(text, types, functions):
    """Give foreign functions a class of their own, before their first use, if
    their signatures name translated types. Those follow the class for foreign types."""
    axioms = {name: re.search(rf"\naxiom\s+{re.escape(name)}\s*:(\s*(?:.+\n)+)", text) for name in functions}
    declared = set(re.findall(r"^(?:structure|inductive|def) ([\w.]+)", text, re.M))
    if not all(axioms.values()) or not any(
            word in declared for match in axioms.values() for word in re.findall(r"[\w.]+", match[1])):
        return None
    for match in axioms.values():
        # Its documentation and attributes start after a blank line.
        start = text.rindex("\n\n", 0, text.index(match[0]) + 1)
        text = text[:start + 1] + text[text.index(match[0]) + len(match[0]):]
    names = "|".join(map(re.escape, functions))
    code = re.sub(r"/--.*?-/", lambda doc: " " * len(doc[0]), text, flags=re.S)
    use = re.search(rf"(?<![\w.])(?:{names})(?![\w.])", code)
    if not use:
        raise ValueError("no use of the foreign functions")
    at = text.rindex("\n\n", 0, use.start()) + 2
    calls = [re.sub(r"[\w.]+", lambda word: f"Foreign.type{types.index(word[0])}" if word[0] in types else word[0],
                    match[1].rstrip()) for match in axioms.values()]
    fields = "".join(f"  function{i} :{call}\n" for i, call in enumerate(calls))
    bodies = "".join(f"def {name} :{call} :=\n  ForeignCalls.function{i}\n\n"
                     for i, (name, call) in enumerate(zip(functions, calls)))
    return (f"{text[:at]}class ForeignCalls (model : outParam Type) [Foreign model] where\n{fields}"
            f"variable [ForeignCalls σ]\n\n{bodies}{text[at:]}")


def bind_foreign(path, types, functions, shared=False):
    """Make undeclared foreign types and functions arbitrary parameters of the translation."""
    if not types and not functions:
        if shared:
            head, blocks, end = split_blocks(path.read_text())
            path.write_text(head + f"export {TYPES} (Foreign)\nvariable {{σ : Type}} [Foreign σ]\n" + "\n".join(blocks) + end)
        return
    text = path.read_text()
    fields = []
    for i, name in enumerate(types):
        axiom = f"\naxiom {name} : Type\n"
        if text.count(axiom) != 1:
            raise ValueError(f"expected one undeclared type {name} in {path.name}")
        text = text.replace(axiom, f"\nabbrev {name} := Foreign.type{i}\n")
        fields.append(f"  type{i} : Type\n")

    def own(signature):
        # The class precedes the names of its types.
        for i, name in enumerate(types):
            signature = re.sub(rf"(?<![\w.]){re.escape(name)}(?![\w.])", f"type{i}", signature)
        return signature
    # Without foreign types, one class can stand at the first use.
    calls = late_calls(text, types, functions) if types else None
    if calls:
        text, functions = calls, []
    for i, name in enumerate(functions):
        # A signature ends at the blank line before the next declaration.
        text, count = re.subn(rf"\naxiom\s+{re.escape(name)}\s*:(\s*(?:.+\n)+)",
                              lambda match: fields.append(f"  function{i} :{own(match[1])}")
                              or f"\ndef {name} :{match[1].rstrip()} :=\n  Foreign.function{i}\n", text)
        if count != 1:
            raise ValueError(f"expected one undeclared function {name} in {path.name}")
    base = f" extends {TYPES}.Foreign model" if shared else ""
    parameters = (f"class Foreign (model : outParam Type){base} where\n" + "".join(fields)
                  + "variable {σ : Type} [Foreign σ]\n")
    if types:
        start = re.search(r"^namespace .*\n", text, re.M).end()
    else:
        # The signatures can name the crate's own types, which come earlier.
        start = text.rfind("\n/--", 0, min(text.index(f"\ndef {name} :") for name in functions)) + 1
    path.write_text(f"{text[:start]}{parameters}\n{text[start:]}")


def without_unused(signature):
    """Lean cannot infer an implicit type that the rest does not mention, such as an allocator."""
    for binder in re.findall(r"\{\w+ : Type\} ?", signature):
        if len(re.findall(rf"\b{re.split(r'[{ ]', binder)[1]}\b", signature)) == 1:
            signature = signature.replace(binder, "")
    return signature


def bind_rest(path, models, outer=frozenset()):
    """Make every foreign item without a model an arbitrary parameter. The types that the
    signatures name move to the front, so one class can hold all of the functions. `outer` has
    the shared declarations that depend on foreign types."""
    text = path.read_text()
    start = re.search(r"^namespace .*\n", text, re.M).end()
    blocks = re.split(r"\n(?=/-- )", text[start:text.rindex("\nend ")])
    end = text[text.rindex("\nend "):]
    word = re.compile(r"[\w«»'][\w.«»']*")
    declared = re.compile(r"^(axiom|def|abbrev|structure|inductive)\s+([\w.«»']+)(.*)", re.M | re.S)
    names, words, fields, types, functions = {}, [], {}, [], []
    for i, block in enumerate(blocks):
        found = declared.search(block)
        kind, name, rest = found.groups() if found else ("", "", "")
        names[name] = i
        # The name of a field or argument is not a use.
        words.append(set(word.findall(re.sub(r"[\w«»']+\s*:(?!=)", ":", rest))))
        if kind == "axiom" and name not in models:
            rest = without_unused(re.sub(r"\bType _", "Type", rest).strip())
            item = types if re.search(r":\s+Type$", rest) else functions
            field = f"{'type' if item is types else 'function'}{len(item)}"
            item.append(f"  {field} {rest}\n")
            fields[i] = name, field, item is types
    if not fields:
        return
    front, todo = set(), [i for i, (_, _, is_type) in fields.items() if is_type]
    for i, (name, _, is_type) in fields.items():
        if not is_type:
            todo += [names[other] for other in words[i] if other in names and other != name]
    while todo:
        i = todo.pop()
        if i in front:
            continue
        if i in fields and not fields[i][2]:
            raise ValueError(f"a signature in {path.name} needs {fields[i][0]}")
        front.add(i)
        todo += [names[other] for other in words[i] if other in names and names[other] != i]
    # Longest names first, since a class cannot see the abbreviations for its own types.
    own = sorted(((name, field) for name, field, is_type in fields.values() if is_type), key=lambda pair: -len(pair[0]))
    for name, field in own:
        types = [re.sub(rf"(?<![\w.]){re.escape(name)}(?![\w.])", field, line) for line in types]
    for i, (name, field, is_type) in fields.items():
        blocks[i] = (f"abbrev {name} := Foreign.{field}\n" if is_type
                     else f"def {name} := @Calls.{field} σ _ _\n")
    base = f" extends {TYPES}.Foreign model" if outer else ""
    foreign = (f"class Foreign (model : outParam Type){base} where\n" + "".join(types)
               + "variable {σ : Type} [Foreign σ]\n")
    calls = ("class Calls (model : outParam Type) [Foreign model] where\n" + "".join(functions)
             + "variable [Calls σ]\n")
    # `impl_def` leaves out the section's variables, so one that uses them binds its own.
    bound = {name for name, _, _ in fields.values()} | outer
    for i, block in enumerate(blocks):
        found = re.search(r"^(def|abbrev|structure|inductive|impl_def)\s+([\w.«»']+)", block, re.M)
        # The name of a field is not a use.
        if found and bound & set(word.findall(re.sub(r"[\w«»']+\s*:", ":", block[found.end():]))):
            bound.add(found[2])
            if found[1] == "impl_def":
                blocks[i] = block[:found.end()] + " {σ : Type} [Foreign σ] [Calls σ]" + block[found.end():]
    aliases, blocks[0] = re.match(r"((?:export .*\n)*)(.*)", blocks[0], re.S).groups()
    order = ([aliases + foreign] + [blocks[i] for i in sorted(front)] + [calls]
             + [block for i, block in enumerate(blocks) if i not in front])
    path.write_text(text[:start] + "\n".join(order) + end)


def move_forward(text, own):
    """Aeneas sees no calls in a function without a body, so what its model calls can come later. Move that before the model."""
    start = re.search(r"^namespace .*\n", text, re.M).end()
    blocks = re.split(r"\n(?=/-- )", text[start:text.rindex("\nend ")])
    end = text[text.rindex("\nend "):]
    declared = [re.search(r"^(?:def|abbrev|structure|inductive)\s+([\w.«»']+)", block, re.M) for block in blocks]
    names = [found and found[1] for found in declared]
    for name in own:
        if name not in names:
            continue
        at, todo, moved = names.index(name), [names.index(name)], set()
        while todo:
            words = set(re.findall(r"[\w«»'][\w.«»']*", re.sub(r"/--.*?-/", "", blocks[todo.pop()], flags=re.S)))
            found = {i for i in range(at + 1, len(blocks)) if names[i] in words} - moved
            moved |= found
            todo += found
        if moved:
            order = [*range(at), *sorted(moved), *(i for i in range(at, len(blocks)) if i not in moved)]
            blocks, names = [blocks[i] for i in order], [names[i] for i in order]
    return text[:start] + "\n".join(blocks) + end


def bind_models(path, models, own=()):
    """Define foreign items by the catalog's models. The body `fail` is for
    a function that no proved call reaches. One that starts with `: TYPE := `
    replaces the declared type after its binders."""
    text = path.read_text()

    def define(match):
        name, signature = match[1], match[2].replace("Type _", "Type")
        signature = without_unused(signature)
        if name not in models:
            raise ValueError(f"no model of {name} in {path.name}")
        body = "by intros; exact fail .undef" if models[name] == "fail" else models[name]
        if body.startswith(": "):
            # Aeneas prints a function type before an arrow without its parentheses.
            binders = re.match(r"(?:\s*(?:\{[^}]*\}|\([^)]*\)))*", signature)[0]
            own, body = body[2:].split(" := ", 1)
            signature = f"{binders} : {own}"
        kind = "abbrev" if signature.rstrip().endswith(": Type") else "def"
        return f"{kind} {name}{signature.rstrip()} :=\n  {body}\n\n"
    text = re.sub(r"^axiom\s+([\w.]+)(.*?)\n\n", define, text, flags=re.M | re.S)
    # A model holds only for small types, and `impl_def` does not lower the universe of its own.
    text = re.sub(r"^impl_def\s.*?\n\n", lambda block: block[0].replace("Type _", "Type")
                  if any(name in models for name in re.findall(r"[\w.]+", block[0])) else block[0],
                  text, flags=re.M | re.S)
    # The trait's own name hides the type here.
    text = re.sub(r"(^structure anyhow\.__private\.not\.Bool .*\n  not : Self → Result) Bool$",
                  r"\1 _root_.Bool", text, flags=re.M)
    # A variable called `bind` clashes with Lean's functions of that name in a pattern.
    text = re.sub(r"^def\s(?:.+\n)+", lambda block: re.sub(r"(?<![\w.])bind\b(?!\s*:=)", "bind_", block[0])
                  if "| some bind =>" in block[0] else block[0], text, flags=re.M)
    text = move_forward(text, own)
    path.write_text(text.replace("\nnamespace ", "\nset_option linter.style.nameCheck false\n\nnamespace ", 1))


def bind_cast_tags(path):
    """Name the concrete Zeroable dictionaries used by the readers of files.

    Use the printed type without unfolding it. Check it independently against
    the owner of the instance. In particular, never accept a supplied tag or
    drop arguments from a type application. Lean checks the resulting tags
    again at the uses of the actual AnyBitPattern dictionaries in both worlds.
    """
    text = path.read_text()
    trait = r"bytemuck\.zeroable\.Zeroable"
    text, count = re.subn(rf"^(structure {trait} \(Self : Type(?: _)?\) where)\n\n",
                          r"\1\n  tag : String\n\n", text, flags=re.M)
    if count != 1:
        raise ValueError(f"expected one empty Zeroable trait in {path.name}")
    names, owners = set(), set()

    def tag(match):
        owner, name = match.groups()
        expected = f"Std.{owner}" if re.fullmatch(r"[UI](?:8|16|32|64|128|size)", owner) else owner
        if name != expected:
            raise ValueError(f"wrong Zeroable type {name} for {owner}")
        if name in names:
            raise ValueError(f"duplicate Zeroable tag {name}")
        names.add(name)
        owners.add(owner)
        return match[0].split("{")[0] + '{\n  tag := "' + name + '"\n}'

    instance = r"([\w.]+)\.Insts\.BytemuckZeroableZeroable"
    text = re.sub(rf"^(?:def|impl_def)\s+{instance}\s*:\s*{trait}\s+([\w.]+)\s*:=\s*\{{\s*\}}$",
                  tag, text, flags=re.M)
    # Every reference needs a definition. Also reject unrecognized definitions
    # even when the extractor changed the spelling of the instance name.
    declarations = re.findall(rf"^(?:def|impl_def)\s+\S+\s*:\s*{trait}\b", text, re.M)
    if not names or len(declarations) != len(names) or set(re.findall(instance, text)) != owners:
        raise ValueError(f"missing or unsupported Zeroable instance in {path.name}")
    path.write_text(text)


def bind_zeroed(path, types):
    """Give structures that Rust can allocate zeroed their value of zeros, for models of the allocation."""
    text = path.read_text()
    for name in types:
        text, count = re.subn(rf"(\nstructure {re.escape(name)} where\n(?:.+\n)+)", r"\1deriving Inhabited\n", text)
        if count != 1:
            raise ValueError(f"expected one structure {name} in {path.name}")
    path.write_text(text)


def bind_image(path):
    """Let the pointer to an output image hold the bytes that it points to. Rust changes them only through a handle that
    it borrows, which Aeneas returns changed. The catalog has models of the functions that lend a range."""
    text = path.read_text()
    text, count = re.subn(r"^(structure bald_parallel_write\.SharedMut \(T : Type _\) where\n  ptr : )MutRawPtr T$", r"\1Slice T",
                          text, flags=re.M)
    if count:
        path.write_text(text.replace("MutRawPtr Std.U8", "Slice Std.U8"))


def bind_parallel(path):
    """Use ParModel's bald-par and Rayon in place of the generated declarations,
    whose traits Lean rejects. One that ParModel lacks is an error in Lean.
    The number of threads stays foreign, for an entry to model or to leave arbitrary."""
    text = path.read_text()
    foreign = r"\[(?:bald_par|rayon|rayon_core)::(?!(?:\S+::)?current_num_threads\])"
    text = re.sub(rf"^/-- (?:Trait \w+: )?{foreign}(?:.+\n)+\n", "", text, flags=re.M)
    # The accessors of what a closure captures have no such heading.
    text = re.sub(r"^(?:@\[simp\]\n)?(?:def|theorem) bald_par\.\S+\.closure\._\d+(?:\._simpLemma_)? (?:.+\n)+\n", "", text, flags=re.M)

    # A call on `&mut` items returns what it leaves in them, which the
    # instances of Fn cannot say. A sequential call has no instance of Fn itself.
    # The closures of `for_each_par` and the like take a `Par` before the item. A parameter
    # of the instance can be a function, too, so its own type is the last.
    instance = r"^/-- Trait implementation: \[(.*)::\{impl core::ops::function::%s<\((.*,|&'\w+ bald_par::Par, .*)\), .*\n(?:.+\n)+\n"

    def writes(match):
        """Whether the items are `&mut` borrows or structures that hold some."""
        # Nothing writes through a shared borrow of a `&mut` borrow.
        if re.search(r"&'\w+ mut ", re.sub(r"&'\w+ &'\w+ mut ", "", match[2])):
            return True
        parts = re.search(r".*: core\.ops\.function\.Fn (?:\([^()]*\)|\S+) (.+?) := \{.*\bcall := (\S+)", " ".join(match[0].split()))
        call = parts and re.search(rf"^def\s+{re.escape(parts[2])}\s(.*?)\s:= do$", text, re.M | re.S)
        item = call and re.search(r"\(tupled_args : (.+?)\) : Result (.+)", " ".join(call[1].split()))
        return bool(item) and parts[1] == f"{item[1]} {item[2][1:].removesuffix(f' × {item[1]})')}"
    writers = {match.groups() for match in re.finditer(instance % "Fn", text, re.M) if writes(match)}

    def retype(match):
        if match.groups() not in writers:
            return match[0]
        if "function::Fn<" not in match[0]:
            return ""
        # The type of the instance, not that of an `Fn` among its parameters.
        block, count = re.subn(r":\s+core\.ops\.function\.Fn\s[^:]*:=.*?\scall :=\s+(.+?)\n\}", r":= bald_par.Writes.mk (\n    \1)",
                               match[0], flags=re.S)
        if count != 1:
            raise ValueError(f"unexpected closure instance in {path.name}\n{match[0]}")
        return block
    text = re.sub(instance % r"\w+", retype, text, flags=re.M)
    # Items with borrows inside go back to the vector that lent them.
    text = re.sub(r"(let \(\w+, \w+_back\) ←\s+)(bald_par\.Par\.into_iter|rayon\.iter\.ParallelIterator\.map)(?:\.default)?\s", r"\1\2.lent ", text)
    text = re.sub(r"(let \(\w+, \w+\) ←\s+rayon\.iter\.ParallelIterator\.collect)\.default(\s+\()"
                  r"rayon\.iter\.map\.Map\.Insts\.RayonIterParallelIterator\s", r"\1.lent\2bald_par.Lent.mk ", text)
    # A provided method of an iterator whose type is a parameter.
    text = re.sub(r"(\w+\.ParallelIteratorInst)\.map\s", r"rayon.iter.ParallelIterator.map.default \1 ", text)
    # Aeneas also expects borrows back from `enumerate` on shared borrows of `&mut` borrows. There are none.
    text = re.sub(r"let \((\w+), _\)( ←\s+rayon\.iter\.IndexedParallelIterator\.enumerate\.default\s+\(rayon\.slice\.Iter\.Insts\.)", r"let \1\2", text)
    # Closures that write to their items and return a value, with `reduce` or `collect` at the end. A filter before them looks at the same items.
    text = re.sub(r"(let \(\w+, \w+\) ←\s+rayon\.iter\.ParallelIterator\.reduce)\.default(\s+\()rayon\.iter\.map\.Map\.Insts\.RayonIterParallelIterator\s",
                  r"\1.wrote\2bald_par.Storing.map ", text)
    text = "\n\n".join(block.replace("ParallelIterator.map.lent ", "ParallelIterator.map.wrote ") if "ParallelIterator.reduce.wrote" in block else block
                       for block in text.split("\n\n"))
    filtered = r"\(rayon\.iter\.filter\.Filter\.Insts\.RayonIterParallelIterator\s"
    text = re.sub(r"(let \(\w+, \w+_back\) ←\s+rayon\.iter\.ParallelIterator\.filter)\.default\s", r"\1.wrote ", text)
    text = re.sub(rf"(let \(\w+, \w+_back\) ←\s+rayon\.iter\.ParallelIterator\.flat_map_iter)\.default(\s+){filtered}", r"\1.wrote\2(bald_par.Filtered.mk ", text)
    text = re.sub(rf"(let \(\w+, \w+\) ←\s+rayon\.iter\.ParallelIterator\.collect)\.default(\s+)\(rayon\.iter\.flat_map_iter\.FlatMapIter\.Insts\.RayonIterParallelIterator(\s+){filtered}",
                  r"\1.wrote\2(bald_par.Storing.flat\3(bald_par.Filtered.mk ", text)
    # A second job of `join` that writes to what its closure captures by `&mut` returns the closure.
    text = re.sub(r"(let \(\(\w+, _\), \w+\) ←\s+bald_par\.Par\.join)(\s+)(\S+)\s+(\S+) ", r"\1.wrote\2\3\2\4.call_once ", text)
    if re.search(r"\bfor_each(?:_par)?\.default\s+\((?:bald_par\.ParIteratorExt\.Blanket\s+\()?"
                 r"(?:rayon\.iter\.enumerate\.Enumerate\.Insts\.\w+\s+\()?rayon\.vec\.IntoIter\.", text) and ".into_iter.lent " in text:
        text = re.sub(r"(?=^namespace )", "attribute [local instance] bald_par.lendsVec\n\n", text, count=1, flags=re.M)
    more = re.findall(r"^(?:def|structure) (\S+)", (SRC / "ParMore.lean").read_text(), re.M)
    needed = {"ParSum": "rayon.iter.ParallelIterator.sum" in text, "ParWrites": "bald_par.Storing." in text}
    needed["ParMore"] = not needed["ParWrites"] and any(name in text for name in more)
    models = "".join(f"public import {model}\n" for model in [name for name in needed if needed[name]] or ["ParModel"])
    path.write_text(text.replace("public import Aeneas\n", f"public import Aeneas\n{models}", 1))


def locked(lock):
    """The packages of a lock file: by name and version, each with its source and checksum first."""
    return {re.match(r'name = "(.*)"\nversion = "(.*)"', block).groups(): block.partition("\ndependencies = ")
            for block in lock.rstrip("\n").split("\n\n[[package]]\n")[1:]}


def mark_edited(text, name):
    """The version of a crate under mutation, in its manifest or a lock file. Cargo names compiled
    crates and those that use them by version, so an edited crate cannot pass for the one as shipped
    in a later run with the same target directory. Neither time nor path tells them apart: the shipped
    files are older, and Cargo leaves out where the workspace is."""
    text, count = re.subn(rf'(^name = "{re.escape(name)}"\n(?:(?!\[|version = ).*\n)*version = "[^"]*)"', r'\1+edited"', text, flags=re.M)
    if count != 1:
        raise ValueError(f"expected one version of {name}")
    return text


def without_lints(manifest):
    """The manifest of a crate under mutation. The workspace denies warnings, but an edit may leave a variable unused."""
    return re.sub(r"^\[lints[.\]].*\n(?:(?!\[).*\n?)*", "", manifest, flags=re.M)


def workspace(package, root):
    """A manifest and lock file for one crate of the workspace and all that it can depend on."""
    manifest, lock = (root / "Cargo.toml").read_text(), (root / "Cargo.lock").read_text()
    packages, versions = locked(lock), {}
    for name, version in packages:
        versions.setdefault(name, []).append(version)
    kept, todo = set(), [(package, version) for version in versions[package]]
    while todo:
        if (found := todo.pop()) not in kept:
            kept.add(found)
            for name, version in re.findall(r'^ "([^ "]+)(?: ([^ "]+))?', packages[found][2], re.M):
                todo.append((name, version or versions[name][0]))
    lock = "\n\n[[package]]\n".join([lock.partition("\n\n[[package]]\n")[0], *(
        "".join(block) for found, block in packages.items() if found in kept)]) + "\n"
    names = {name for name, _ in kept}
    manifest, count = re.subn(r"^members = .*$", f'members = ["crates/{package}"]', manifest, flags=re.M)
    if count != 1:
        raise ValueError("expected one line with the members of the workspace")

    def used(match):
        # Cargo warns of unused dependencies of the workspace, and of patches for them.
        def wanted(line):
            name = re.match(r"([\w-]+) = ", line)
            renamed = re.search(r'\bpackage = "(.*?)"', line)
            return not name or (renamed or name)[1] in names
        return "\n".join(filter(wanted, match[0].split("\n")))
    return re.sub(r"^\[(?:patch\.crates-io|workspace\.dependencies)\]\n(?:(?!\[).*\n)*", used, manifest, flags=re.M), lock


def write_graph(lean, folder, path, names, out):
    """Write what the theorems of these compiled modules assume and use. `folder` also has the compiled aeneas-chain.lean.
    Return the name of a module that defines what another one of them defines, if there is one."""
    quoted = " ".join(f'"{name}!"' for name in names)
    (folder / "Graph.lean").write_text("".join(f"import {name}\n" for name in ["AeneasChain", *names])
                                       + f'#check_files {quoted} #unused #graph "{out}"\n')
    done = subprocess.run([lean, "Graph.lean"], cwd=folder, env=os.environ | {"LEAN_PATH": path}, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if clash := re.search(r"import (\S+) failed, environment already contains", done.stdout):
        return clash[1]
    if done.returncode:
        raise ValueError(f"Lean failed on the modules in {folder}\n{done.stdout}")


class Shared:
    """Lean's verdicts, by the code that it read, and the proof modules that read no translation."""

    def __init__(self, out, crates={}):
        self.lock, self.verdicts, self.crates = threading.Lock(), {}, crates
        # Which runs the theorems of each entry leave open.
        self.partly = {}
        # All modules of each entry, before `shard`, and what is wrong with the examples of their theorems.
        self.whole, self.examples = {}, {}
        # Jobs wait for each other, so this limits the processes and not the threads.
        self.slots = threading.Semaphore(PROCESSES)
        self.build, self.references = None, set()
        self.generated, self.known = {generated_name(name) for name in crates}, {}
        self.listed = {module for crate in crates.values() for module in crate["modules"]}
        # Crates whose translation and proofs are also compiled one by one, for others to import.
        self.compiled = {used for crate in crates.values() for used in crate["uses"]}
        self.modules = out / "modules"
        self.modules.mkdir(exist_ok=True)

    def start(self, build, modules):
        # compile-lean already runs up to four Lean processes. Allow only one
        # extraction, translation or independent Lean process alongside them.
        for _ in range(PROCESSES - 1):
            self.slots.acquire()
        self.references = set(modules)
        self.build = build

    def join(self):
        # Never hold a process slot or the verdict lock while waiting for imports.
        if build := self.build:
            if build.wait():
                raise subprocess.CalledProcessError(build.returncode, build.args)
            with self.lock:
                if self.build:
                    self.build = None
                    self.slots.release(PROCESSES - 1)

    def reads_code(self, module):
        return reads_code(module, self.generated, self.known)

    def verdict(self, code, check):
        """The future verdict on `code`, and whether this call ran `check` to get it."""
        with self.lock:
            if found := self.verdicts.get(code):
                return found, False
            future = self.verdicts[code] = Future()
        try:
            future.set_result(check())
        except BaseException as error:
            future.set_exception(error)
        return future, True


class Mode:
    """One overflow setting, with its own view of the workspace and Cargo cache."""

    def __init__(self, checks, tools, out, reference, shared=None, home=None, root=None):
        self.checks, self.tools, self.reference = checks, tools, reference
        root = self.root = root or ROOT
        # The code of each translated crate, once its proofs are checked.
        self.shared, self.clean = shared or Shared(out), {}
        # What each entry with `shared = true` takes from SharedTypes.lean.
        self.taken = {}
        self.out = out / ("checked" if checks else "unchecked")
        # Catalogs that run in turn share a tree and what Cargo compiled from it.
        home = (home or out) / self.out.name
        self.tree = home / "tree"
        # Cargo joins these paths without resolving them. Only a crate
        # under mutation is a real copy.
        if not self.tree.exists():
            (self.tree / "crates").mkdir(parents=True)
            for entry in root.iterdir():
                if entry.name not in {"crates", "target", ".git", "Cargo.toml", "Cargo.lock"}:
                    (self.tree / entry.name).symlink_to(entry)
            for entry in (root / "crates").iterdir():
                (self.tree / "crates" / entry.name).symlink_to(entry)
        base = Path(tools["cargo_target"]) if tools["cargo_target"] else home
        flag = str(checks).lower()
        self.env = dict(
            os.environ, RUSTUP_TOOLCHAIN=TOOLCHAIN, RUSTFLAGS="-Zalways-encode-mir -Zno-codegen",
            CARGO_TARGET_DIR=str(base / f"cargo-{flag}"), CARGO_PROFILE_DEV_DEBUG="0", CARGO_INCREMENTAL="0",
            CARGO_PROFILE_DEV_OVERFLOW_CHECKS=flag, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=flag,
        )
        self.env.pop("CARGO_ENCODED_RUSTFLAGS", None)
        self.unused = {}
        # The crates that need a Lean process for each file.
        self.alone = {}
        # How Cargo compiled each crate, and the edited copies that are still being compiled.
        self.commands, self.compiling = {}, []

    def execute(self, cwd, *cmd, **env):
        with self.shared.slots:
            if (build := self.shared.build) and build.poll() is not None:
                self.shared.join()
            return subprocess.run([str(part) for part in cmd], cwd=cwd, env={**self.env, **env}, text=True,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

    def run(self, cwd, *cmd, **env):
        done = self.execute(cwd, *cmd, **env)
        if done.returncode:
            raise ValueError(f"{Path(cmd[0]).name} failed in {cwd}\n{done.stdout}")
        return done.stdout

    def path(self, cwd, crate):
        used = "".join(f"{self.out / name / 'clean'}:" for name in crate["uses"])
        return f"{cwd}:{used}{self.shared.modules}:{self.reference}:{self.tools['libs']}"

    def extract(self, name, crate, cwd, tree=None, edited=None):
        """Run Charon on the shared source tree through Cargo, where the crate `edited` is under
        mutation, or on `tree` with the command that Cargo used, which is faster."""
        cwd.mkdir(parents=True, exist_ok=True)
        stem = name.replace("-", "_")
        flags = [part for root in crate["roots"] for part in ("--start-from", root)]
        flags += [part for path in crate.get("include", []) for part in ("--include", path)]
        flags += [part for path in crate.get("exclude", []) for part in ("--exclude", path)]
        flags += [part for path in crate.get("opaque", []) for part in ("--opaque", path)]
        if crate.get("labels"):
            # Shared branches become jumps, which Aeneas resolves, instead of copies.
            flags.append("--no-code-duplication")
        else:
            # Charon turns array indexing into calls only if one impl indexes slices.
            # A crate that does index with bald_id::id_indexes! fails as external.
            # aho_corasick defines the same for its own index types.
            flags += [part for owner in ("bald_layout_merge_types", "aho_corasick::util::primitives", "aho_corasick::util::search")
                      for trait in ("Index", "IndexMut") for part in (
                          "--exclude", f"{owner}::{{impl core::ops::index::{trait}<_> for _}}")]
        flags = ["--preset=aeneas", "--sysroot", "default", "--no-doc-comments", *flags, "--dest-file", cwd / f"{stem}.llbc"]
        if tree:
            env, command = self.commands[name]
            # Cargo compiles the shipped crate again for the next entry that uses it, since Charon no
            # longer selects it. This replaces Cargo's directory, where the edited one must not be either.
            command = list(command)
            command[command.index("--out-dir") + 1] = str(tree)
            # The workspace denies warnings, but an edit may well leave a variable unused.
            command.append("--cap-lints=allow")
            self.run(tree, self.tools["charon"], "rustc", *flags, "--", *command, **env)
            return
        # Charon runs Cargo twice, which takes a second each to read the whole workspace.
        manifest, lock = workspace(f"bald-{name}", self.root)
        if edited:
            lock = mark_edited(lock, edited)
        (self.tree / "Cargo.toml").write_text(manifest)
        (self.tree / "Cargo.lock").write_text(lock)
        log = self.run(self.tree, self.tools["charon"], "cargo", *flags, "--", "-vv",
                       "-p", f"bald-{name}", "--lib", "--no-default-features")
        # Cargo leaves out packages that only unused features need. Nothing else may change.
        packages = locked(lock)
        for found, (block, *_) in locked((self.tree / "Cargo.lock").read_text()).items():
            if found not in packages or packages[found][0] != block:
                raise ValueError(f"Cargo.lock is out of date for {found[0]}, a dependency of {name}")
        # Cargo prints the variables, Charon's driver, rustc and its arguments.
        calls = [call for call in re.findall(r"^ *Running `(.*)`$", re.sub(r"\x1b\[\d*m", "", log), re.M)
                 if f"--crate-name bald_{stem} " in call]
        words = shlex.split(calls[-1])
        start = next(i for i, word in enumerate(words) if "=" not in word.partition("/")[0])
        self.commands[name] = dict(word.split("=", 1) for word in words[:start]), words[start + 2:]

    def generate(self, name, crate, cwd):
        """Run Aeneas. Return the file that it wrote."""
        stem = name.replace("-", "_")
        self.run(cwd, self.tools["aeneas"], "-backend", "lean", "-all-computable", "-no-progress-bar",
                 "-sequential", "-abort-on-error", "-strict-joins", "-filter-trait-methods", "-dest", ".", f"{stem}.llbc")
        # Aeneas leaves a short axiom on the line of its attribute.
        path = cwd / f"{generated_name(name)}.lean"
        path.write_text(re.sub(r"^(@\[.*\]) axiom ", r"\1\naxiom ", path.read_text(), flags=re.M))
        return path

    def translate(self, name, crate, cwd):
        if not crate["roots"]:
            return "", tuple(self.clean[used].result() for used in crate["uses"])
        path, module = self.generate(name, crate, cwd), generated_name(name)
        if crate.get("parallel"):
            bind_parallel(cwd / f"{module}.lean")
        bind_image(cwd / f"{module}.lean")
        if name in {"dynamic", "input-parse", "macho-atoms", "macho-dylib"}:
            bind_cast_tags(path)
        if crate.get("zeroed"):
            bind_zeroed(cwd / f"{module}.lean", crate["zeroed"])
        types, functions, outer = crate.get("types", []), crate.get("functions", []), set()
        if crate.get("shared"):
            shared = SharedTypes(self.root)
            taken = shared.take(path, crate["models"])
            self.taken[name] = shared.text(taken)
            types, functions = ([item for item in items if item not in taken] for items in (types, functions))
            outer = shared.bound() & taken
        bind_foreign(path, types, functions, bool(crate.get("shared")) and not crate.get("arbitrary"))
        if crate.get("arbitrary"):
            bind_rest(path, crate["models"], frozenset(outer))
        if crate.get("models"):
            bind_models(cwd / f"{module}.lean", crate["models"],
                        [item.removeprefix("crate::").replace("::", ".") for item in crate.get("opaque", [])])
        if FORBIDDEN.search((cwd / f"{module}.lean").read_text()):
            raise ValueError(f"unexpected external definition in {module}")
        # Lean also reads this checkout's proofs, and the translations of the crates that this one uses.
        return (cwd / f"{module}.lean").read_text(), tuple(self.clean[used].result() for used in crate["uses"])

    def lean(self, cwd, crate, module):
        return self.run(cwd, self.tools["lean"], "-DwarningAsError=true", "-o", f"{module}.olean", f"{module}.lean",
                        LEAN_PATH=self.path(cwd, crate))

    def copy(self, cwd, crate, module):
        text = proof(crate, module)
        if FORBIDDEN.search(text):
            raise ValueError(f"unexpected declaration in {module}")
        (cwd / f"{module}.lean").write_text(text)

    def prove(self, cwd, crate, modules):
        def check(cwd, module):
            if self.shared.build and self.shared.references.intersection(imports(SRC / f"{module}.lean")):
                self.shared.join()
            self.copy(cwd, crate, module)
            return self.lean(cwd, crate, module)

        def once(module):
            # Another crate may list the modules that this one imports.
            self.prove(cwd, crate, [name for name in imports(SRC / f"{module}.lean") if name in self.shared.listed])
            return check(self.shared.modules, module)

        report = ""
        for module in modules:
            if self.shared.reads_code(module):
                report += check(cwd, module)
            else:
                report += self.shared.verdict(module, lambda: once(module))[0].result()
        return report

    def compile_chain(self):
        (self.shared.modules / "AeneasChain.lean").write_text(CHAIN.read_text())
        self.lean(self.shared.modules, {"uses": []}, "AeneasChain")

    def together(self, cwd, crate, files, theorems=None):
        """Check these files of `cwd` in one process, which imports Aeneas once."""
        self.shared.verdict("AeneasChain", self.compile_chain)[0].result()
        names = [file.rstrip("?~") for file in files]
        needed = dict.fromkeys(name for file in names if not file.endswith("!")
                               for name in header(cwd / f"{file}.lean") if name not in names)
        needed.update(dict.fromkeys(file[:-1] for file in names if file.endswith("!")))
        quoted = lambda words: "".join(f' "{word}"' for word in words)
        report = "" if theorems is None else f" #unused{quoted(theorems)}"
        if theorems is not None:
            # The entry's own models, and those of the translations that it uses.
            entries = [crate, *(self.shared.crates[used] for used in crate["uses"])]
            models = dict.fromkeys(item for entry in entries for item, body in entry["models"].items() if FAILS.search(body))
            generated = [file.rstrip("!") for file in files[:1] if crate["roots"]] + [generated_name(used) for used in crate["uses"]]
            report += f" #returns{quoted(generated)} #models{quoted(models)}"
        if theorems is not None:
            report += ' #graph "graph.tsv"'
        (cwd / "Chain.lean").write_text("".join(f"import {name}\n" for name in ["AeneasChain", *needed])
                                        + f"#check_files{quoted(files)}{report}\n")
        done = self.execute(cwd, self.tools["lean"], "Chain.lean", LEAN_PATH=self.path(cwd, crate))
        if theorems is not None and not done.returncode and (graph := self.tools.get("graph")):
            shutil.copy(cwd / "graph.tsv", f"{graph}/{cwd.parent.name}.tsv")
        return done.returncode, done.stdout

    def apart(self, cwd, crate, files):
        """The same with a process for each file, which also leaves the compiled modules."""
        report = ""
        for file in files:
            name = file.rstrip("?~")
            done = self.execute(cwd, self.tools["lean"], f"-DwarningAsError={str(not file.endswith('~')).lower()}",
                                *([] if file.endswith("?") else ["-o", f"{name}.olean"]), f"{name}.lean",
                                LEAN_PATH=self.path(cwd, crate))
            report += done.stdout
            if done.returncode:
                return done.returncode, f"{report}error: stopped at {name}\n"
        return 0, report

    def skip_unused(self, cwd, crate, module, unused):
        """Write a proof module without the proofs of unused theorems. Return the lines of the latter."""
        text, skipped = proof(crate, module), set()
        lines = text.split("\n")
        # Lean takes no option for a single declaration of a mutual block.
        blocks = [(text.count("\n", 0, block.start()), text.count("\n", 0, block.end()))
                  for block in re.finditer(r"^mutual$.*?^end$", text, re.M | re.S)]
        ranges = sorted({(first, last) for first, last in unused.get(module, [])
                         if not any(start < first - 1 < end for start, end in blocks)})
        for i, (first, last) in reversed(list(enumerate(ranges))):
            lines.insert(first - 1, "set_option debug.byAsSorry true in")
            # The options before it move a declaration down.
            skipped |= set(range(first + i, last + i + 2))
        (cwd / f"{module}.lean").write_text("\n".join(lines))
        return skipped

    def observe(self, cwd, crate, guards):
        text = (SRC / f"{crate['cases']}.lean").read_text()
        # The crate's own modules are not compiled yet, so one that the cases import first becomes part of them.
        # Those that read no translation are.
        for module in filter(self.shared.reads_code, set(crate["modules"]) & set(imports(SRC / f"{crate['cases']}.lean"))):
            text = text.replace(f"import {module}\n", proof(crate, module))
        (cwd / "Observe.lean").write_text(f"{text}\nopen {crate['cases']}\n{guards}")

    def baseline(self, name, crate, rows, edited, pool):
        """Translate a crate as shipped. The returned job checks its proofs."""
        cwd = self.out / name / "clean"
        if crate["roots"]:
            self.finish_compiling(name)
            self.extract(name, crate, cwd)
        else:
            cwd.mkdir(parents=True)
        # Jobs wait only for ones that were submitted, and so started, before them.
        self.clean[name] = pool.submit(self.settle, name, crate, rows, edited, cwd)
        return self.clean[name]

    def summary(self, start, ran):
        """The end of a log line. The times include waiting for a processor, or for the other mode."""
        return f"(overflow checks {self.checks}{'' if ran else ', same code'}) {time.monotonic() - start:.0f} s"

    def settle(self, name, crate, rows, edited, cwd):
        start = time.monotonic()
        code = self.translate(name, crate, cwd)
        if self.tools.get("graph"):
            # The inputs of a whole catalog would fill the disk.
            for path in cwd.glob("*.llbc"):
                path.unlink()
        verdict, ran = self.shared.verdict((name, None, code), lambda: self.accept(name, crate, rows, edited, cwd))
        proved, self.unused[name], self.alone[name] = verdict.result()
        if not ran:
            # Crates that use this one import its modules from here.
            for path in proved.iterdir():
                if not (cwd / path.name).exists():
                    os.link(path, cwd / path.name)
        apart = f", one process for each file: {self.alone[name]}" if self.alone[name] else ""
        print(f"Proved {name} {self.summary(start, ran)}{apart}", flush=True)
        if apart and "GITHUB_ACTIONS" in os.environ:
            print(f"::warning title=Slow proofs of {name}::Its files clash in one Lean process: {self.alone[name]}", flush=True)
        return code

    def accept(self, name, crate, rows, edited, cwd):
        """Check the proofs of a crate as shipped. Return the directory of its compiled
        modules, the theorems that each edited one does not use, and whether its files
        need a Lean process each."""
        translation = [generated_name(name)] * bool(crate["roots"])
        if translation:
            self.observe(cwd, crate, "".join(f"#guard {row['case']} == {row['clean']}\n" for row in rows))
        own = [module for module in crate["modules"] if self.shared.reads_code(module)]
        compiled = name in self.shared.compiled
        # A standalone translation imports the prelude, not the proofs. Keep the
        # very same verdict and diagnostics, and leave combined checks intact.
        early = translation and compiled and not edited and self.shared.build is not None
        prefix = ""
        if early:
            if self.shared.references.intersection(imports(cwd / f"{translation[0]}.lean")):
                self.shared.join()
            code, prefix = self.apart(cwd, crate, translation)
            if code:
                raise ValueError(f"the proofs of {name} failed\n{prefix}")
        if self.shared.build:
            self.shared.verdict("AeneasChain", self.compile_chain)[0].result()
        report = self.prove(cwd, crate, [module for module in crate["modules"] if module not in own])
        self.shared.join()
        for module in own:
            self.copy(cwd, crate, module)
        unused = {f"{row['module']}:{row['theorem']}": {} for row in rows if edited}
        files = [*translation, *["Observe?"] * len(translation), *own]
        if compiled and not edited:
            # Only the proofs of other crates need this one here, so one check that leaves its modules will do.
            code, found = 0, ""
        else:
            # A few proofs fail next to files that they do not import, or need them compiled.
            # Edits are only judged in one process if that accepts the crate as shipped.
            code, found = self.together(cwd, crate, files, unused)
        # The first error that a file on its own does not have. `Chain.lean` reports a missing import.
        errors = re.findall(r"^.*\.lean:.*\berror(?:\(\S+\))?: .*$", found, re.M)
        errors.sort(key=lambda line: line.startswith("Chain.lean"))
        alone = code and next(iter(errors), f"no error, but Lean ended with {code}")
        if code or compiled:
            # The proofs of another crate import these modules, or the user keeps them.
            code, separate = self.apart(cwd, crate, files[1:] if early else files)
            separate = prefix + separate
            if alone or not edited:
                found = separate
            if not code and (alone or not edited):
                code, lines = self.together(cwd, crate, [f"{file}!" for file in [*translation, *own]], unused)
                found += lines
            if code:
                raise ValueError(f"the proofs of {name} failed\n{found if separate in found else separate}")
        report += found
        if never := re.findall(r"^never \S+:(\S+) (\S+) (\S+)$", report, re.M):
            raise ValueError("\n".join(f"{theorem} is about {function}, which never returns, since the model of {model} always fails"
                                       for theorem, function, model in never)
                             + f"\nReplace the model for {name}, or give it the value \"arbitrary\"")
        for function in re.findall(r"^unfinished (\S+)$", report, re.M):
            print(f"Partly {name}: it takes too long to find out whether {function} calls something without a meaning", flush=True)
        # Whether the hypotheses lead to such a model is for a reader to find out, who then lists it.
        audited = {theorem for theorems in crate["modules"].values() for theorem in theorems}
        for theorem, function, model in sorted(set(re.findall(r"^partly \S+:(\S+) (\S+) (\S+)$", report, re.M))):
            if any(theorem == own or theorem.endswith(f".{own}") for own in audited):
                # Both modes find most of them.
                self.shared.partly.setdefault(name, {}).setdefault((theorem, model), function)
        if set(crate["modules"]) == self.shared.whole.get(name) and (cwd / "graph.tsv").exists():
            self.shared.examples[name] = check_examples(self.out.parent.name, name, cwd / "graph.tsv")
        for theorem, module, first, last in re.findall(r"^unused (\S+) (\S+) (\d+) (\d+)$", report, re.M):
            unused[theorem].setdefault(module, []).append((int(first), int(last)))
        # Lean breaks the line of a report about a long name.
        report = re.sub(r",\n (?=\S)", ", ", report)
        for module, theorems in crate["modules"].items():
            for theorem in theorems:
                # Reports carry the namespace. Names are unique in a crate.
                lines = re.findall(rf"^'(?:[\w.]+\.)?{re.escape(theorem)}' (.*)$", report, re.M)
                if len(lines) != 1 or not AXIOMS.fullmatch(lines[0]):
                    raise ValueError(f"missing or unexpected axiom report for {module}.{theorem}: {lines}")
        return cwd, unused, alone

    def finish_compiling(self, name):
        """Wait for the edited copies that read the compiled `name`, which Cargo is about to replace."""
        for user, done in self.compiling:
            if any(f"/bald-{name}/" in part for part in self.commands[user][1]):
                done.wait()

    def mutate(self, name, crate, row, pool):
        """Translate an edited crate. The returned job gives the future verdict on its proofs."""
        cwd, source, file = self.out / name / row["case"], source_crate(row), row["file"].rpartition(":")[2]
        if source == source_crate({**row, "file": file}):
            done = threading.Event()
            self.compiling.append((name, done))

            def job():
                try:
                    tree = cwd / "tree"
                    shutil.copytree(ROOT / "crates" / source, tree / "crates" / source)
                    path = tree / "crates" / source / file
                    path.write_text(path.read_text().replace(row["before"], row["after"]))
                    self.extract(name, crate, cwd, tree)
                finally:
                    done.set()
                return self.judge(name, crate, row, cwd)
            return pool.submit(job)
        self.finish_compiling(source.removeprefix("bald-"))
        copy = self.tree / "crates" / source
        if copy.is_symlink():
            copy.unlink()
            shutil.copytree(ROOT / "crates" / copy.name, copy)
        manifest, path = copy / "Cargo.toml", copy / file
        shipped = {path: path.read_text() for path in (manifest, path)}
        path.write_text(shipped[path].replace(row["before"], row["after"]))
        manifest.write_text(mark_edited(without_lints(shipped[manifest]), source))
        try:
            self.extract(name, crate, cwd, edited=source)
        finally:
            for path, text in shipped.items():
                path.write_text(text)
        return pool.submit(self.judge, name, crate, row, cwd)

    def judge(self, name, crate, row, cwd):
        start = time.monotonic()
        code = self.translate(name, crate, cwd)
        verdict, ran = self.shared.verdict((name, row["case"], code), lambda: self.reject(name, crate, row, cwd))

        def show(verdict):
            if not verdict.exception():
                print(f"Rejected {row['case']} in {row['module']}.{row['theorem']} {self.summary(start, ran)}", flush=True)
        verdict.add_done_callback(show)
        # The other mode may still be checking this code. Leave this worker free until then.
        return verdict

    def reject(self, name, crate, row, cwd):
        """Check that an edit breaks its theorem."""
        case, module, theorem = row["case"], row["module"], row["theorem"]
        self.observe(cwd, crate, f"#guard {case} == {row['mutant']} && {case} != {row['clean']}\n")
        # The job for the crate as shipped was submitted before this one.
        self.clean[name].result()
        unused = self.unused[name][f"{module}:{theorem}"]
        used = list(filter(self.shared.reads_code, dependencies(module, list(crate["modules"]))))
        for other in used:
            self.skip_unused(cwd, crate, other, unused)
        skipped = self.skip_unused(cwd, crate, module, unused)
        # A skipped proof leaves hypotheses, tactics and `termination_by` unused. The
        # proofs of the crate as shipped were already checked without warnings.
        check = self.apart if self.alone[name] else self.together
        code, report = check(cwd, crate, [generated_name(name), "Observe?", *(f"{file}~" for file in [*used, module])])
        # Lean fills a failed step with sorryAx and lists a lemma that it
        # gave up on by name, so this also covers a failure in a lemma that
        # the theorem rests on.
        axioms = re.search(rf"^'(?:[\w.]+\.)?{re.escape(theorem)}' depends on axioms: \[([^\]]*)\]", report, re.M)
        lost = axioms and set(re.split(r",\s*", axioms[1])) - {"propext", "Classical.choice", "Quot.sound"}
        # An edited proof can also find a skipped theorem, which is no failure.
        errors = {int(line) for line in re.findall(rf"^{module}\.lean:(\d+):\d+: error", report, re.M)}
        if code <= 0 or f"error: stopped at {module}\n" not in report or not lost or errors <= skipped:
            raise ValueError(f"expected {case} to invalidate {module}.{theorem}\n{report}")


def stray_lines(form, crates):
    """The lines about this catalog that no run would look at, since an entry of that name isn't in it."""
    own = {name: crate for name, crate in crates.items() if "borrowed" not in crate}
    rows = [(path.name, line.split("\t")) for path in (LISTED, OPEN_RUNS) for line in path.read_text().splitlines()[1:]]
    wrong = [f"{file}: {form} has no entry {row[1]}" for file, row in rows if row[0] == form and row[1] not in own]
    for file, row in rows:
        other = row[4].removeprefix("see ")
        if file == LISTED.name and row[0] == form and row[1] in own and other != row[4] and row[1] not in own.get(other, {"uses": []})["uses"]:
            wrong.append(f"{file}: {row[2]}:{row[3]} says `see {other}`, which is no entry that uses {row[1]}")
        if file == LISTED.name and row[0] == form and other == "guard" and "\n#guard " not in (SRC / f"{row[2]}.lean").read_text():
            wrong.append(f"{file}: {row[2]}:{row[3]} says `guard`, but {row[2]} has no #guard that runs its function")
    return list(dict.fromkeys(wrong))


def check_examples(form, name, path):
    """Compare the theorems of an entry that have no example with those listed. Return what is wrong."""
    listed = [line.split("\t") for line in LISTED.read_text().splitlines()[1:]]
    if form in UNLISTED:
        return []
    spec = importlib.util.spec_from_file_location("unshown", ROOT / "scripts/unshown.py")
    unshown = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(unshown)
    graph = unshown.Graph([path])
    texts = {module: (SRC / f"{module}.lean").read_text() for module in {key.split(":")[0] for key in graph.kind} if (SRC / f"{module}.lean").exists()}
    known = {f"{module}:{theorem}" for other, entry, module, theorem, _ in listed if (other, entry) == (form, name)}
    # The example of a theorem can be in an entry that builds on its own.
    lost = [f"{module}:{theorem}" for other, _, module, theorem, stream in listed if other == form and stream == f"see {name}"]
    lost = [key for key in lost if key not in graph.shown()]
    now = {key: why for _, key, why, _ in unshown.unshown(graph, texts, "".join(claim.read_text() for claim in unshown.CLAIMS))}
    for key in sorted(unshown.audited(graph, texts) - set(now)):
        if graph.kind[key] == "open" and graph.why[key] and (examples := graph.examples(key)):
            print(f"Example {name}: {', '.join(examples[:3])} for {key}", flush=True)
    wrong = [f"{key} has no example, which would show that its hypotheses hold together: {now[key]}"
             + (". `run` is a function that it assumes to return for fixed values. Prove that it does" if "run" in now[key].split() else "")
             for key in sorted(set(now) - known)]
    wrong += [f"{LISTED.name} says that {name} has an example for {key}, but it has none" for key in lost]
    return wrong + [f"{key} has an example now, or is gone or used by another theorem. Take its line out of {LISTED.name}" for key in sorted(known - set(now))]


def check_meanings(form, entries, partly):
    """Compare what the theorems of these entries leave open with what is listed: pairs of an entry and an item without a meaning.
    `partly` has a function that leads there for each theorem."""
    if form in UNLISTED:
        return []
    listed = {tuple(line.split("\t")[1:3]) for line in OPEN_RUNS.read_text().splitlines()[1:] if line.split("\t")[0] == form}
    now = defaultdict(list)
    for name in entries:
        for (theorem, model), function in sorted(partly.get(name, {}).items()):
            now[name, model].append((theorem, function))
    return [f"{name}: {theorem} says nothing about runs in which {function} gets to {model}, which has no meaning"
            + (f" (and {len(others)} more)" if others else "")
            for (name, model), ((theorem, function), *others) in sorted(now.items()) if (name, model) not in listed] + [
        f"{name}: no theorem leaves runs open that get to {model}. Take the line out of {OPEN_RUNS.name}"
        for name, model in sorted(listed - set(now)) if name in entries]


def attempt(found, out, name, crate):
    """Translate functions of one crate without a catalog entry. Return whether that worked."""
    mode, cwd = Mode(True, found, out, out), out / "attempt"
    mode.extract(name, crate, cwd)
    stem = name.replace("-", "_")
    done = subprocess.run([str(found["aeneas"]), "-backend", "lean", "-all-computable", "-no-progress-bar",
                           "-sequential", "-strict-joins", "-filter-trait-methods", "-dest", ".", f"{stem}.llbc"],
                          cwd=cwd, env=mode.env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    log = re.sub(r"\x1b\[\d*m", "", done.stdout)
    (cwd / "aeneas.log").write_text(log)
    errors = re.findall(r"^\[Error\] (.*(?:\n(?!Source|\[).*)*)\n(?:Source: (.*))?", log, re.M)
    for message, source in dict.fromkeys(errors):
        print(f"{' '.join(message.split())}\n    {source}")
    lean = "".join(path.read_text() for path in cwd.glob("*.lean"))
    for item in re.findall(r"^axiom\s+(\S+)", lean, re.M):
        print(f"no body: {item}")
    if done.returncode < 0:
        print(f"Aeneas was killed by signal {-done.returncode}, perhaps for lack of memory")
    print(f"{name}: Aeneas exited with {done.returncode}")
    return done.returncode == 0


def compare(found, home, crates, names, rev):
    """Translate these crates here and at the commit `rev`. Return the names of those that differ."""
    def code(mode, name):
        cwd = mode.out / name
        # No theorem depends on the comments, which name the lines of the source.
        text = mode.translate(name, crates[name], cwd)[0]
        return re.sub(r"/-.*?-/", "", mode.taken.get(name, "") + text, flags=re.S).split()

    def attempt(step, *args):
        try:
            return step(*args)
        except ValueError as error:
            return error
    done, old = Future(), home / "old/root"
    done.set_result(None)
    subprocess.run(["git", "worktree", "add", "--quiet", "--detach", old, rev], cwd=ROOT, check=True)
    try:
        texts = []
        with ThreadPoolExecutor(max_workers=PROCESSES) as pool:
            for root, out in [(ROOT, home / "new"), (old, home / "old")]:
                out.mkdir(exist_ok=True)
                mode = Mode(True, found, out, out, root=root)
                # The proofs of the crates that an entry uses are not needed.
                mode.clean = {used: done for crate in crates.values() for used in crate["uses"]}
                failed = {name: attempt(mode.extract, name, crates[name], mode.out / name) for name in names}
                texts.append({name: failed[name] or job.result() for name, job in [
                    (name, pool.submit(attempt, code, mode, name)) for name in names]})
    finally:
        subprocess.run(["git", "worktree", "remove", "--force", old], cwd=ROOT, check=True)
    differ = []
    for name in names:
        new, before = texts[0][name], texts[1][name]
        if isinstance(new, ValueError):
            print(f"{name}: cannot be translated\n{new}")
        elif isinstance(before, ValueError):
            print(f"{name}: could not be translated at {rev}")
        elif new != before:
            print(f"{name}: changed")
        elif used := [other for other in crates[name]["uses"] if other in differ]:
            print(f"{name}: same, but its proofs read those of {', '.join(used)}")
        else:
            print(f"{name}: same")
            continue
        differ.append(name)
    return differ


def cargo_target(base):
    """The folder of a permanent target directory for this version of the script. Older
    versions could leave edited crates beside it under the names of the shipped ones."""
    if base and (old := [str(path) for path in Path(base).glob("cargo-*")]):
        print(f"No longer used, and can be deleted: {' '.join(sorted(old))}", file=sys.stderr)
    return base and str(Path(base) / "v2")


def tools(fork):
    fork = fork.resolve()
    lean_dir = fork / "backends/lean"

    def read(*cmd, cwd=ROOT):
        env = {key: value for key, value in os.environ.items() if key != "LEAN_PATH"}
        return subprocess.run(cmd, check=True, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE).stdout.strip()

    if subprocess.run([ROOT / "scripts/check-aeneas-build.sh", fork]).returncode:
        raise SystemExit(1)
    read(str(ROOT / "scripts/check-lean-version.sh"), str(lean_dir / "lean-toolchain"), cwd=lean_dir)
    sysroot = read("rustc", f"+{TOOLCHAIN}", "--print", "sysroot")
    old = os.environ.get("LD_LIBRARY_PATH")
    os.environ["LD_LIBRARY_PATH"] = f"{sysroot}/lib" + (f":{old}" if old else "")
    return {
        "charon": fork / "charon/bin/charon", "aeneas": fork / "bin/aeneas",
        "libs": read("lake", "env", "printenv", "LEAN_PATH", cwd=lean_dir),
        "lean": read("lean", "--print-prefix", cwd=lean_dir) + "/bin/lean",
        "cargo_target": cargo_target(os.environ.get("AENEAS_CARGO_TARGET_DIR")),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("fork", type=Path, nargs="?")
    parser.add_argument("crates", nargs="*")
    parser.add_argument("--format", action="append", choices=["shared", *FORMATS],
                        help="use the catalog of this format; repeat it to share one build of the workspace")
    parser.add_argument("--shard", type=shard_number, metavar="I/N", help="check part I of N of the catalog")
    parser.add_argument("--references", action="store_true",
                        help="only compile the modules of verification/ that the proofs of all catalogs import")
    parser.add_argument("--check", action="store_true", help="validate the catalogs (all without --format) and run no tools")
    parser.add_argument("--clean-only", action="store_true", help="skip the mutations")
    parser.add_argument("--keep-going", action="store_true", help="after a failure, check the other crates and edits as well")
    parser.add_argument("--graph", type=Path, metavar="DIR",
                        help="write to this new directory what each theorem assumes and uses, for unshown.py. This checks only "
                             "the clean proofs, with overflow checks")
    parser.add_argument("--keep", type=Path, help="write translations to this new directory and keep them")
    parser.add_argument("--try", dest="attempt", action="store_true", help="only translate functions of one crate")
    parser.add_argument("--include", action="append", default=[], metavar="PATTERN",
                        help="with --try, also translate the bodies of these items of other crates")
    parser.add_argument("--compare", metavar="REV", help="only translate, and name the crates whose translation differs from the one of REV")
    parser.add_argument("--share", action="append", metavar="TYPE",
                        help=f"only translate, and write this type to {TYPES}.lean; repeat it for more. The types there are brought up to date")
    parser.add_argument("--labels", action="store_true",
                        help="with --try, share the code after nested conditions instead of copying it")
    parser.add_argument("--opaque", action="append", default=[], metavar="PATTERN",
                        help="with --try, leave out the definitions of these items")
    parser.add_argument("--exclude", action="append", default=[], metavar="PATTERN",
                        help="with --try, treat these items as if they did not exist")
    args = parser.parse_args()
    if args.attempt:
        if not args.fork or len(args.crates) < 2:
            parser.error("--try needs the fork, a crate and a function")
        name, *roots = args.crates
        out = args.keep or Path(tempfile.mkdtemp(prefix="aeneas-try-"))
        out.mkdir(parents=True, exist_ok=not args.keep)
        try:
            worked = attempt(tools(args.fork), out.resolve(), name.removeprefix("bald-"),
                             {"roots": roots, "include": args.include, "exclude": args.exclude, "opaque": args.opaque,
                              "labels": args.labels})
        except ValueError as error:
            sys.exit(str(error))
        finally:
            if not args.keep:
                shutil.rmtree(out)
        sys.exit(not worked)
    read = {}
    if args.references:
        crates = [crate for form in [None, *FORMATS] for crate in catalog(form, read)[0].values()]
        with tempfile.TemporaryDirectory() as temp:
            with compile_references(crates, Path(temp)):
                pass
        return
    formats = list(dict.fromkeys(args.format or (["shared", *FORMATS] if args.check else ["shared"])))
    catalogs = [catalog(None if name == "shared" else name, read) for name in formats]
    if args.check:
        if stray := [line for name, (crates, _) in zip(formats, catalogs) for line in stray_lines(name, crates)]:
            sys.exit("\n".join(stray))
        # CI compiles what all catalogs import into one directory.
        references([crate for crates, _ in catalogs for crate in crates.values()])
        return
    if not args.fork:
        parser.error("the path to a built Aeneas fork is required")
    if args.crates and len(catalogs) > 1:
        parser.error("name crates of one catalog at a time")
    if args.shard and args.crates:
        parser.error("--shard selects the crates itself")
    if unknown := set(args.crates) - {name for name, crate in catalogs[0][0].items() if "borrowed" not in crate}:
        parser.error(f"unknown crates {sorted(unknown)}")
    found = tools(args.fork)
    if args.graph:
        if len(catalogs) > 1:
            parser.error("--graph takes one catalog at a time")
        args.graph.mkdir(parents=True)
        args.graph = found["graph"] = args.graph.resolve()
        args.clean_only = True
    if args.compare:
        if len(catalogs) > 1:
            parser.error("--compare takes one catalog at a time")
        with tempfile.TemporaryDirectory() as temp:
            differ = compare(found, Path(temp), catalogs[0][0], [
                name for name, crate in catalogs[0][0].items()
                if crate["roots"] and (name in args.crates if args.crates else "borrowed" not in crate)], args.compare)
        if differ:
            print(f"\nProve these again: {' '.join(differ)}")
        sys.exit(bool(differ))
    if args.share:
        if len(catalogs) > 1 or not args.crates:
            parser.error("--share needs the crates of one catalog that have the type")
        with tempfile.TemporaryDirectory() as temp:
            mode = Mode(True, found, Path(temp), Path(temp))
            for name in args.crates:
                mode.extract(name, catalogs[0][0][name], mode.out / name)
            SharedTypes().renew([mode.generate(name, catalogs[0][0][name], mode.out / name) for name in args.crates], args.share)
        return
    parts = [0] * args.shard[1] if args.shard else []

    def run_all(home):
        failed = False
        for name, (crates, rows) in zip(formats, catalogs):
            out = home / name
            out.mkdir()
            failed |= run(home, out, crates, rows)
        return failed

    def run(home, out, crates, rows):
        # The catalog that has a borrowed entry checks it.
        whole = {name: set(crate["modules"]) for name, crate in crates.items() if "borrowed" not in crate}
        wanted = set(args.crates or whole)
        if args.shard:
            wanted, crates, rows = shard(crates, rows, args.shard[0], parts)
        # The proofs of a wanted crate import those of the crates it uses.
        needed = wanted | {used for name in wanted for used in crates[name]["uses"]}
        selected = {name: crate for name, crate in crates.items() if name in needed}
        # The reference's definitions do not depend on a translation.
        reference = out / "reference"
        reference.mkdir()
        shared = Shared(out, crates)
        shared.whole = whole
        if args.keep:
            shared.compiled = set(crates)
        # What failed: each error once, with the crates and edits that it stopped.
        failures, noting = {}, threading.Lock()

        def settle(label, job):
            """The result of a job. With --keep-going, a failure is only noted."""
            try:
                return job.result()
            except ValueError as error:
                if not args.keep_going:
                    raise
                # Jobs that wait for a failed one, in either mode, end with the very same error.
                with noting:
                    if id(error) not in failures:
                        print(error, file=sys.stderr, flush=True)
                    failures.setdefault(id(error), (error, {}))[1][label] = None

        first = PARALLEL * any(crate.get("parallel") or {*PARALLEL} & {*crate["modules"]} for crate in selected.values())
        first += [TYPES] * any(crate.get("shared") for crate in selected.values())

        def check(checks, workers):
            mode, proofs, edits = Mode(checks, found, out, reference, shared, home), [], []

            def independent():
                return [(name, workers.submit(mode.prove, out, crate, [
                    module for module in crate["modules"] if not shared.reads_code(module)])) for name, crate in selected.items()]

            # A large catalog can fill the pool with proofs waiting for references.
            # Queue a translation first while they build.
            defer = checks and shared.build is not None
            if checks and not defer:
                proofs += independent()
            for name, crate in selected.items():
                cases = [row for row in rows if row["crate"] == name]
                edited = not args.clean_only and name in wanted
                proofs.append((name, attempt_job(mode.baseline, name, crate, cases, edited, workers)))
                # Edits need the command that compiled the crate as shipped.
                if name not in mode.commands:
                    mode.clean[name] = proofs[-1][1]
                    edited = False
                if defer:
                    proofs += independent()
                    defer = False
                if edited:
                    # After an edit in a dependency, Cargo leaves the edited one compiled.
                    edits += [(f"{name} {row['case']}", attempt_job(mode.mutate, name, crate, row, workers))
                              for row in sorted(cases, key=lambda row: ":" in row["file"])]
                # Stop early after a failure.
                for label, job in proofs + edits:
                    if job.done():
                        settle(label, job)
            if shared.build:
                finish(proofs + edits)
            else:
                for label, job in proofs:
                    settle(label, job)
            for label, job in edits:
                if verdict := settle(label, job):
                    settle(label, verdict)

        def attempt_job(step, *arguments):
            """The job that `step` submits, or a failed one if it fails before that."""
            try:
                return step(*arguments)
            except ValueError as error:
                if not args.keep_going:
                    raise
                failed = Future()
                failed.set_exception(error)
                return failed

        def finish(jobs):
            while jobs:
                # An earlier job could be blocked on imports when a later one fails.
                done, _ = wait([job for _, job in jobs], return_when=FIRST_EXCEPTION)
                for label, job in jobs:
                    if job in done:
                        settle(label, job)
                jobs = [(label, job) for label, job in jobs if job not in done]

        with ThreadPoolExecutor(max_workers=32) as workers, ThreadPoolExecutor(max_workers=2) as pool:
            try:
                with compile_references(selected.values(), reference, shared):
                    if first:
                        Mode(True, found, out / "parallel", reference, shared, home).prove(out, {"uses": []}, first)
                    jobs = [pool.submit(check, checks, workers) for checks in ((True,) if args.graph else (True, False))]
                    if shared.build:
                        finish([("", job) for job in jobs])
            except ValueError as error:
                print(error, file=sys.stderr)
                return True
        if args.graph and not any(job.exception() for job in jobs):
            # The modules that several entries share.
            names = [path.stem for path in sorted(shared.modules.glob("*.olean")) if path.stem != "AeneasChain"]
            if clash := write_graph(found["lean"], shared.modules, f"{shared.modules}:{reference}:{found['libs']}", names, args.graph / "shared-modules.tsv"):
                raise ValueError(f"{clash} defines the same as another shared module")
        for error in filter(None, (job.exception() for job in jobs)):
            if not isinstance(error, ValueError):
                raise error
            print(error, file=sys.stderr)
        for _, (label, *stopped) in failures.values():
            print(f"Failed: {label}" + (f". So these were not checked: {', '.join(stopped)}" if stopped else ""), file=sys.stderr)
        if wrong := [f"{name}: {what}" for name, found_ in sorted(shared.examples.items()) for what in found_]:
            print("\n".join(wrong) + '\nSee "Theorems without an example" in clanker-docs/aeneas.md.', file=sys.stderr)
        # A proof that failed may not have got as far.
        whole = set() if failures or any(job.exception() for job in jobs) else set(shared.examples)
        if open_ := check_meanings(out.name, whole, shared.partly):
            print("\n".join(open_) + '\nSee "Runs without a meaning" in clanker-docs/aeneas.md.', file=sys.stderr)
        return bool(failures or wrong or open_) or any(job.exception() for job in jobs)

    if args.keep:
        args.keep.mkdir(parents=True)
        sys.exit(run_all(args.keep.resolve()))
    with tempfile.TemporaryDirectory() as temp:
        sys.exit(run_all(Path(temp)))


if __name__ == "__main__":
    main()
