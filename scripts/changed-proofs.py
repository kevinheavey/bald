#!/usr/bin/env python3
"""List the proofs that a change can break, and the commands that check them.

    scripts/changed-proofs.py REV [FORK]
    scripts/changed-proofs.py --copied REV
    scripts/changed-proofs.py --batch REV [REV ...] [--fork FORK] [--staged] [--copied] [--union]

--batch emits a JSON array in request order, each with the resolved commit and its normal report.
--union wraps that array as reports and adds the candidate tree and a union keyed by standalone
root and suite command. Values identify full baseline commits. A suite with any required hit
needs one run. Review possible hits and unknowns even when no required check is listed.
Unknowns include changed verification/aeneas/**/*.lean paths outside the required catalog
and suite inputs for each baseline. Read reports for catalog checks, baseline-specific comparisons, probes and other warnings.
With --copied the union covers only copied functions, grouped by recovery command.
This is an impact estimate, never evidence that a check passed. Use --staged to pin the tree.
--staged reads the index alone, including for a single REV. It ignores unstaged and untracked edits.

REV is a commit on which the proofs passed, for example the `main` that you last ran them on.
The change is everything since then in this checkout: your commits, what `main` brought in
between, and edits that are not committed. FORK only fills in the commands (default ~/aeneas).

Prove the first list again. An entry or suite is on it if the change touches what it reads: the code
of its crate, one of its Lean modules, its entry or its script. A suite reads several crates.
Two suites link with Bald, so nearly every change of an ELF crate names them.

The modules right in verification/ are in no catalog. If one changed, the next list has those that depend on it.

The second list may also change. Its entries take a few items from a crate with new code, or they name
a type, trait, function or constant of a crate whose code they do not translate, and its declaration
changed, or that of a type in it. To see whether the translation shows that, no Lean is needed: the
command compares it with the one of REV. Prove the entries that it calls changed.

Some proofs quote the compiled code of a function, with the numbers of its blocks and locals, so that
nearly any edit of it breaks them. --copied lists only those functions that changed while the proofs'
copy did not. It takes a second. The nightly proof run finds the same. It can miss a change of a type
or of a derived function.

This reads names, and no compiler, so the second list is longer than need be. It ignores comments,
version numbers and tests. It leaves out the programs that compare finished links. One of these edits the source of some crates to watch a link.
If such a crate changed, a list names it, and says whether the edit still applies. The last list has the
Rust programs in verification/ that name a declaration that changed, and so may no longer compile.
"""

import argparse
from collections import Counter
from contextlib import redirect_stdout
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
REPO = None  # The original checkout when ROOT is a snapshot of the index.
TREE = None


def proof_dirs():
    return [ROOT / "verification/aeneas/control", ROOT / "verification/aeneas", ROOT / "verification"]


PROOFS = proof_dirs()
DECLARED = re.compile(
    # A type with its attributes and fields, or a macro.
    r"(?P<block>(?:^ *#\[.*\]\n)*^(?P<in> *)(?:pub(?:\([^)]*\))? )?(?:unsafe )?(?:struct|enum|union|trait|type|macro_rules!) (?P<type>\w+)"
    r"(?:[^{;]*;|[^{;]*\{(?:.*\}$|(?:.*\n)*?(?P=in)\})))"
    # The signature of a public function, a public constant, the types of an impl, and other names of an item.
    r"|^(?P<deep> *)pub(?:\([^)]*\))? (?P<text>(?:(?:const|async|unsafe|extern \"\w+\") )*fn (?P<fn>\w+)[^{;]*)"
    r"|^ *pub(?:\([^)]*\))? (?P<value>(?:const|static) (?P<const>\w+):[^;]*;)"
    r"|^ *(?P<impl>(?:unsafe )?impl\b[^{;]*)"
    r"|^ *pub use (?P<use>[^;]*);", re.M)
COMMENT = re.compile(r"^\s*//.*\n|\s+//[ /!].*$|^#\[cfg\(test\)\]\nmod \w+ \{\n(?:.*\n)*?\}$", re.M)
# So many functions have this name that it says nothing without the type.
COMMON = 3


def git(*args):
    return subprocess.run(["git", "-C", REPO or ROOT, *args], check=True, stdout=subprocess.PIPE, text=True).stdout


def catalogs():
    spec = importlib.util.spec_from_file_location("check_crates_aeneas", ROOT / "scripts/check-crates-aeneas.py")
    script = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    return script


def source_items(text):
    """Expose define_relocations! rows as the constants quoted by the proof scripts."""
    text = COMMENT.sub("", text)
    if "define_relocations!" not in text:
        return text

    def constants(block):
        return re.sub(r"^ *(pub(?:\([^)]*\))? +)?(\w+)\s*=\s*([^,\n]+),? *$",
                      r"\1const \2: u32 = \3;", block[1], flags=re.M)

    return re.sub(r"\bdefine_relocations!\s*\{([^{}]*)\}", constants, text)


def declarations(text):
    """What code elsewhere can see of a source file: the texts of the declarations of each name.
    A method has the name `Type::method`."""
    found, owner = {}, ""
    for match in DECLARED.finditer(source_items(text)):
        text = " ".join(next(filter(None, map(match.group, ["block", "text", "value", "impl", "use"]))).split())
        names = [match["type"] or match["fn"] or match["const"]]
        if match["impl"]:
            # An impl belongs to its type, and that of a trait also to the trait.
            head = re.sub(r"<[^<>]*>", "", re.sub(r"<[^<>]*>", "", re.sub(r"<[^<>]*>", "", text.partition(" where ")[0].replace("->", ""))))
            names = [name for part in re.sub(r"^(?:unsafe )?impl\s*", "", head).split(" for ") for name in re.findall(r"\w+", part)[-1:]]
            owner = names[-1] if names else ""
        elif match["use"]:
            names = [name for name in re.findall(r"\w+|\*", text) if name != "self"]
        elif match["fn"] and match["deep"]:
            names = [f"{owner}::{match['fn']}"]
        for name in names:
            found.setdefault(name, []).append(text)
    return found


def others(*paths):
    return git("ls-files", "--others", "--exclude-standard", "-z", "--", *paths).split("\0")[:-1]


class Diff:
    """Old blob IDs by path. Keep both sides of moves and include untracked files."""

    def __init__(self, rev, *paths, untracked=None):
        revisions = [rev, TREE] if TREE else [rev]
        records = iter(git("diff", "--raw", "--no-abbrev", "--no-renames", "-z", *revisions, "--", *paths).split("\0")[:-1])
        self.files = set()
        self.old = {}
        for header in records:
            path = next(records)
            oid = header.split()[2]
            self.files.add(path)
            if oid.strip("0"):
                self.old[path] = oid
        if not TREE:
            self.files.update(others(*paths) if untracked is None else untracked)

    def sources(self):
        """Read old sources in one Git process. Only additions have no old blob."""
        crates = {path: found[1] for path in self.files
                  if (found := re.fullmatch(r"crates/([\w-]+)/(?:src/.*|build\.rs)", path, re.S))
                  and not re.search(r"/tests?(?:/|\.rs$)", path)}
        ids = [self.old[path] for path in crates if path in self.old]
        data = io.BytesIO()
        if ids:
            request = "".join(oid + "\n" for oid in ids).encode()
            data = io.BytesIO(subprocess.run(["git", "-C", REPO or ROOT, "cat-file", "--batch"], check=True,
                                             input=request, stdout=subprocess.PIPE).stdout)
        for path, crate in crates.items():
            before = ""
            if path in self.old:
                header = data.readline().split()
                if len(header) != 3 or header[:2] != [self.old[path].encode(), b"blob"]:
                    raise ValueError(f"Expected old source blob for {path}, got {header!r}")
                blob = data.read(int(header[2]))
                before = io.TextIOWrapper(io.BytesIO(blob), errors="replace").read()
                if data.read(1) != b"\n":
                    raise ValueError(f"Truncated old source blob for {path}")
            now = (ROOT / path).read_text(errors="replace") if (ROOT / path).exists() else ""
            yield crate, before, now


class Change:
    """What differs from `rev`: the files, the crates with new code, and the names that these declare otherwise."""

    def __init__(self, rev, untracked=None):
        self.rev, self.code, self.names = rev, set(), {}
        diff = Diff(rev, untracked=untracked)
        self.files = diff.files
        for crate, before, now in diff.sources():
            texts = [COMMENT.sub("", text) for text in (before, now)]
            if texts[0].split() != texts[1].split():
                self.code.add(crate)
                old, new = map(declarations, texts)
                self.names.setdefault(crate, set()).update(
                    name for name in old.keys() | new.keys() if sorted(old.get(name, [])) != sorted(new.get(name, [])))


def before(rev, path):
    return subprocess.run(["git", "-C", REPO or ROOT, "show", f"{rev}:{path}"], stdout=subprocess.PIPE,
                          check=True, text=True, errors="replace").stdout


def exists(rev, path):
    return bool(subprocess.run(["git", "-C", REPO or ROOT, "ls-tree", "--name-only", rev, "--", f":/{path}"],
                               stdout=subprocess.PIPE, check=True, text=True).stdout)


def dependencies():
    """Each crate of the workspace, with those that it depends on at any distance."""
    direct = {}
    for manifest in (ROOT / "crates").glob("*/Cargo.toml"):
        package = tomllib.loads(manifest.read_text())
        tables = [package, *package.get("target", {}).values()]
        direct[manifest.parent.name] = {
            dep.get("package", name) if isinstance(dep, dict) else name
            for table in tables for kind in ("dependencies", "build-dependencies") for name, dep in table.get(kind, {}).items()}
    reached = {}

    def visit(name):
        if name not in reached:
            reached[name] = set()
            for other in direct[name] & direct.keys():
                reached[name] |= {other} | visit(other)
        return reached[name]
    return {name: visit(name) for name in direct}


class Rust:
    """Index the candidate lazily. Only changes to declarations need the workspace scan."""

    def __init__(self, depends):
        # Even unrelated crates count towards the threshold for common method names.
        self.sources = {name: "\n".join(COMMENT.sub("", path.read_text(errors="replace"))
                                  for path in sorted((ROOT / "crates" / name / "src").rglob("*.rs"))
                                  if not re.search(r"/tests?(?:/|\.rs$)", path.as_posix())) for name in depends}
        methods = Counter(name for text in self.sources.values() for name in re.findall(r"\bfn (\w+)", text))
        self.common = {name for name, count in methods.items() if count > COMMON}
        self.tokens = {}

    def crate(self, name):
        if name not in self.tokens:
            text = self.sources[name]
            words = set(re.findall(r"\w+", text))
            declared = {key: set(re.findall(r"\w+|\*", " ".join(lines))) for key, lines in declarations(text).items()}
            self.tokens[name] = words, declared
        return self.tokens[name]


class Shown:
    """Which changed names each crate mentions, also through the declarations of the crates between."""

    def __init__(self, change, depends, rust=None):
        self.names = {crate: {} for crate in depends}
        self.shown = {crate: set() for crate in depends}
        changed = {crate for crate, names in change.names.items() if names}
        if not changed:
            return
        rust = rust or Rust(depends)
        for crate in sorted(depends, key=lambda name: len(depends[name])):
            if crate not in changed and not depends[crate] & changed:
                continue
            words, declared = rust.crate(crate)
            # Index each dependency once, not once per declaration and fixed-point iteration.
            visible = {}
            for other in depends[crate]:
                imported = other.replace("-", "_") in words
                for name, origin in self.names[other].items():
                    owner, method, last = name.rpartition("::")
                    if imported or method:
                        required = owner if method and last in rust.common else None
                        visible.setdefault(last, set()).add((required, origin))
            self.shown[crate] = self.found(words, visible, {})
            names = self.names[crate] = dict.fromkeys(change.names.get(crate, []), crate)
            # A type that holds a changed one shows it, and so does a function that takes or returns one.
            while True:
                more = {name: min(origin) for name, tokens in declared.items() if name not in names
                        if (origin := self.found(tokens, visible, names))}
                if not more:
                    break
                names.update(more)

    @staticmethod
    def found(words, visible, own):
        """The crates whose changes these words show, including through local declarations."""
        shown = {own[name] for name in own.keys() & words}
        for word in visible.keys() & words:
            shown.update(origin for owner, origin in visible[word] if owner is None or owner in words)
        return shown

    def programs(self, probes, files, tokens=None):
        """The programs that were edited or show a change, and why."""
        if tokens is None:
            tokens = {}
        for path, crates in probes.items():
            if path not in tokens:
                tokens[path] = set(re.findall(r"\w+", COMMENT.sub("", path.read_text())))
            words = tokens[path]
            own = {path.relative_to(ROOT).as_posix()} & files
            if why := sorted(own) + sorted({origin for crate in crates for name, origin in self.names[crate].items()
                                           if name.rpartition("::")[2] in words}):
                yield path.name, why

    def crates(self, read):
        return sorted(set().union(*(self.shown[crate] for crate in read)) - read)


class Modules(dict):
    """Share resolved imports only within this checkout scan, keyed by file, not module name."""

    def __init__(self):
        super().__init__()
        self.imports = {}
        self.paths = {}
        self.standalone = set()
        self.standalone_users = None

    def imported(self, path):
        if path not in self.imports:
            self.imports[path] = imported(path, self)
            self.paths[path] = path.relative_to(ROOT).as_posix()
        return self.imports[path]


def modules():
    """Each proof file by the name that others import or list it by, with its paths."""
    found = Modules()
    control, aeneas, verification = PROOFS
    for path in verification.glob("*.lean"):
        found.standalone.add(path)
        found.setdefault(path.stem, set()).add(path)
    for path in aeneas.rglob("*.lean"):
        # rglob already gives us the common prefix. Control files also
        # have their own import root, even when a module name coincides.
        parts = path.parts[len(aeneas.parts):]
        if parts[0] == control.name:
            parts = parts[1:]
        name = "/".join(parts).removesuffix(".lean")
        found.setdefault(name, set()).add(path)
    return found


def imported(path, known):
    """The proof files that this one imports."""
    # The files right in `verification` are compiled without the others, some of which have the same name.
    alone = path in known.standalone
    return [other for name in re.findall(r"^(?:public |meta )*import\s+(?:all\s+)?(\S+)", path.read_text(), re.M)
            for other in known.get(name.replace(".", "/"), ()) if not alone or other in known.standalone]


def closure(names, known):
    """The files of these modules and of all that they import."""
    files, todo = set(), [path for name in names for path in known.get(name, ())]
    while todo:
        path = todo.pop()
        if path not in files:
            files.add(path)
            todo += known.imported(path)
    return {known.paths[path] for path in files}


def dependents(files, known):
    """The modules right in `verification` that import one of these files, and that no other such module imports."""
    todo = [ROOT / path for path in files if re.fullmatch(r"verification/[^/]+\.lean", path)]
    if not todo:
        return []
    if known.standalone_users is None:
        users = {}
        for path in known.standalone:
            users.setdefault(path, set())
            for other in known.imported(path):
                users.setdefault(other, set()).add(path)
        known.standalone_users = users
    users = known.standalone_users
    reached = set()
    while todo:
        path = todo.pop()
        if path in users and path not in reached:
            reached.add(path)
            todo.extend(users[path])
    return sorted(path.stem for path in reached if not users[path])


def braces(word):
    """The words that Bash makes of `A{B,C}D`."""
    if not (found := re.fullmatch(r"([^{}]*)\{([^{}]*)\}(.*)", word)):
        return [word]
    return [rest for middle in found[2].split(",") for rest in braces(found[1] + middle + found[3])]


def suite_reads(text, known, crates):
    """The crates and the files that a script names."""
    words = [word for part in re.findall(r"[\w/{},.-]+", text) for word in braces(part)]
    named = {word.replace("_", "-") for word in re.findall(r"\bbald[-_][\w-]+", text)}
    named |= {f"bald-{word}" for word in re.findall(r"^\s*translate \w+ ([\w-]+)", text, re.M)}
    # A directory for a translation can have the name of a proof.
    made = {word for line in re.findall(r"(?:\bmkdir|-dest)((?: +[\w-]+)+)", text) for word in line.split()}
    names = {end for word in words if word not in made for stem in [word.removesuffix(".lean")]
             for end in [stem, stem.partition("/")[2], stem.rpartition("/")[2]] if end in known}
    files = closure(names, known) | {f"scripts/{word}" for word in re.findall(r"[\w-]+\.(?:sh|py)", text)}
    files |= {path for path in re.findall(r"verification/[\w./-]+", text)}
    files |= {path for name in re.findall(r"\bfrom (\w+) import\b", text) if (ROOT / (path := f"scripts/{name}.py")).exists()}
    # The other scripts only take the pin from this one, which changes them all.
    return named & crates, files - {"scripts/check-relr-aeneas.sh"}


def suites(known, depends):
    """Each script that proves code outside the catalogs: its command, crates and files."""
    crates = set(depends)
    control, script = ROOT / "verification/aeneas/control", (ROOT / "scripts/check-aeneas.sh").read_text()
    bodies = {name: body + line for name, body, line
              in re.findall(r"^(\w+)\(\) (?:[({]\n(.*?)^[)}]|\{ ([^\n]*) \})$", script, re.M | re.S)}

    def called(*names):
        found, todo = [], list(names)
        while todo:
            name = todo.pop()
            if name not in found:
                found.append(name)
                todo += [other for other in re.findall(r"\w+", bodies[name]) if other in bodies]
        return "\n".join(bodies[name] for name in found)
    waves = re.search(r"^proofs=\((.*?)\)", script, re.M | re.S)[1].split()
    parts = {"--control": called("octets", "control_extract", "control_check", *waves), "--cli": called("octets", "cli"),
             "--reference": called("reference_suite", "octets", "placement_alignment", "archive_state", "comdat_comparator")}
    # The manifests name each package without `bald-`, first on the line.
    # The patch proofs run with --reference.
    listed = {patch: {f"bald-{line.split()[0]}" for path in (*control.glob("*.txt"), *control.glob("*.manifest"))
                      if path.name.startswith("patch-") == patch for line in path.read_text().splitlines()
                      if line.strip() and not line.startswith("#")} for patch in (False, True)}
    for option, text in parts.items():
        read, files = suite_reads(text, known, crates)
        if option == "--control":
            read |= listed[False] & crates | suite_reads((ROOT / "scripts/aeneas-control.sh").read_text(), known, crates)[0]
            files |= {path.relative_to(ROOT).as_posix() for path in control.iterdir()}
        if option == "--reference":
            read |= listed[True] & crates
        yield f"scripts/check-aeneas.sh FORK {option}", read, files | {"scripts/check-aeneas.sh", "scripts/aeneas-control.sh"}
    for path in sorted((ROOT / "scripts").glob("check-*-aeneas.sh")):
        read, files = suite_reads(path.read_text(), known, crates)
        # Most of them take the Rust from crates that only their Python script names, and the edits from its table.
        for text in [(ROOT / name).read_text() for name in sorted(files) if re.fullmatch(r"scripts/[\w-]+\.py", name) and (ROOT / name).exists()]:
            read |= {word.replace("_", "-") for word in re.findall(r"\bbald[-_][\w-]+", text)} & crates
            files |= {f"scripts/{name}" for name in re.findall(r"[\w-]+\.tsv\b", text)}
        yield f"scripts/{path.name} FORK", read, files | {f"scripts/{path.name}"}
    linker = {"bald-elf"} | depends["bald-elf"] if "bald-elf" in depends else set()
    for option, text in image_suites((ROOT / "scripts/check-relr-proof.sh").read_text()).items():
        read, files = suite_reads(text, known, crates)
        read |= {f"bald-elf-replace-{word}" for words in re.findall(r"^relr_crates=\((.*?)\)", text, re.M | re.S) for word in words.split()}
        # Their programs compare what this linker writes.
        yield f"scripts/check-relr-proof.sh {option}", read & crates | linker, files | {"scripts/check-relr-proof.sh"}


def image_suites(text):
    """The parts of check-relr-proof.sh that --static and --dynamic run."""
    dynamic = text[:text.index("\n    exit 0\n")]
    # The functions of --dynamic, its replays, and the modules that compile_modules adds after the return of --static.
    parts = (r"^check_dynamic_\w+\(\) \{\n.*?^\}\n", r"^ *dynamic_replays=\(\n.*?^ *\)\n", r"(?<=^        return\n    fi\n).*?^\}\n")
    static, found = re.subn("|".join(parts), "", text, flags=re.M | re.S)
    if found < 5:
        sys.exit("changed-proofs.py no longer finds the parts of check-relr-proof.sh that only --dynamic runs.")
    return {"--static": static, "--dynamic": dynamic}


def programs(files, known):
    """These files, with the Python modules, proofs and Rust programs that the Python ones among them name."""
    folders = ("verification", "scripts")
    found, todo = set(), [*files]
    while todo:
        if (path := todo.pop()) in found:
            continue
        found.add(path)
        if path.startswith(folders) and path.endswith(".py") and (ROOT / path).exists():
            text = (ROOT / path).read_text()
            names = [f"{name}.py" for name in re.findall(r"^\s*(?:from|import) (\w+)", text, re.M)] + re.findall(r"\b\w+\.(?:py|rs)\b", text)
            todo += [f"{folder}/{name}" for folder in folders for name in names if (ROOT / folder / name).exists()]
            todo += closure(re.findall(r"\b(\w+)\.lean\b", text), known)
    return found


def functions(text):
    """The texts of the functions and constants of a source file, by name."""
    found = {}
    for match in re.finditer(r"^( *)(?:pub(?:\([^)]*\))? )?(?:(?:const|async|unsafe|extern \"\w+\") )*fn (\w+)[^{;]*"
                             r"(?:\{.*\}$|\{(?:.*\n)*?\1\})|^ *(?:pub(?:\([^)]*\))? )?(?:const|static) (\w+):[^;]*;",
                             source_items(text), re.M):
        found.setdefault(match[2] or match[3], []).append(" ".join(match[0].split()))
    return found


def quotations():
    control = "verification/aeneas/control"
    quoted = {}
    for path in (ROOT / control).glob("*.txt"):
        for line in path.read_text().splitlines():
            if line.strip() and not line.startswith("#"):
                crate, _, pattern = line.split(None, 2)
                quoted.setdefault(f"bald-{crate}", set()).update(re.findall(r"\w+", pattern.partition(" @")[0]))
    digests = f"{control}/control.sha256"
    return quoted, digests, set((ROOT / digests).read_text().splitlines())


def copied(rev, inputs=None):
    """The functions with new code whose old code a proof copies, and the command that brings the copy up to date."""
    quoted, digests, current = inputs or quotations()
    # A program with another digest than before was generated again.
    fresh = {line.split()[1] for line in set(before(rev, digests).splitlines()) ^ current}
    renumber = "scripts/renumber-aeneas-proofs.py FORK, then scripts/check-aeneas.sh FORK --control"
    copies = [(crate, words, renumber) for crate, words in quoted.items() if f"Control_{crate.replace('-', '_')}.lean" not in fresh]
    if not copies:
        return {}
    sources = {crate: ({}, {}) for crate, _, _ in copies}
    diff = Diff(rev, *(f"crates/{crate}/src/" for crate in sources))
    for crate, old, new in diff.sources():
        for found, text in zip(sources[crate], (old, new)):
            for name, bodies in functions(text).items():
                found.setdefault(name, []).extend(bodies)
    stale = {}
    for crate, words, command in copies:
        old, new = sources[crate]
        for name in sorted(words & (old.keys() | new.keys())):
            if sorted(old.get(name, [])) != sorted(new.get(name, [])):
                stale.setdefault(command, []).append(f"{crate}: {name}")
    return stale


def catalogs_for(known, crates):
    """Resolve candidate catalog inputs and Lean closures once, independently of old entries."""
    for form in [None, *catalogs().FORMATS]:
        stem = f"scripts/crates-aeneas{f'-{form}' if form else ''}"
        catalog = tomllib.loads((ROOT / f"{stem}.toml").read_text())
        models = catalog.pop("models", {})
        rows = set((ROOT / f"{stem}-mutations.tsv").read_text().splitlines())
        entries = []
        reading = set()
        for name, entry in catalog.items():
            if entry.get("shared") or reading & set(entry.get("uses", [])):
                reading.add(name)
            paths = [*entry.get("roots", []), *entry.get("include", []), *entry.get("types", []), *entry.get("functions", [])]
            own = {f"bald-{part}" for part in [name, *(used.rpartition("/")[2] for used in entry.get("uses", []))]}
            some = {found.replace("_", "-") for path in paths for found in re.findall(r"\bbald_\w+", path)}
            files = closure([*entry["modules"], *filter(None, [entry.get("cases")])], known)
            entries.append((name, entry, own & crates, some & crates - own, files))
        yield form or "shared", stem, models, rows, reading, entries


def entries(catalogs, change):
    for form, stem, models, rows, reading, current in catalogs:
        manifest, mutations = f"{stem}.toml", f"{stem}-mutations.tsv"
        if manifest in change.files and not exists(change.rev, manifest):
            old, previous = {}, set()
        else:
            old = tomllib.loads(before(change.rev, manifest)) if manifest in change.files else None
            previous = set(before(change.rev, mutations).splitlines()) if mutations in change.files else rows
        shared = ["shared models"] * (old is not None and models != old.pop("models", {}))
        types = [path for path in ["verification/aeneas/SharedTypes.lean"] if path in change.files]
        edited = {line.split("\t")[1] for line in rows ^ previous}
        for name, entry, own, some, files in current:
            changed = name in edited or (old is not None and entry != old.get(name))
            yield form, name, changed, shared + types * (name in reading), own, some, files


def probes():
    """The Rust programs of check-proof-probes.py, with the crates that they name."""
    spec = importlib.util.spec_from_file_location("probes", ROOT / "scripts/check-proof-probes.py")
    script = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    return script.programs()


def observed(crates):
    """What the instrumented build of check-relr-proof.sh says of the crates that changed."""
    from link_observed_build import stale
    return [f"  {crate}: " + (f"the edit fails, {reason}" if reason else "the edit applies") for crate, reason in stale(crates).items()]


class Scan:
    """Candidate inputs shared by all comparisons in one invocation."""

    def __init__(self):
        sys.path.insert(0, str(ROOT / "verification"))
        self.depends, self.known = dependencies(), modules()
        self.catalogs = list(catalogs_for(self.known, set(self.depends)))
        self.suites = [(cmd, read, programs(files, self.known)) for cmd, read, files in suites(self.known, self.depends)]
        self.probes, self.tokens = probes(), {}
        self.untracked = [] if TREE else others()
        self.pin = (ROOT / "scripts/check-relr-aeneas.sh").read_text()
        self.rust = None


class ImpactUnion:
    """Collect before rendering so command text and abbreviated reasons need no parsing."""

    def __init__(self):
        self.roots = {}
        self.suites = {}
        self.unknowns = {}
        self.copies = {}

    def suite(self, command, kind, rev):
        hits = self.suites.setdefault(command, dict(required=[], possible=[]))
        hits[kind].append(rev)

    def result(self, reports, copied_only):
        if copied_only:
            checks = dict(copied=self.copies)
        else:
            checks = dict(roots=self.roots, suites=self.suites, unknowns=self.unknowns)
        return dict(tree=TREE, reports=reports, union=checks)


def report(rev, fork, scan, quotes, union=None):
    if quotes is not None:
        for command, names in copied(rev, quotes).items():
            command = command.replace("FORK", fork)
            if union:
                functions = union.copies.setdefault(command, {})
                for name in names:
                    functions.setdefault(name, []).append(rev)
            print(f"The proofs copy the compiled code of these functions, which changed since {rev[:10]}:")
            print(*(f"  {name}" for name in names), sep="\n")
            print(f"Bring them up to date with {command}")
        return
    change = Change(rev, scan.untracked)
    if scan.rust is None and any(change.names.values()):
        scan.rust = Rust(scan.depends)
    shown = Shown(change, scan.depends, scan.rust)

    # Only direct hits select a required check. Keep the full inputs before
    # show() abbreviates the reasons, separate from standalone root walks.
    covered = set()

    def reasons(read, files):
        hits = files & change.files
        if union and hits:
            covered.update(hits)
        return sorted(read & change.code) + sorted(hits)

    def show(why):
        return ", ".join(why[:4]) + (f" and {len(why) - 4} more" if len(why) > 4 else "")
    first, second, commands, compared = [], [], {}, {}
    for form, name, own, shared, read, some, files in entries(scan.catalogs, change):
        if why := ["its entry"] * own + reasons(read, files):
            first.append(f"  {form} {name}: {show(why)}")
            commands.setdefault(form, []).append(name)
        elif why := shared + sorted({*reasons(some, set()), *shown.crates(read | some)}):
            second.append(f"  {form} {name}: {show(why)}")
            compared.setdefault(form, []).append(name)
    for command, read, files in scan.suites:
        command = command.replace("FORK", fork)
        if why := reasons(read, files):
            first.append(f"  {command}: {show(why)}")
            if union:
                union.suite(command, "required", rev)
        elif why := shown.crates(read):
            if union:
                union.suite(command, "possible", rev)
            second.append(f"  {command}: {show(why)}")
    tools = change.files & {"scripts/check-crates-aeneas.py", "scripts/aeneas-chain.lean", "scripts/compile-lean.py",
                            "rust-toolchain.toml", "verification/lean-toolchain"}
    pin = [re.search(r"^pin=.*$", text, re.M)[0] for text in (
        before(change.rev, "scripts/check-relr-aeneas.sh"), scan.pin)]
    if everything := sorted(tools) + ["the Aeneas pin"] * (pin[0] != pin[1]):
        if union:
            union.unknowns.setdefault(rev, []).extend(everything)
        print(f"All proofs read {' and '.join(everything)}, which changed. The lists below leave that out.\n")
    print("Prove these again:", *first or ["  nothing"], sep="\n")
    for form, names in commands.items():
        print(f"\n  scripts/check-crates-aeneas.py --format {form} {fork} {' '.join(names)}")
    roots = dependents(change.files, scan.known)
    if union:
        for root in roots:
            union.roots.setdefault(root, []).append(rev)
        # A deleted module or import cycle can disappear from the candidate's
        # root walk. Never present those paths as covered by the remaining roots.
        standalone = {path for path in change.files if re.fullmatch(r"verification/[^/]+\.lean", path)}
        if missing := standalone - closure(roots, scan.known):
            union.unknowns.setdefault(rev, []).extend(sorted(missing))
        # A suite may still mention a deleted file by its literal path.
        missing = sorted(path for path in change.files
                         if path.startswith("verification/aeneas/") and path.endswith(".lean")
                         and (path not in covered or not (ROOT / path).is_file()))
        if missing:
            union.unknowns.setdefault(rev, []).extend(missing)
    if roots:
        print("\nThese modules of verification/ import one that changed, some through others. Compile them without the catalogs:",
              f"  {' '.join(roots)}", "", f"  (cd verification && LEAN_PATH=$(mktemp -d) python3 ../scripts/compile-lean.py --deps {' '.join(roots)})", sep="\n")
    print("\nThese may also change, if an item, type or signature that they show did. Compare their translations:",
          *second or ["  nothing"], sep="\n")
    for form, names in compared.items():
        print(f"\n  scripts/check-crates-aeneas.py --format {form} --compare {rev[:10]} {fork} {' '.join(names)}")
    if lines := observed(change.code):
        print("\nscripts/check-relr-proof.sh --static builds edited copies of these crates:", *lines, sep="\n")
    if broken := dict(shown.programs(scan.probes, change.files, scan.tokens)):
        print("\nThese Rust programs name something that changed. See whether they still compile:",
              *(f"  verification/{name}: {show(why)}" for name, why in broken.items()), sep="\n")
        print(f"\n  scripts/check-proof-probes.py {' '.join(broken)}")


def run(args, revisions):
    quotes = quotations() if args.copied else None
    scan = None if args.copied else Scan()
    union = ImpactUnion() if args.union else None
    results = []
    reports = {}
    for rev in revisions:
        if union and rev in reports:
            results.append(reports[rev])
            continue
        with redirect_stdout(io.StringIO()) as output:
            report(rev, args.fork, scan, quotes, union)
        reports[rev] = dict(commit=rev, tree=TREE, report=output.getvalue())
        results.append(reports[rev])
    # Never publish a partial batch if a later comparison failed.
    if union:
        print(json.dumps(union.result(results, args.copied), sort_keys=True))
    elif args.batch:
        print(json.dumps(results))
    else:
        print(results[0]["report"], end="")


def main():
    global ROOT, PROOFS, REPO, TREE
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--copied", action="store_true", help="list only the functions whose compiled code a proof copies")
    parser.add_argument("--batch", action="store_true", help="compare multiple commits in one scan")
    parser.add_argument("--union", action="store_true", help="group batch checks by target with baseline provenance")
    parser.add_argument("--staged", action="store_true", help="compare against the staged tree only")
    parser.add_argument("--fork", metavar="FORK")
    parser.add_argument("revs", metavar="REV", nargs="+")
    args = parser.parse_args()
    if args.union and not args.batch:
        parser.error("--union requires --batch")
    if not args.batch and len(args.revs) > 1:
        if len(args.revs) != 2 or args.fork is not None:
            parser.error("use --batch for multiple revisions")
        args.fork = args.revs.pop()
    if args.fork is None:
        args.fork = "~/aeneas"
    revisions = [git("rev-parse", "--verify", "--end-of-options", f"{rev}^{{commit}}").strip() for rev in args.revs]
    if git("ls-files", "--unmerged", "-z"):
        parser.error("resolve index conflicts first")
    if not args.staged:
        return run(args, revisions)

    # All readers (including imported probe and instrumentation helpers) must
    # see the same candidate as the diff, even with a dirty working directory.
    with tempfile.TemporaryDirectory() as temp:
        TREE = git("write-tree").strip()
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(temp) / "index"))
        snapshot = Path(temp) / "tree"
        for command in (["read-tree", TREE], ["checkout-index", "--all", f"--prefix={snapshot}/"]):
            subprocess.run(["git", "-C", ROOT, *command], env=env, check=True)
        REPO, ROOT = ROOT, snapshot
        PROOFS = proof_dirs()
        run(args, revisions)


if __name__ == "__main__":
    main()
