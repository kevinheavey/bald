#!/usr/bin/env python3
"""List the proofs that a change can break, and the commands that check them.

    scripts/changed-proofs.py REV [FORK]
    scripts/changed-proofs.py --copied REV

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
version numbers and tests. It leaves out the Kani harnesses, for which there is kani-changes.py, and
the programs that compare finished links. One of these edits the source of some crates to watch a link.
If such a crate changed, a list names it, and says whether the edit still applies. The last list has the
Rust programs in verification/ that name a declaration that changed, and so may no longer compile.
"""

import argparse
from collections import Counter
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]
PROOFS = [ROOT / "verification/aeneas/control", ROOT / "verification/aeneas", ROOT / "verification"]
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
    return subprocess.run(["git", "-C", ROOT, *args], check=True, stdout=subprocess.PIPE, text=True).stdout


def catalogs():
    spec = importlib.util.spec_from_file_location("check_crates_aeneas", ROOT / "scripts/check-crates-aeneas.py")
    script = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    return script


def declarations(text):
    """What code elsewhere can see of a source file: the texts of the declarations of each name.
    A method has the name `Type::method`."""
    found, owner = {}, ""
    for match in DECLARED.finditer(COMMENT.sub("", text)):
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


class Change:
    """What differs from `rev`: the files, the crates with new code, and the names that these declare otherwise."""

    def __init__(self, rev):
        self.rev, self.code, self.names = rev, set(), {}
        self.files = {*git("diff", "--no-renames", "--name-only", rev).splitlines(),
                      *git("ls-files", "--others", "--exclude-standard").splitlines()}
        for path in self.files:
            if not (found := re.fullmatch(r"crates/([\w-]+)/(?:src/.*|build\.rs)", path)) or re.search(r"/tests?(?:/|\.rs$)", path):
                continue
            now = (ROOT / path).read_text(errors="replace") if (ROOT / path).exists() else ""
            texts = [COMMENT.sub("", text) for text in (self.before(path), now)]
            if texts[0].split() != texts[1].split():
                self.code.add(found[1])
                old, new = map(declarations, texts)
                self.names.setdefault(found[1], set()).update(
                    name for name in old.keys() | new.keys() if sorted(old.get(name, [])) != sorted(new.get(name, [])))

    def before(self, path):
        return subprocess.run(["git", "-C", ROOT, "show", f"{self.rev}:{path}"], stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL, text=True, errors="replace").stdout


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


class Shown:
    """Which changed names each crate mentions, also through the declarations of the crates between."""

    def __init__(self, change, depends):
        self.depends = depends
        self.sources = {name: "\n".join(COMMENT.sub("", path.read_text(errors="replace"))
                                        for path in sorted((ROOT / "crates" / name / "src").rglob("*.rs"))
                                        if not re.search(r"/tests?(?:/|\.rs$)", path.as_posix())) for name in depends}
        self.words = {name: set(re.findall(r"\w+", text)) for name, text in self.sources.items()}
        methods = Counter(name for text in self.sources.values() for name in re.findall(r"\bfn (\w+)", text))
        self.common = {name for name, count in methods.items() if count > COMMON}
        # The names that show the change of a crate, by the crate that declares them.
        self.names = {}
        changed = {crate for crate, names in change.names.items() if names}
        for crate in sorted(depends, key=lambda name: len(depends[name])):
            names = self.names[crate] = dict.fromkeys(change.names.get(crate, []), crate)
            if crate not in changed and not depends[crate] & changed:
                continue
            declared = declarations(self.sources[crate])
            # A type that holds a changed one shows it, and so does a function that takes or returns one.
            while True:
                more = {name: min(origin) for name, texts in declared.items() if name not in names
                        if (origin := self.found(crate, set(re.findall(r"\w+|\*", " ".join(texts))), names))}
                if not more:
                    break
                names.update(more)

    def found(self, crate, words, own={}):
        """The crates whose changes these words of `crate` show."""
        shown = {origin for name, origin in own.items() if name in words}
        for other in self.depends[crate]:
            imported = other.replace("-", "_") in self.words[crate]
            for name, origin in self.names[other].items():
                owner, method, last = name.rpartition("::")
                if last in words and (owner in words if method and last in self.common else imported or method):
                    shown.add(origin)
        return shown

    def programs(self, probes, files):
        """The programs that were edited or show a change, and why."""
        for path, crates in probes.items():
            words = set(re.findall(r"\w+", COMMENT.sub("", path.read_text())))
            own = {path.relative_to(ROOT).as_posix()} & files
            if why := sorted(own) + sorted({origin for crate in crates for name, origin in self.names[crate].items()
                                           if name.rpartition("::")[2] in words}):
                yield path.name, why

    def crates(self, read):
        return sorted(set().union(*(self.found(crate, self.words[crate]) for crate in read)) - read)


def modules():
    """Each proof file by the name that others import or list it by, with its paths."""
    found = {}
    for home in PROOFS:
        for path in home.rglob("*.lean"):
            name = path.relative_to(home).with_suffix("").as_posix()
            if "/" not in name or home != PROOFS[-1] and not name.startswith("control/"):
                found.setdefault(name, set()).add(path)
    return found


def imported(path, known):
    """The proof files that this one imports."""
    # The files right in `verification` are compiled without the others, some of which have the same name.
    alone = path.is_relative_to(PROOFS[-1]) and not path.is_relative_to(PROOFS[-2])
    return [other for name in re.findall(r"^(?:public |meta )*import\s+(?:all\s+)?(\S+)", path.read_text(), re.M)
            for other in known.get(name.replace(".", "/"), ()) if not (alone and other.is_relative_to(PROOFS[-2]))]


def closure(names, known):
    """The files of these modules and of all that they import."""
    files, todo = set(), [path for name in names for path in known.get(name, ())]
    while todo:
        path = todo.pop()
        if path not in files:
            files.add(path)
            todo += imported(path, known)
    return {path.relative_to(ROOT).as_posix() for path in files}


def dependents(files, known):
    """The modules right in `verification` that import one of these files, and that no other such module imports."""
    users = {path: imported(path, known) for paths in known.values() for path in paths if path.parent == PROOFS[-1]}
    reached = {path for path in users if path.relative_to(ROOT).as_posix() in files}
    while more := {path for path, others in users.items() if path not in reached and reached & {*others}}:
        reached |= more
    below = {other for path in reached for other in users[path]}
    return sorted(path.stem for path in reached - below)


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
    names = {end for word in words for stem in [word.removesuffix(".lean")]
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
                             COMMENT.sub("", text), re.M):
        found.setdefault(match[2] or match[3], []).append(" ".join(match[0].split()))
    return found


def copied(change):
    """The functions with new code whose old code a proof copies, and the command that brings the copy up to date."""
    control = "verification/aeneas/control"
    quoted = {}
    for path in (ROOT / control).glob("*.txt"):
        for line in path.read_text().splitlines():
            if line.strip() and not line.startswith("#"):
                crate, _, pattern = line.split(None, 2)
                quoted.setdefault(f"bald-{crate}", set()).update(re.findall(r"\w+", pattern.partition(" @")[0]))
    # A program with another digest than before was generated again.
    digests = f"{control}/control.sha256"
    fresh = {line.split()[1] for line in {*change.before(digests).splitlines()} ^ {*(ROOT / digests).read_text().splitlines()}}
    renumber = "scripts/renumber-aeneas-proofs.py FORK, then scripts/check-aeneas.sh FORK --control"
    copies = [(crate, words, renumber) for crate, words in quoted.items() if f"Control_{crate.replace('-', '_')}.lean" not in fresh]
    stale = {}
    for crate, words, command in copies:
        texts = [{}, {}]
        for path in change.files:
            if path.startswith(f"crates/{crate}/src/") and not re.search(r"/tests?(?:/|\.rs$)", path):
                now = (ROOT / path).read_text(errors="replace") if (ROOT / path).exists() else ""
                for found, text in zip(texts, (change.before(path), now)):
                    for name, bodies in functions(text).items():
                        found.setdefault(name, []).extend(bodies)
        old, new = texts
        for name in sorted(words & (old.keys() | new.keys())):
            if sorted(old.get(name, [])) != sorted(new.get(name, [])):
                stale.setdefault(command, []).append(f"{crate}: {name}")
    return stale


def entries(script, change, known, crates):
    """Each catalog entry: its format and name, whether it changed, the crates whose proofs it needs,
    those that it takes items from, and its files. `shared` names what it has in common with other entries that changed."""
    for form in [None, *script.FORMATS]:
        stem = f"scripts/crates-aeneas{f'-{form}' if form else ''}"
        old = tomllib.loads(change.before(f"{stem}.toml"))
        rows = change.before(f"{stem}-mutations.tsv").splitlines()
        catalog = tomllib.loads((ROOT / f"{stem}.toml").read_text())
        models = ["shared models"] * (catalog.pop("models", {}) != old.pop("models", {}))
        types = [path for path in ["verification/aeneas/SharedTypes.lean"] if path in change.files]
        edited = {line.split("\t")[1] for line in {*rows} ^ {*(ROOT / f"{stem}-mutations.tsv").read_text().splitlines()}}
        reading = set()
        for name, entry in catalog.items():
            if types and (entry.get("shared") or reading & set(entry.get("uses", []))):
                reading.add(name)
            paths = [*entry["roots"], *entry.get("include", []), *entry.get("types", []), *entry.get("functions", [])]
            own = {f"bald-{part}" for part in [name, *entry.get("uses", [])]}
            some = {found.replace("_", "-") for path in paths for found in re.findall(r"\bbald_\w+", path)}
            shared = models + types * (name in reading)
            yield (form or "shared", name, name in edited or entry != old.get(name), shared, own & crates, some & crates - own,
                   closure([*entry["modules"], entry["cases"]], known))


def probes():
    """The Rust programs of check-proof-probes.py, with the crates that they name."""
    spec = importlib.util.spec_from_file_location("probes", ROOT / "scripts/check-proof-probes.py")
    script = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    return script.programs()


def observed(crates):
    """What the instrumented build of check-relr-proof.sh says of the crates that changed."""
    sys.path.insert(0, str(ROOT / "verification"))
    from link_observed_build import stale
    return [f"  {crate}: " + (f"the edit fails, {reason}" if reason else "the edit applies") for crate, reason in stale(crates).items()]


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--copied", action="store_true", help="list only the functions whose compiled code a proof copies")
    parser.add_argument("rev", metavar="REV")
    parser.add_argument("fork", metavar="FORK", nargs="?", default="~/aeneas")
    args = parser.parse_args()
    rev = git("rev-parse", "--verify", f"{args.rev}^{{commit}}").strip()
    change = Change(rev)
    if args.copied:
        for command, names in copied(change).items():
            print(f"The proofs copy the compiled code of these functions, which changed since {rev[:10]}:")
            print(*(f"  {name}" for name in names), sep="\n")
            print(f"Bring them up to date with {command.replace('FORK', args.fork)}")
        return
    depends, known, script = dependencies(), modules(), catalogs()
    shown = Shown(change, depends)
    crates = set(depends)

    def reasons(read, files):
        return sorted(read & change.code) + sorted(files & change.files)

    def show(why):
        return ", ".join(why[:4]) + (f" and {len(why) - 4} more" if len(why) > 4 else "")
    first, second, commands, compared = [], [], {}, {}
    for form, name, own, shared, read, some, files in entries(script, change, known, crates):
        if why := ["its entry"] * own + reasons(read, files):
            first.append(f"  {form} {name}: {show(why)}")
            commands.setdefault(form, []).append(name)
        elif why := shared + sorted({*reasons(some, set()), *shown.crates(read | some)}):
            second.append(f"  {form} {name}: {show(why)}")
            compared.setdefault(form, []).append(name)
    more = []
    for command, read, files in suites(known, depends):
        command = command.replace("FORK", args.fork)
        if why := reasons(read, programs(files, known)):
            first.append(f"  {command}: {show(why)}")
            more.append(command)
        elif why := shown.crates(read):
            second.append(f"  {command}: {show(why)}")
    tools = change.files & {"scripts/check-crates-aeneas.py", "scripts/aeneas-chain.lean", "scripts/compile-lean.py",
                            "rust-toolchain.toml", "verification/lean-toolchain"}
    pin = [re.search(r"^pin=.*$", text, re.M)[0] for text in (
        change.before("scripts/check-relr-aeneas.sh"), (ROOT / "scripts/check-relr-aeneas.sh").read_text())]
    if everything := sorted(tools) + ["the Aeneas pin"] * (pin[0] != pin[1]):
        print(f"All proofs read {' and '.join(everything)}, which changed. The lists below leave that out.\n")
    print("Prove these again:", *first or ["  nothing"], sep="\n")
    for form, names in commands.items():
        print(f"\n  scripts/check-crates-aeneas.py --format {form} {args.fork} {' '.join(names)}")
    if roots := dependents(change.files, known):
        print("\nThese modules of verification/ import one that changed, some through others. Compile them without the catalogs:",
              f"  {' '.join(roots)}", "", f"  (cd verification && LEAN_PATH=$(mktemp -d) python3 ../scripts/compile-lean.py --deps {' '.join(roots)})", sep="\n")
    print("\nThese may also change, if an item, type or signature that they show did. Compare their translations:",
          *second or ["  nothing"], sep="\n")
    for form, names in compared.items():
        print(f"\n  scripts/check-crates-aeneas.py --format {form} --compare {rev[:10]} {args.fork} {' '.join(names)}")
    if lines := observed(change.code):
        print("\nscripts/check-relr-proof.sh --static builds edited copies of these crates:", *lines, sep="\n")
    if broken := dict(shown.programs(probes(), change.files)):
        print("\nThese Rust programs name something that changed. See whether they still compile:",
              *(f"  verification/{name}: {show(why)}" for name, why in broken.items()), sep="\n")
        print(f"\n  scripts/check-proof-probes.py {' '.join(broken)}")


if __name__ == "__main__":
    main()
