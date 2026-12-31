#!/usr/bin/env python3
"""Check that every proof module is compiled by a catalog, a script or a workflow.

A module that nothing compiles can stop holding without anyone noticing. A module counts as compiled if a
catalog lists it, if a workflow or a script that one runs names it, or if such a module imports it. This takes a name in a
comment for a use, so it finds modules that were forgotten, not ones that were taken out on purpose.

  scripts/check-proof-modules.py            compare the modules that differ from origin/main with
                                            verification/aeneas/unchecked.txt, which may only shrink
  scripts/check-proof-modules.py --all      compare all
  scripts/check-proof-modules.py --remove   take out of the list what is compiled or gone by now
"""

import importlib.util
import re
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LISTED = ROOT / "verification/aeneas/unchecked.txt"
# check-lean-formats.py compiles every module whose name starts so.
FORMATS = ("CoreLink", "PeLink", "WasmLink", "MachoLink")


def spelled(word):
    """The words that Bash makes of braces: `Link{Cut,Window}Check` stands for two."""
    if not (braces := re.search(r"\{([^{}$]*,[^{}$]*)\}", word)):
        return [word]
    return [found for part in braces[1].split(",") for found in spelled(word[:braces.start()] + part + word[braces.end():])]


def named(text):
    """The names in a script, and the starts of those that it writes with a star."""
    words = {name for word in re.findall(r"[\w{},./\"$*-]+", text) for part in spelled(word.replace('"', ""))
             for name in re.findall(r"[A-Za-z_]\w*\*?", part)}
    # check-aeneas.sh puts these names together.
    for name in re.findall(r"\brefines \w+ (\w+)", text):
        words |= {f"{name}Mir", f"{name}Refines"}
    return ({word for word in words if not word.endswith("*")},
            tuple(re.findall(r"\b([A-Z][a-z]\w{2,})\*\.lean", text)))


def reached(workflows, scripts):
    """The texts of the workflows and of all scripts that they name, some through others. `scripts` has each by its path."""
    known = {}
    for path in scripts:
        known.setdefault(path.name, []).append(path)
        if path.suffix == ".py":
            known.setdefault(path.stem, []).append(path)
    texts, seen, todo = list(workflows), set(), list(workflows)
    while todo:
        text = todo.pop()
        # A Python script counts if it is run or imported. Its bare name is often a function's, too.
        for word in {*re.findall(r"[\w-]+\.(?:py|sh)\b", text), *re.findall(r"^\s*(?:import|from)\s+(\w+)", text, re.M)}:
            for path in known.get(word, []):
                if path not in seen:
                    seen.add(path)
                    texts.append(scripts[path])
                    todo.append(scripts[path])
    return texts


def unchecked(sources, scripts, catalogs):
    """The modules that nothing compiles. `sources` has the text of each."""
    words, starts = set(), FORMATS
    for text in scripts:
        found, open_ = named(text)
        words.update(found)
        starts += open_
    for catalog in catalogs:
        for entry in catalog.values():
            words |= {*entry.get("modules", {}), *filter(None, [entry.get("cases")])}
    todo = [name for name in sources if name in words or name.startswith(starts)]
    seen = set(todo)
    while todo:
        for name in re.findall(r"^(?:public |meta )*import\s+(?:all\s+)?(\w+)", sources[todo.pop()], re.M):
            if name in sources and name not in seen:
                seen.add(name)
                todo.append(name)
    return sorted(set(sources) - seen)


def plain_modules(scripts):
    """What check-reference-modules.py compiles, if CI runs it."""
    path = ROOT / "scripts/check-reference-modules.py"
    if path.read_text() not in scripts:
        return []
    spec = importlib.util.spec_from_file_location("reference_modules", path)
    script = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(script)
    return script.plain_modules()[0]


def git(*args):
    # A checkout without origin/main falls back to HEAD. A failed file
    # listing must never look like an empty set of changed modules.
    optional = args[0] == "merge-base"
    return subprocess.run(["git", *args], cwd=ROOT, text=True, stdout=subprocess.PIPE,
                          check=not optional, stderr=subprocess.DEVNULL if optional else None).stdout


def changed():
    """The modules that this checkout adds to origin/main or edits."""
    base = git("merge-base", "HEAD", "origin/main").strip() or "HEAD"
    files = git("diff", "--name-only", base, "--", "verification") + git("ls-files", "-o", "--exclude-standard", "--", "verification")
    return {Path(name).stem for name in files.splitlines()}


def main():
    # The default check reports only changed modules. With no candidates
    # there is no need to build the workspace import graph.
    selected = None if {"--all", "--remove"}.intersection(sys.argv[1:]) else changed()
    if selected == set():
        return 0
    files = git("ls-files", "-co", "--exclude-standard", "--", "verification", "scripts", ".github/workflows").splitlines()
    paths = [path for path in map(ROOT.joinpath, files) if path.exists()]
    sources = {path.stem: path.read_text() for path in paths if path.suffix == ".lean" and ROOT / "verification" in path.parents}
    scripts = {path: path.read_text() for path in paths if path != Path(__file__).resolve() and (
        path.suffix == ".sh" or path.suffix == ".py" and path.parent in {ROOT / "scripts", ROOT / "verification"})}
    scripts = reached([path.read_text() for path in paths if path.suffix == ".yml"], scripts)
    catalogs = [tomllib.loads(path.read_text()) for path in paths if path.match("scripts/crates-aeneas*.toml")]
    catalogs.append({"plain": {"modules": plain_modules(scripts)}})
    now, lines = set(unchecked(sources, scripts, catalogs)), LISTED.read_text().splitlines()
    listed = {line for line in lines if line and not line.startswith("#")}
    if "--remove" in sys.argv[1:]:
        LISTED.write_text("".join(f"{line}\n" for line in lines if line not in listed or line in now))
        return 0
    new, old = now - listed, listed - now
    if selected is not None:
        new &= selected
    elif old:
        print(f"Compiled now, or gone: {', '.join(sorted(old))}. scripts/check-proof-modules.py --remove takes them out of {LISTED.name}.")
    for name in sorted(new):
        print(f"No job compiles {name}.lean. List it in a catalog, or in the script that checks its code.")
    return bool(new)


if __name__ == "__main__":
    sys.exit(main())
