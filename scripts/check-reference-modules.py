#!/usr/bin/env python3
"""Compile the Lean modules of verification/ that need nothing translated from Rust.

    scripts/check-reference-modules.py
    scripts/check-reference-modules.py --affected CliDriverReplay IndexedList

Publishers with a complete list of affected standalone module names can check just those
modules, their transitive standalone dependents and all prerequisites of that set. Use
the full default for uncertain impact, deletions or changes to shared tooling.

Compiled modules are kept by content in BALD_LEAN_MODULES (default ~/.cache/bald-lean-modules, 1.3 GB), so a run
after a small change takes about a minute. The first takes 10 to 15. This finds a commit that breaks a module of
another stream, which the suites of its own stream may not compile. The proofs about translated crates, in
verification/aeneas/, are not part of it.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
VERIFICATION = ROOT / "verification"
# It reads compiler output, which check-relr-proof.sh makes for it.
NEEDS_OUTPUT = {"RelrValidateText"}
COMMENT = re.compile(r"/-|--")
NESTING = re.compile(r"/-|-/")


def header_lines(path):
    """Read only the Lean header. In particular, don't lex strings or prose in the body."""
    depth = 0
    with path.open(encoding="utf-8") as source:
        for line in source:
            # In block comments only the two nesting delimiters matter, even after --.
            code = ""
            pos = 0
            while True:
                marker = (NESTING if depth else COMMENT).search(line, pos)
                if not marker:
                    if not depth:
                        code += line[pos:]
                    break
                if not depth:
                    code += line[pos:marker.start()] + " "
                    if marker[0] == "--":
                        break
                depth += 1 if marker[0] == "/-" else -1
                pos = marker.end()
            code = code.rstrip()
            if not code or code.strip() in ("module", "prelude"):
                continue
            # A command ends the header. Keep split modifiers and same-line
            # directives visible so targeting rejects ambiguous imports.
            if not re.match(r"\s*(?:(?:public|private|meta)\b\s*)*(?:import\b|module\b|prelude\b|$)", code):
                return
            yield code, line.rstrip("\n")
    if depth:
        raise ValueError(f"unterminated header comment in {path.stem}")


def plain_modules(affected=None):
    """The modules that import only each other and what comes with Lean."""
    imports = {}
    unsupported = set()
    for path in VERIFICATION.glob("*.lean"):
        used = imports[path.stem] = set()
        for line, raw in header_lines(path):
            if affected is None:
                if match := re.match(r"(?:public )?import (?:all )?(\S+)", line):
                    used.add(match[1])
                continue
            # Check the original spelling too: stripping a block comment
            # must not invent a line that compile-lean.py would recognize.
            match = re.fullmatch(r"(?:public )?import (?:all )?(\w+(?:\.\w+)*)", line)
            if match and match[1] != "all":
                used.add(match[1])
                if re.fullmatch(r"import \w+(?:\.\w+)*[ \t]*(?:--.*)?", raw):
                    continue
            unsupported.add(path.stem)
    left_out = NEEDS_OUTPUT | {name for name, used in imports.items()
                               if any(m not in imports and m.split(".")[0] not in ("Init", "Lean", "Std") for m in used)}
    while more := {name for name, used in imports.items() if name not in left_out and used & left_out}:
        left_out |= more
    modules = imports.keys() - left_out
    if affected is not None:
        if not affected:
            raise ValueError("expected affected module names")
        for name in affected:
            if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", name):
                raise ValueError(f"expected a standalone module name: {name}")
            if name not in imports:
                raise ValueError(f"unknown module: {name}")
            if name not in modules:
                raise ValueError(f"unsupported module: {name}")
        if unsupported - left_out:
            raise ValueError("unsupported imports in " + ", ".join(sorted(unsupported - left_out)))
        modules = targeted_modules(affected, {name: imports[name] & modules for name in modules})
    return sorted(modules), sorted(left_out)


def targeted_modules(affected, imports):
    users = {name: set() for name in imports}
    for name, deps in imports.items():
        for dep in deps:
            users[dep].add(name)
    # Finish the reverse walk first. Siblings sharing an unchanged
    # prerequisite do not depend on the affected module.
    return closure(closure(affected, users), imports)


def closure(roots, edges):
    found = set(roots)
    pending = list(found)
    while pending:
        for name in edges[pending.pop()]:
            if name not in found:
                found.add(name)
                pending.append(name)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
                                     allow_abbrev=False)
    parser.add_argument("--affected", nargs="+", action="extend", metavar="MODULE",
                        help="check affected standalone modules, dependents and imports only")
    args = parser.parse_args()
    try:
        modules, left_out = plain_modules(args.affected)
    except ValueError as error:
        parser.error(str(error))
    if args.affected:
        print("reference-modules: targeted", ", ".join(modules), flush=True)
    print("reference-modules: left out", ", ".join(left_out), flush=True)
    kept = Path(os.environ.get("BALD_LEAN_MODULES") or Path.home() / ".cache/bald-lean-modules")
    kept.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as out:
        env = {**os.environ, "BALD_LEAN_MODULES": str(kept), "LEAN_PATH": out}
        run = subprocess.run([sys.executable, ROOT / "scripts/compile-lean.py", "--deps", "--", *modules],
                             cwd=VERIFICATION, env=env)
    if run.returncode:
        sys.exit("reference-modules: a module does not compile")
    print(f"reference-modules: OK ({len(modules)} modules)")


if __name__ == "__main__":
    main()
