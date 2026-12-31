#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Make every ignored test and every fuzzer name what runs it.

`cargo test` leaves out `#[ignore]` tests, and a fuzzer is only ever started by
name, so either can sit in the tree for months with nothing running it.
scripts/expectations/test-runners.tsv lists them: a kind, a name, and the
workflow or script that runs it, or `manual:` with the reason nothing does.

* `ignored CRATE/TARGET`: a crate's test target (`lib` for unit tests) with
  ignored tests. Its runner must contain the target's name and "ignored".
* `fuzzer NAME`: scripts/fuzz-*.py and the fuzz-* examples of
  bald-test-support-fuzz. Its runner must contain the name.

This refuses unlisted ones, rows for what no longer exists, and rows whose
runner does not mention what it should run.
"""

import re
import sys
from pathlib import Path

from script_support import files_outside_target

IGNORED = re.compile(r"^\s*#\[(?:ignore\b|cfg_attr\((?!miri\b)[^\]]*\bignore\b)|^\s*#\[\$?\w+.*\] ?#\[ignore\b", re.M)


def ignored_targets(root: Path) -> set[str]:
    found = set()
    for source in files_outside_target(root / "crates", "*.rs"):
        text = source.read_text("utf-8")
        if "ignore" in text and IGNORED.search(text):
            parts = source.relative_to(root / "crates").parts
            target = Path(parts[2]).stem if parts[1] in ("tests", "examples") else "lib"
            found.add(f"{parts[0]}/{target}")
    return found


def fuzzers(root: Path) -> set[str]:
    examples = root / "crates" / "bald-test-support-fuzz" / "examples"
    paths = [*(root / "scripts").glob("fuzz-*.py"), *examples.glob("fuzz-*.rs"), *examples.glob("fuzz-*/main.rs")]
    return {(path.parent if path.name == "main.rs" else path).stem for path in paths}


def runner_problem(root: Path, kind: str, name: str, runner: str) -> str | None:
    if runner.startswith("manual:"):
        return None if runner.removeprefix("manual:").strip() else "gives no reason"
    path = root / runner
    if not path.is_file():
        return f"names {runner}, which does not exist"
    # A name in a comment runs nothing.
    text = "\n".join(line for line in path.read_text("utf-8").split("\n") if not line.lstrip().startswith("#"))
    word = name.rsplit("/", 1)[-1]
    if word != "lib" and not re.search(rf"(?<![\w-]){re.escape(word)}(?![\w-])", text):
        return f"names {runner}, which does not mention {word}"
    if kind == "ignored" and "ignored" not in text:
        return f"names {runner}, which runs no ignored tests"
    return None


def problems(root: Path, table: Path) -> list[str]:
    wanted = {("ignored", name) for name in ignored_targets(root)} | {("fuzzer", name) for name in fuzzers(root)}
    found = []
    listed = set()
    for number, line in enumerate(table.read_text("utf-8").splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        fields = line.split("\t")
        if len(fields) != 3:
            found.append(f"{table.name}:{number}: expected kind, name and runner")
            continue
        kind, name, runner = fields
        if (kind, name) not in wanted:
            found.append(f"{table.name}:{number}: there is no {kind} {name}")
        elif problem := runner_problem(root, kind, name, runner):
            found.append(f"{table.name}:{number}: {kind} {name} {problem}")
        listed.add((kind, name))
    found.extend(f"{kind} {name}: nothing runs it; add it to a workflow or script and to {table.name}"
                 for kind, name in sorted(wanted - listed))
    return found


def main(root: Path) -> int:
    found = problems(root, root / "scripts" / "expectations" / "test-runners.tsv")
    for problem in found:
        print(problem)
    print("test-runners: " + (f"{len(found)} problems; see scripts/check-test-runners.py" if found else "OK"))
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main(Path(__file__).resolve().parent.parent))
