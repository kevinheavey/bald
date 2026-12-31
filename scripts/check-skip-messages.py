#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Make every test that skips say so in the one form the skip census reads.

A test that lacks a tool passes without testing anything. The census
(scripts/test-skip-census.py) finds these tests by a printed line that starts
"skipping: ", so in test code this refuses:

* a message that says it skips, or that something is missing, in other words;
* a test that returns early, without a message, when a tool probe fails or an
  environment variable is unset.

A printed line that is not about skipping can be kept with a comment on the
line above it: `// not a skip: reason`.
"""

import re
import sys
from pathlib import Path

from script_support import files_outside_target

LITERAL = r'r?#*"((?:[^"\\]|\\.)*)"'
# The first string literal of a print, of skip_unless!'s reason, or any
# literal that starts as a skip message does (a helper prints it).
PRINT = re.compile(r"\be?print(?:ln)?!\(\s*" + LITERAL, re.S)
SAYS_SKIPPED = re.compile(
    r"(?<!--)(?<!no )\b(?:skip|skips|skipping|skipped|not run|not available|unavailable|not installed|is missing|"
    r"requires|cannot run|not checked)\b",
    re.I,
)
STARTS_AS_SKIP = re.compile(r'"(?:note: )?(?:skip|skipping|skipped|not run)\b:? (?!incompatible|imported|LTO helper)[^"\n]*"', re.I)
# A count of skipped cases in a summary.
TALLY = re.compile(r"\{[^}]*\} (?:\w+ )?skip")
MARKER = "skipping: "
NOT_A_SKIP = re.compile(r"//\s*not a skip: \S")
# These lines compare a tool's own output, or name something else that skips.
COMPARES = re.compile(r"contains\(|starts_with\(|assert|panic!|expect\(|^\s*//")
# Probes that answer without printing why, and the names of tools in variables.
SILENT_PROBE = re.compile(
    r'\benv::var(?:_os)?\("BALD_(?:INTERNAL_TEST|TEST|REFERENCE)_\w+"\)|'
    r'(?<![\w.])(?:available|has|tool_runs|which)\(&?"|(?<!\w)elf_x86_64_host\(\)|"--version"\)\.(?:output|status)\(\)'
)
BARE_RETURN = re.compile(r"(?m)^ *(?:if ([^{};]*?)|let [^;{}=]*? = ([^;{}]*?) else) \{\s*return;?\s*\}")
PRINTS = re.compile(r"skipping: |\bskip(?:::<[^>]*>)?\(|\bhave\(|tools_available\(")


def is_test_code(relative: Path) -> bool:
    parts = relative.parts
    return (
        "tests" in parts
        or relative.name == "tests.rs"
        or (len(parts) > 1 and parts[1].startswith("bald-test-support"))
        or "benches" in parts
    )


def prints_locally(text: str, probe: str) -> bool:
    """Whether this file defines `probe` as a function that explains itself."""
    body = re.search(rf"\bfn {probe}\b[^{{]*\{{(.*?)\n\}}", text, re.S)
    return bool(body and PRINTS.search(body[1]))


def problems(text: str) -> list[tuple[int, str]]:
    lines = text.split("\n")
    found: dict[int, str] = {}

    def line_of(position: int) -> int:
        return text.count("\n", 0, position) + 1

    def excused(line: int) -> bool:
        return any(NOT_A_SKIP.search(lines[index]) for index in (line - 2, line - 1) if index >= 0)

    for message in PRINT.finditer(text) if "print" in text else ():
        line = line_of(message.start())
        text_printed = TALLY.sub("", message[1])
        if SAYS_SKIPPED.search(text_printed) and not text_printed.startswith(MARKER) and not excused(line):
            found[line] = f'start the message with "{MARKER}": {" ".join(message[1].split())[:100]}'
    for line, content in enumerate(lines, 1):
        if '"' not in content:
            continue
        literal = STARTS_AS_SKIP.search(content)
        if literal and not literal[0].startswith(f'"{MARKER}') and not COMPARES.search(content) and not excused(line):
            found.setdefault(line, f"start the message with \"{MARKER}\": {literal[0][:100]}")
    for early in BARE_RETURN.finditer(text) if "return" in text else ():
        condition = early[1] or early[2]
        line = line_of(early.start())
        if not SILENT_PROBE.search(condition) or PRINTS.search(condition) or excused(line):
            continue
        if any(prints_locally(text, probe) for probe in re.findall(r"(?<![:\w.])(\w+)\(", condition)):
            continue
        found.setdefault(line, f'print "{MARKER}..." before returning: {" ".join(condition.split())[:100]}')
    return sorted(found.items())


def main(root: Path) -> int:
    found = 0
    for source in files_outside_target(root / "crates", "*.rs"):
        relative = source.relative_to(root)
        if not is_test_code(relative):
            continue
        for line, problem in problems(source.read_text("utf-8")):
            print(f"{relative}:{line}: {problem}")
            found += 1
    if found:
        print(f"skip-messages: {found} skips the census cannot see; see scripts/check-skip-messages.py")
        return 1
    print("skip-messages: OK")
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(__file__).resolve().parent.parent))
