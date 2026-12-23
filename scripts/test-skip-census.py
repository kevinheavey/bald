#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = []
# ///
"""Count the tests that skip-passed in a cargo nextest run.

A test that lacks a tool prints "skipping: ..." and passes
(scripts/check-skip-messages.py holds test code to that form; other forms of
the word at the start of a line count too). Nextest captures each test's
output; its JUnit report keeps passing tests' output too
(`store-success-output` in .config/nextest.toml), and this lists the skips
from it, most common first.

With --fail-on-skip, any skip is an error: CI steps that exist to run tests
with their tools installed use it. With --allowlist FILE, a skip is an error
unless a line of FILE, a regular expression, matches its whole message from
the marker on: CI jobs name what their hosts cannot run that way, so a test
that starts skipping there fails the job. With --log, the report is the plain
output of a script instead of a JUnit file.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path


def default_report(profile: str) -> Path:
    metadata = subprocess.check_output(["cargo", "metadata", "--no-deps", "--format-version", "1", "--locked"])
    return Path(json.loads(metadata)["target_directory"]) / "nextest" / profile / "junit.xml"


# The marker, or a line that starts by saying something was skipped. A
# linker's own "skipping incompatible libfoo.so" is about its inputs.
SKIP = re.compile(r"skipping:|^\s*(?:note: )?(?:skip|skipping|skipped)\b(?! incompatible)", re.I)


def read_allowlist(path: Path) -> list[re.Pattern[str]]:
    lines = (line.strip() for line in path.read_text("utf-8").splitlines())
    return [re.compile(line) for line in lines if line and not line.startswith("#")]


def skip_message(line: str, match: re.Pattern[str]) -> str | None:
    found = match.search(line)
    return line[found.start():].strip() if found else None


def skips(report: Path, match: re.Pattern[str], allow: re.Pattern[str] | None) -> tuple[Counter[str], dict[str, list[str]]]:
    """How often each message was printed, and the messages of each test that printed one."""
    messages: Counter[str] = Counter()
    tests: dict[str, list[str]] = {}
    ran = 0
    for case in ET.parse(report).iter("testcase"):
        ran += 1
        # Only the final attempt's output: a retried test's earlier attempts
        # are nested inside <flakyFailure> and similar elements.
        for stream in ("system-out", "system-err"):
            for element in case.findall(stream):
                for line in (element.text or "").splitlines():
                    message = skip_message(line, match)
                    if message is not None and not (allow and allow.search(line)):
                        messages[message] += 1
                        tests.setdefault(f"{case.get('classname')} {case.get('name')}", []).append(message)
    if not ran:
        raise SystemExit(f"{report} lists no tests")
    return messages, tests


def log_skips(log: Path, match: re.Pattern[str], allow: re.Pattern[str] | None) -> tuple[Counter[str], dict[str, list[str]]]:
    lines = log.read_text("utf-8", errors="replace").splitlines()
    messages = [message for line in lines if not (allow and allow.search(line))
                if (message := skip_message(line, match)) is not None]
    return Counter(messages), {str(log): messages} if messages else {}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", nargs="?", type=Path,
                        help="JUnit report (default: the NEXTEST_PROFILE profile's in the target directory)")
    parser.add_argument("--not-before", type=float, metavar="EPOCH",
                        help="ignore a report written before this time: an earlier run's")
    parser.add_argument("--log", action="store_true", help="the report is a script's plain output")
    parser.add_argument("--match", type=re.compile, default=SKIP,
                        help="regular expression for a skip message (default: the marker skipping:, or a line that "
                        "starts with a form of skip)")
    parser.add_argument("--allow", type=re.compile, help="regular expression for skips that are expected here")
    parser.add_argument("--allowlist", type=Path, metavar="FILE",
                        help="fail on a skip whose message no line of FILE matches")
    parser.add_argument("--fail-on-skip", action="store_true", help="fail if any test skip-passed")
    args = parser.parse_args()
    if args.log and not args.report:
        parser.error("--log needs a report")
    allowed = read_allowlist(args.allowlist) if args.allowlist else []
    report = args.report or default_report(os.environ.get("NEXTEST_PROFILE") or "default")
    if not report.is_file() or (args.not_before and report.stat().st_mtime < args.not_before):
        print(f"no JUnit report at {report}: the tests did not run", file=sys.stderr)
        return 1
    messages, tests = (log_skips if args.log else skips)(report, args.match, args.allow)
    print(f"test bodies that skip-passed: {len(tests)}")
    for message, count in messages.most_common():
        print(f"  {count:6} {message}")
    if args.fail_on_skip and tests:
        print("Required tests skip-passed:", file=sys.stderr)
        for test in tests:
            print(f"  {test}", file=sys.stderr)
        return 1
    if args.allowlist:
        unexpected = [(test, message) for test, printed in tests.items() for message in printed
                      if not any(pattern.fullmatch(message) for pattern in allowed)]
        if unexpected:
            print(f"Skips not listed in {args.allowlist}:", file=sys.stderr)
            for test, message in unexpected:
                print(f"  {test}: {message}", file=sys.stderr)
            print("Install what they need, or list them there with the reason this host cannot run them.", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
