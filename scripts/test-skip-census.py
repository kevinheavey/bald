#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
# /// script
# requires-python = ">=3.13"
# dependencies = []
# ///
"""Count the tests that skip-passed in a cargo nextest run.

A test that lacks a tool prints "skipping: ..." and passes. Nextest captures
each test's output; its JUnit report keeps passing tests' output too
(`store-success-output` in .config/nextest.toml), and this lists the skips
from it, most common first. With --fail-on-skip, any skip is an error: CI
steps that exist to run tests with their tools installed use it.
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


def skips(report: Path, match: re.Pattern[str], allow: re.Pattern[str] | None) -> tuple[Counter[str], list[str]]:
    messages: Counter[str] = Counter()
    tests = []
    for case in ET.parse(report).iter("testcase"):
        found = False
        # Only the final attempt's output: a retried test's earlier attempts
        # are nested inside <flakyFailure> and similar elements.
        for stream in ("system-out", "system-err"):
            for element in case.findall(stream):
                for line in (element.text or "").splitlines():
                    found_at = match.search(line)
                    if found_at and not (allow and allow.search(line)):
                        messages[line[found_at.start():]] += 1
                        found = True
        if found:
            tests.append(f"{case.get('classname')} {case.get('name')}")
    return messages, tests


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", nargs="?", type=Path,
                        help="JUnit report (default: the NEXTEST_PROFILE profile's in the target directory)")
    parser.add_argument("--not-before", type=float, metavar="EPOCH",
                        help="ignore a report written before this time: an earlier run's")
    parser.add_argument("--match", type=re.compile, default=re.compile("skipping:"),
                        help="regular expression for a skip message (default: skipping:)")
    parser.add_argument("--allow", type=re.compile, help="regular expression for skips that are expected here")
    parser.add_argument("--fail-on-skip", action="store_true", help="fail if any test skip-passed")
    args = parser.parse_args()
    report = args.report or default_report(os.environ.get("NEXTEST_PROFILE") or "default")
    if not report.is_file() or (args.not_before and report.stat().st_mtime < args.not_before):
        print(f"no JUnit report at {report}: the tests did not run", file=sys.stderr)
        return 1
    messages, tests = skips(report, args.match, args.allow)
    print(f"test bodies that skip-passed: {len(tests)}")
    for message, count in messages.most_common():
        print(f"  {count:6} {message}")
    if args.fail_on_skip and tests:
        print("Required tests skip-passed:", file=sys.stderr)
        for test in tests:
            print(f"  {test}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
