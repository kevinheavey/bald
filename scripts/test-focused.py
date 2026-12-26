#!/usr/bin/env python3
"""Run focused bald integration tests with a single ci-test dependency check."""

import argparse
import json
import os
from pathlib import Path
import re
import shlex
import sys

SCRIPT = Path(__file__).resolve()
# A more specific Cargo runner (e.g. one for a target triple) can win over
# cfg(all()). In that case libtest must reject the invocation, not run all tests.
MARKER = "--bald-focused-filters"


def dispatch(executable, marker, selections, *shared):
    # Use only the executable Cargo just supplied. The pinned Cargo names
    # integration binaries TARGET-HASH even with a custom target directory.
    match = re.fullmatch(r"([A-Za-z0-9_]+)-[0-9a-f]{16}(?:\.exe)?", Path(executable).name)
    filters = json.loads(selections)
    if marker != MARKER or not match or match[1] not in filters:
        sys.exit(f"unexpected focused test invocation for {executable}")
    args = [executable, *filters[match[1]], *shared]
    print(f"     Focus {shlex.join(args)}", file=sys.stderr, flush=True)
    os.execv(executable, args)


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     epilog="Append -- followed by shared libtest arguments.")
    parser.add_argument("--no-fail-fast", action="store_true")
    parser.add_argument("tests", nargs="+", metavar="TARGET[=FILTER]")
    split = argv.index("--") if "--" in argv else len(argv)
    options = parser.parse_args(argv[:split])
    shared = argv[split + 1:]
    filters = {}
    command = ["cargo", "test", "--locked", "--profile", "ci-test", "-p", "bald"]
    if options.no_fail_fast:
        command.append("--no-fail-fast")
    for spec in options.tests:
        target, sep, pattern = spec.partition("=")
        if not re.fullmatch(r"[A-Za-z0-9_]+", target) or target in filters:
            parser.error(f"expected a distinct literal test target, got {target!r}")
        if sep and (not pattern or pattern.startswith("-")):
            parser.error(f"expected a nonempty test name filter for {target}")
        command.extend(["--test", target])
        filters[target] = [pattern] if sep else []

    # Cargo can pass a common filter directly. For different filters let
    # Cargo still handle freshness, runtime environment, ordering and failure.
    common = next(iter(filters.values()))
    if all(args == common for args in filters.values()):
        command.extend(["--", *common, *shared])
    else:
        runner = json.dumps([sys.executable, str(SCRIPT), "--dispatch"], ensure_ascii=False)
        command.extend(["--config", f'target."cfg(all())".runner={runner}',
                        "--", MARKER, json.dumps(filters), *shared])
    os.chdir(SCRIPT.parent.parent)
    os.execvp("cargo", command)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--dispatch"]:
        dispatch(*sys.argv[2:])
    else:
        main(sys.argv[1:])
