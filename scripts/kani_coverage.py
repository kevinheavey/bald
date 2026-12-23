"""Check that a Kani run finished and reached its covers, whatever its exit status.

Kani succeeds when a cover is unreachable, and can print a success summary for
a partial CBMC result. Every harness must finish, check something and satisfy
all its covers. The catalogs add the number of covers for the harnesses they
name, or [satisfied, total] for one with unreachable covers.
"""

import csv
from pathlib import Path
import re
import subprocess
import sys
import tomllib


def valid_count(count):
    if isinstance(count, list):
        return len(count) == 2 and all(type(n) is int for n in count) and 0 <= count[0] < count[1]
    return type(count) is int and count >= 1


def requirements():
    # The mutation runner and the ordinary Kani suite must agree on every
    # composition. The package comes from the proof, which can differ from
    # the production crate being mutated.
    required = tomllib.loads(Path(__file__).with_name("kani-covers.toml").read_text())
    with Path(__file__).with_name("kani-compositions.tsv").open(newline="") as stream:
        for case in csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE):
            crate = Path(case["proof"]).parts[1]
            name = case["harness"]
            targets = required.setdefault(crate, {})
            if any(key.rsplit("::", 1)[-1] == name for key in targets):
                raise ValueError(f"{crate}: duplicate Kani cover requirement {name}")
            targets[name] = int(case["covers"])

    for crate, harnesses in required.items():
        if not isinstance(harnesses, dict) or not harnesses or any(
            not name or not valid_count(count) for name, count in harnesses.items()
        ):
            raise ValueError(f"{crate}: expected positive integer cover counts or [satisfied, total]")
    return required


REQUIRED = requirements()
COMPLETE = re.compile(r"^Complete - (\d+) successfully verified harnesses, 0 failures, (\d+) total\.$", re.MULTILINE)


# CBMC can stop before finishing even when Kani prints a success summary.
INCOMPLETE = re.compile(r"out of memory|memory exhausted|CBMC failed with status|std::bad_alloc|SIGKILL|timed out",
                        re.IGNORECASE)
# Cargo repeats a download that failed.
RETRIED = "warning: spurious network error"


def check_names(names, expected, summaries):
    # Kani summarizes the library and each test target of a package separately.
    if not names or any(done != total for done, total in summaries) or len(set(names)) != len(names) \
            or sum(int(total) for _, total in summaries) != len(names):
        raise ValueError(f"incomplete Kani run ({len(names)} harnesses, summaries {summaries})")
    # The composition catalog names functions without their Rust modules.
    # Require exactly one match, then track the fully qualified name.
    resolved = {}
    for key, count in expected.items():
        matches = [name for name in names if name == key or name.rsplit("::", 1)[-1] == key]
        if len(matches) != 1:
            raise ValueError(f"expected exactly one Kani harness for {key}, saw {matches}")
        resolved[matches[0]] = count
    return resolved


def check_report(lines, expected, *, exact=False):
    # With --jobs, workers can start multiple proofs before any finishes.
    # Kani 0.68 prefixes both the start line and the entire result block
    # with a thread number. A sibling's witnesses must never count here.
    worker = None
    active = {}
    names = []
    summaries = []
    assertions = set()
    covers = {}
    passed = set()
    for line in lines:
        if not line.startswith(RETRIED) and (failure := INCOMPLETE.search(line)):
            raise ValueError(f"incomplete Kani verification: {failure[0]}")
        if match := re.match(r"Thread (\d+): (.*)", line):
            worker, line = match.groups()
        line = line.strip()
        if match := re.fullmatch(r"Checking harness (.+)\.\.\.", line):
            active[worker] = match[1]
            names.append(match[1])
        elif match := COMPLETE.fullmatch(line):
            summaries.append(match.groups())
        elif name := active.get(worker):
            if match := re.match(r"\*\* (\d+) of (\d+) failed\b", line):
                if name in assertions or match[1] != "0" or int(match[2]) == 0:
                    raise ValueError(f"{name}: unexpected assertion report {line}")
                assertions.add(name)
            elif match := re.fullmatch(r"\*\* (\d+) of (\d+) cover properties satisfied(?: \(.*\))?", line):
                if name in covers:
                    raise ValueError(f"{name}: repeated cover summary")
                covers[name] = (int(match[1]), int(match[2]))
            elif line == "VERIFICATION:- SUCCESSFUL":
                passed.add(name)
                del active[worker]

    expected = check_names(names, expected, summaries)
    if exact and len(names) != len(expected):
        raise ValueError(f"unexpected harnesses with --exact: {names}")
    for name in names:
        if name not in passed or name not in assertions:
            raise ValueError(f"{name}: missing successful verification with checked assertions")
        seen = covers.get(name, (0, 0))
        count = expected.get(name, seen[1])
        satisfied, total = count if isinstance(count, list) else (count, count)
        if seen != (satisfied, total):
            raise ValueError(f"{name}: expected {satisfied} of {total} covers, saw {covers.get(name)}")


def verify(command, root, env, expected):
    # Stream serial runs too. Full assertion traces can take several GiB.
    with subprocess.Popen(command, cwd=root, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, text=True) as process:
        def lines():
            for line in process.stdout:
                sys.stdout.write(line)
                yield line

        output = lines()
        try:
            check_report(output, expected, exact="--exact" in command)
        except ValueError as error:
            for _ in output:
                pass  # Keep the complete diagnostics when a check fails early.
            sys.stdout.flush()
            print(f"kani: {error}", file=sys.stderr)
            return 1
        return process.wait()
