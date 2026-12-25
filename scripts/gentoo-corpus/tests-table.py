#!/usr/bin/env python3
# /// script
# requires-python = ">=3.11"
# dependencies = ["pyarrow"]
# ///
"""Write the part 2 test-suite outcomes (run-tests.py results) as one parquet table.

One row per sampled package: the verdict, and for each arm (reference linker,
Bald) the build and test exit statuses, the parsed pass/fail/skip counts and
the number of links. `--bald-commit` names the Bald build used, and
`--rerun-commit DIR` the build used for packages whose earlier results were
moved to DIR (the reruns). `--run` labels the rows (the `run` column), and
`--append` adds the rows of earlier runs' tables, keeping each run's sample
description in the schema metadata (`runs`, JSON).

The *_coverage columns characterize the first test phase. A named result,
a reported run, a compile check, a log showing only skips, an empty phase, an
unverified phase exit and a phase that never ran are separate. A missing
column in an older appended table stays null. These fields do not change
the original verdict, exits, failure lists or harness counts.
"""

import argparse
import json
import re
import sys
from pathlib import Path

import pyarrow as pa
import pyarrow.parquet as pq


sys.path.insert(0, str(Path(__file__).resolve().parent))
import suite_reports as sr  # noqa: E402


# test-one.sh retains the tail of the log. A zero exit or a "same" verdict
# alone does not establish that the package ran any tests.
LOG_LIMIT = sr.LIMIT
ANSI = sr.ANSI
EMPTY = (
    (b">>> Test phase [disabled because of RESTRICT=test]", "restricted"),
    (b"No tests found. Skipping.", "no target"),
    (b"No tests were found!", "CTest"),
    (b"All 0 tests passed", "Automake"),
    (b"Sourced 0 Test Files.", "Tcl"),
    (b"Unit tests go here. None currently.", "placeholder"),
    (b"No tests defined.", "Meson"),
    (b"No suitable tests defined.", "Meson"),
    (b"No tests defined for ", "Perl extension"),
    (b"There were no tests to run.", "empty suite"),
    (b"pkg.ml: No tests to run.", "empty suite"),
    (b"Package has no test suites.", "Cabal"),
    (b"Sorry, no batch tests available.", "no batch tests"),
    (b"There are no batch-tests for this program", "no batch tests"),
    (b"This interactive program has no automated tests", "no batch tests"),
    (b"There is no validation suite for this package.", "no target"),
    (b'"clitest" not found, test target disabled', "disabled target"),
    (b"Skipping tests due to DIST_TEST=skip", "Perl distribution disabled"),
    (b"make: Nothing to be done for 'check'.", "empty make target"),
    (b"make: Nothing to be done for 'test'.", "empty make target"),
)
# Check for other harnesses that did run. Some extension modules report
# no tests immediately before a full Perl harness run, for example.
ACTIVITY = re.compile(
    rb"^[ \t]{0,80}(?:"
    rb"\[ *(?:OK|PASS|RUN) *\] +\S|\[ *(?:PASSED|FAILED) *\] +[1-9]\d* +tests?\b|ok [0-9]|PASS: |[1-9]\d* */ *\d+ (?![^\r\n]*\bSKIP\b)\w|"
    rb"[^0-9=\r\n]{0,90}\b[1-9]\d* +(?:tests? +(?:passed|from)|passed\b)|"
    rb"test result: ok\. [1-9]|# PASS: *[1-9]|Ran [1-9]\d* tests|"
    rb"Test +\#\d+|\d+% tests passed|\[=+\] Running [1-9]\d* tests|"
    rb"All tests successful\.|Files=\d+,\s*Tests=[1-9]|Result: PASS|"
    rb"[1-9]\d* of [1-9]\d* test suites? \(|--- PASS: |"
    rb"ok[ \t]+\S+[ \t]+(?:[0-9.]+s|\(cached\))[ \t]*$|"
    rb"(?:Total passed|Tests passed|Tests run) *: *[1-9]|"
    rb"[1-9]\d* (?:examples?,|runs?,|assertions?,|tests?,)|"
    rb"Finished with [1-9]\d* successful tests|\S+[ \t]+Total[ \t]+[1-9][0-9]*[ \t]+Passed|"
    rb"Tests completed successfully\.|All tests are succeeded\.|OK - ALL TESTS SUCCESSFULLY PASSED|"
    rb"TEST: Testing complete|#I +No errors detected while testing|"
    rb"(?:\\o/ )?All tests? (?:pass(?:ed)?\b|completed successfully)|"
    rb"Regression tests succeeded\.|Total test files: run=[1-9]|"
    rb"Completed: All [1-9]\d* tests were successful|"
    rb"\[doctest\] (?:assertions|test cases): *[1-9]|"
    rb"Ran: [1-9]\d* tests? in:|success \(ran [1-9]\d* tests?\)|"
    rb"Running cxxtest tests \([1-9]|Executed: +[1-9]\d* Tests?|"
    rb"Passed +: [1-9]\d* \(|100%: Checks: [1-9]|"
    rb"\w+_Case +OK$|OK \([1-9]\d*\)$|"
    rb"Test (?:case|suite) .{1,160} has passed with:|"
    rb"(?:_ +PASS +[1-9]|PASS [^\s]+ / test_|# of expected passes[ \t]+[1-9])|"
    rb"\S+::test\S+: OK|Test passed successfully|"
    rb"\[GHDL - test\] SUCCESSFUL|^TEST +(?:api|fate|seek|filter)-\S+|"
    rb"\* /var/tmp/portage/\S+/(?:test[-_]\S+|\S+[-_]tests?)(?:$| )|"
    rb"(?:\{ *)?\"status\": *\"pass\", *\"test_file\":|"
    rb"[1-9]\d* (?:successful test scripts,|tests? (?:were|was) successful)|"
    rb"Ok\. [1-9]\d* tests? ran,|>>>+ [0-9:]+ Finished test\d+|"
    rb"Summary:\n[ \t]*succeeded: *[1-9]\d*\n[ \t]*failed: *\d+\n[ \t]*skipped: *\d+|"
    rb"\.{2,8192} +[1-9]\d*/[1-9]\d* tests passed, \d+ skipped, \d+ failed|"
    rb"\[build CUT\] [\w.-]+\n[^\n]{0,2048}/cppunittester +\S|"
    rb"Tests done\. Tests: [1-9]|attempted *= *[1-9]\d*\n[ \t]*failed *= *\d+|"
    rb"Testing [^\n]{1,140}: (?:Starting test, [1-9]|TEST COMPLETE,)|"
    rb"Testing [^\n]{1,140}\n[ \t]*passed$|^===Serial tests in \S+ ended |"
    rb"(?:\S+ +=> +Passed|\S+\t+Passed)$|Passed +[1-9]\d* +[1-9]\d*[ \t]*$|"
    rb"\S+ PASSED THE [^\n]{1,60}TESTS \( *[1-9]|"
    rb"\[[1-9]\d*\| *\d+\| *\d+\| *\d+\] 100% |"
    rb"\S+ ran [1-9]\d* tests? in |"
    rb"Tests passed OK|\S+ +test +\d+: .*\bok$|FREI0R-RESULT )",
    re.MULTILINE | re.IGNORECASE,
)
CARGO_EMPTY = re.compile(rb"^test result: ok\. 0 passed; 0 failed; 0 ignored;", re.MULTILINE)
COMPILE_CHECK = re.compile(
    rb"^ *\* Compile testing [^\r\n]+\r?\n[ \t]*\[ ok \][ \t]*$", re.MULTILINE,
)
AUTOMAKE_TOTAL = re.compile(rb"^# TOTAL: *[1-9]\d*[ \t]*$", re.MULTILINE)
AUTOMAKE_EMPTY = re.compile(rb"^# TOTAL: *0[ \t]*$", re.MULTILINE)


def evidence(result: dict, log: Path) -> tuple[str, str | None]:
    """Describe the first test phase separately from its exit and verdict."""
    counts = result.get("counts") or {}
    if result.get("test_exit") is None:
        return "not-run", None
    ctest = result.get("ctest") or {}
    if (ctest.get("standalone") and ctest.get("not_run") and not ctest["passed"]
            and ctest["failed"] == ctest["not_run"] and not result.get("reports")):
        return "phase-only", "CTest did not start any test"
    if counts.get("pass") or counts.get("fail"):
        return "named", None
    raw = sr.tail(log)
    text = sr.normalized(raw)
    if result.get("reports"):
        return "reported", None
    if counts.get("skip") and (result.get("ctest") or {}).get("standalone"):
        return "skipped-only", None
    if ACTIVITY.search(text) or (not counts.get("skip") and AUTOMAKE_TOTAL.search(text)):
        return "reported", None
    if result["test_exit"] != 0 or len(raw) >= LOG_LIMIT:
        return "phase-only", None
    if counts.get("skip"):
        return "skipped-only", None
    reason = next((name for token, name in EMPTY if token in text), None)
    if not reason and AUTOMAKE_EMPTY.search(text):
        reason = "Automake"
    if not reason and b"running 0 tests" in text and CARGO_EMPTY.search(text):
        reason = "Cargo"
    # Gentoo's Perl eclass can compile-check the module even when
    # the distribution test harness is disabled or found no tests.
    if COMPILE_CHECK.search(text):
        return "compile-check", reason
    return ("empty", reason) if reason else ("phase-only", None)


def arm(row: dict, prefix: str, result, log: Path) -> None:
    result = result if isinstance(result, dict) else {}
    # Preserve the phase exit and the existing per-case counts even when the
    # package has its own, possibly contradictory, test runner.
    reports = result.get("reports")
    if result.get("test_exit") is None:
        reports = []
    elif reports is None:
        reports = sr.reports(row.get("package", ""), sr.normalized(sr.tail(log)))
    result = {**result, "reports": reports}
    ctest = result.get("ctest") or {}
    # Use a sibling column so older CTest structs still append unchanged.
    row[f"{prefix}_ctest_not_run"] = ctest.get("not_run")
    row[f"{prefix}_ctest"] = {k: v for k, v in ctest.items() if k != "not_run"} or None
    row[f"{prefix}_harness_reports"] = json.dumps(reports, sort_keys=True) if reports else None
    adverse = sr.adverse(reports) or (result.get("counts") or {}).get("fail", 0)
    row[f"{prefix}_failure_despite_zero"] = bool(adverse and result.get("test_exit") == 0)
    row[f"{prefix}_coverage"], row[f"{prefix}_empty_reason"] = evidence(result, log)
    counts = result.get("counts") or {}
    row[f"{prefix}_build_exit"] = result.get("build_exit")
    row[f"{prefix}_test_exit"] = result.get("test_exit")
    row[f"{prefix}_links"] = result.get("links")
    for key in ("nspawn_exit", "retest_exit", "retest_nspawn_exit"):
        row[f"{prefix}_{key}"] = result.get(key)
    for detail in ("retest_counts", "retest_reports"):
        row[f"{prefix}_{detail}"] = json.dumps(result[detail], sort_keys=True) if detail in result else None
    row[f"{prefix}_seconds"] = result.get("seconds")
    for key in ("pass", "fail", "skip"):
        row[f"{prefix}_{key}"] = counts.get(key) if counts else None


def as_table(rows: list[dict]) -> pa.Table:
    """Keep the schema stable for all-skip runs and older table appends."""
    types = {
        "reference_failure_despite_zero": pa.bool_(), "bald_failure_despite_zero": pa.bool_(),
        "reports_differ": pa.bool_(),
    }
    for key in ("fail_both", "fail_reference_only", "fail_bald_only"):
        types[key] = pa.list_(pa.string())
    counts = pa.struct([(key, pa.int64()) for key in ("passed", "failed", "skipped", "disabled", "scheduled")]
                       + [("standalone", pa.bool_())])
    for arm_name in ("reference", "bald"):
        types[arm_name + "_ctest"] = counts
        types[arm_name + "_seconds"] = pa.float64()
        for key in ("build_exit", "test_exit", "retest_exit", "nspawn_exit", "retest_nspawn_exit",
                    "links", "pass", "fail", "skip", "ctest_not_run"):
            types[f"{arm_name}_{key}"] = pa.int64()
    schema = pa.schema([(key, types.get(key, pa.string())) for key in rows[0]])
    return pa.Table.from_pylist(rows, schema=schema)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("results", type=Path, help="run-tests.py --results directory")
    ap.add_argument("out", type=Path)
    ap.add_argument("--bald-commit", required=True)
    ap.add_argument("--rerun", type=Path, help="directory holding superseded results")
    ap.add_argument("--rerun-commit")
    ap.add_argument("--run", required=True, help="label of this run, e.g. sample-2026-12-16")
    ap.add_argument("--selection", default="", help="how this run's packages were chosen")
    ap.add_argument("--append", type=Path, action="append", default=[], help="earlier runs' tables to include")
    args = ap.parse_args()

    reruns = {p.name for p in args.rerun.iterdir()} if args.rerun else set()
    sample = {json.loads(line)["cp"]: json.loads(line)
              for line in (args.results / "sample.jsonl").read_text().splitlines()}
    rows = []
    for cp, meta in sorted(sample.items()):
        name = cp.replace("/", "__")
        r = json.loads((args.results / "pkgs" / name / "result.json").read_text())
        row = {
            "run": args.run,
            "package": cp,
            "cpv": r["cpv"],
            "build_system": r["build_system"],
            "stratum": meta["stratum"],
            "test_selection": meta.get("test_selection"),
            "test_transitions": (json.dumps(r["test_transitions"], sort_keys=True)
                                 if "test_transitions" in r else None),
            "reports_differ": r.get("reports_differ"),
            # Set for a package retried from an earlier run's skip.
            "rerun_of": meta.get("rerun_of"),
            "reference_mode": r["mode"],
            "status": r["status"],
            "reason": r.get("reason"),
            "bald_commit": args.rerun_commit if name in reruns else args.bald_commit,
        }
        rec = args.results / "pkgs" / name
        arm(row, "reference", r.get("ref"), rec / "ref/test.log")
        arm(row, "bald", r.get("bald"), rec / "bald/test.log")
        row["fail_both"] = list(r.get("both_fail") or [])
        row["fail_reference_only"] = list(r.get("ref_only_fail") or [])
        row["fail_bald_only"] = list(r.get("confirmed") or [])
        rows.append(row)
    first = next(iter(sample.values()))
    runs = {args.run: {"seed": first.get("seed"), "pool": first.get("pool"), "selection": args.selection}}
    tables = []
    for path in args.append:
        old = pq.read_table(path)
        meta = old.schema.metadata or {}
        if b"runs" in meta:
            runs = {**json.loads(meta[b"runs"]), **runs}
        else:  # the first table, before runs had labels
            label = "sample-2026-12-16"
            runs = {label: {"seed": int(meta[b"seed"]), "pool": int(meta[b"pool"]),
                            "selection": "stratified by build system and link count"}, **runs}
            old = old.add_column(0, "run", pa.array([label] * old.num_rows))
        tables.append(old.replace_schema_metadata(None))
    tables.append(as_table(rows))
    table = pa.concat_tables(tables, promote_options="default")
    table = table.replace_schema_metadata({"runs": json.dumps(runs)})
    pq.write_table(table, args.out, compression="zstd")
    print(f"{len(rows)} rows -> {args.out}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
