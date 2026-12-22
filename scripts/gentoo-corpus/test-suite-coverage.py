"""Regression cases for evidence attached to tests-table.py, including older tables."""

import json
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile
import unittest

import pyarrow as pa
import pyarrow.parquet as pq

SCRIPT = Path(__file__).with_name("tests-table.py")
TABLE = runpy.run_path(str(SCRIPT))


class TestCoverage(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.root = Path(work.name)
        self.log = self.root / "test.log"

    def classify(self, raw, code=0, counts=None):
        self.log.write_bytes(raw)
        return TABLE["evidence"]({"test_exit": code, "counts": counts}, self.log)

    def test_indented_summaries(self):
        for log in (
            b"   attempted = 2477\n   failed = 0\n",
            b" Passed  90          90    \n Failed  0           0     \n",
            b"Summary:\n\tsucceeded: 62\n\tfailed: 0\n\tskipped: 0\n",
            b"." * 165 + b" 165/165 tests passed, 0 skipped, 0 failed in 8ms.\n",
        ):
            self.assertEqual(self.classify(log), ("reported", None))
        for log in (
            b"   attempted = 0\n   failed = 0\n",
            b" Passed  0          0    \n",
            b"Summary:\n\tsucceeded: 0\n\tfailed: 0\n\tskipped: 2\n",
            b"........ 0/0 tests passed, 0 skipped, 0 failed\n",
        ):
            self.assertEqual(self.classify(log), ("phase-only", None))

    def test_carriage_return_final_update(self):
        log = b" 99% => 184s\x1b[K\r[\x1b[32;1m50644\x1b[0m|    0|    0| 1937] 100% =>| 185s\r\n"
        self.assertEqual(self.classify(log), ("reported", None))
        self.assertEqual(self.classify(b"update\r[0| 0| 0| 15] 100% =>\n"), ("phase-only", None))

    def test_mesons_skips_after_redraw(self):
        log = b"[1/5] waiting\r1/5 polkit:unixuser       SKIP    0.1s\n"
        self.assertEqual(self.classify(log, counts={"skip": 1}), ("skipped-only", None))
        mixed = log + b"[2/5] waiting\r2/5 polkit:other       OK      0.1s\n"
        self.assertEqual(self.classify(mixed), ("reported", None))

    def test_cppunit_launch(self):
        cut = b"[build CUT] sw_globalfilter\n"
        call = b"S=/source && $W/LinkTarget/Executable/cppunittester $W/LinkTarget/CppunitTest/libtest.so\n"
        self.assertEqual(self.classify(cut + call), ("reported", None))
        self.assertEqual(self.classify(cut), ("phase-only", None))
        self.assertEqual(self.classify(b"[build CXX] sw/test.cxx\n" + call), ("phase-only", None))

    def test_empty(self):
        for log, name in [
            (b"No tests were found!", "CTest"),
            (b"No tests defined.", "Meson"),
            (b"\x1b[32mNo tests found. Skipping.\x1b[0m", "no target"),
            (b"Package has no test suites.", "Cabal"),
            (b"# TOTAL:   0\n# SKIP:  0\n", "Automake"),
            (b"running 0 tests\ntest result: ok. 0 passed; 0 failed; 0 ignored;", "Cargo"),
            (b"No tests defined for Example extension.", "Perl extension"),
            (b"Skipping tests due to DIST_TEST=skip", "Perl distribution disabled"),
            (b"make: Nothing to be done for 'check'.", "empty make target"),
            (b">>> Test phase [disabled because of RESTRICT=test]", "restricted"),
        ]:
            with self.subTest(name=name):
                self.assertEqual(self.classify(log), ("empty", name))

    def test_active_subproject_wins(self):
        for log in [
            b"No tests defined for X\nFiles=2, Tests=5, 0 wallclock secs\n",
            b"No tests were found!\n[  PASSED  ] 7 tests.\n",
            b"No tests defined.\nok\texample.org/cmd/safe\t0.003s\n",
            b"running 0 tests\ntest result: ok. 0 passed; 0 failed; 0 ignored;\n"
            b"test result: ok. 1 passed; 0 failed; 0 ignored;\n",
            b"# TOTAL: 0\n# TOTAL: 5\n",
            b"No tests were found!!!\n * /var/tmp/portage/dev-cpp/json11-1/work/build/json11_test\n",
            b"No tests found. Skipping.\n100%: Checks: 137, Failures: 0, Errors: 0\n",
            b"\x1b[?7h\x1b[23F\x1b[J\x1b[?7l\x1b[?7h236 passed 2 skipped out of 238 total\n",
            b"# TOTAL: 0\nTests passed OK\n",
            b"No tests defined.\n1 of 1 test suites (1 of 1 test cases) passed.\n",
        ]:
            with self.subTest(log=log):
                self.assertEqual(self.classify(log), ("reported", None))

    def test_compile_check_is_independent_of_distribution_tests(self):
        check = b" * Compile testing Example 1.0 ...\n\x1b[72C [ ok ]\n"
        disabled = b" * Skipping tests due to DIST_TEST=skip\n"
        self.assertEqual(self.classify(check), ("compile-check", None))
        self.assertEqual(self.classify(check + disabled), ("compile-check", "Perl distribution disabled"))
        self.assertEqual(self.classify(check + b"Files=1, Tests=8\n"), ("reported", None))
        self.assertEqual(self.classify(b" [ ok ]\n" + disabled), ("empty", "Perl distribution disabled"))

    def test_other_harnesses(self):
        for log in [
            b"Total test files: run=523/530 skipped=69",
            b"Ran: 18 tests in: 0.11 seconds.",
            b"All tests passed (150 assertions in 7 test cases)",
            b"\\o/ All tests passed without errors!",
            b"Running cxxtest tests (457 tests)........",
            b"Completed: All 5681 tests were successful.",
            b"[doctest] assertions: 11973 | 11973 passed | 0 failed |",
            b"Regression tests succeeded.",
            b"Passed           : 1068 (94.51%)",
            b"TEST    seek-lavf-flv",
        ]:
            with self.subTest(log=log):
                self.assertEqual(self.classify(log), ("reported", None))
        self.assertEqual(self.classify(b"No suitable tests defined."), ("empty", "Meson"))

    def test_incomplete_or_ambiguous(self):
        marker = b"No tests were found!"
        for raw, code in [
            (marker, 124),
            (marker.ljust(TABLE["LOG_LIMIT"]), 0),
            (b"make[1]: Nothing to be done for 'test'.", 0),
            (b"running 0 tests\ntest result: ok. 0 passed; 0 failed; 4 ignored;", 0),
            (b"make check\n", 0),
        ]:
            with self.subTest(raw_len=len(raw), code=code):
                self.assertEqual(self.classify(raw, code), ("phase-only", None))
        self.log.unlink()
        self.assertEqual(TABLE["evidence"]({"test_exit": 0}, self.log), ("phase-only", None))
        self.assertEqual(TABLE["evidence"]({}, self.log), ("not-run", None))

    def test_counts_survive(self):
        for field in ("pass", "fail", "skip"):
            with self.subTest(field=field):
                self.log.write_bytes(b"No tests defined.\n")
                row = {}
                result = {"build_exit": 0, "test_exit": int(field == "fail"), "counts": {field: 2}}
                TABLE["arm"](row, "bald", result, self.log)
                self.assertEqual(row["bald_" + field], 2)
                self.assertEqual(row["bald_test_exit"], result["test_exit"])
                self.assertEqual(row["bald_coverage"], "skipped-only" if field == "skip" else "named")
                self.assertIsNone(row["bald_empty_reason"])

    def test_append_pre_coverage(self):
        old = self.root / "old.parquet"
        out = self.root / "out.parquet"
        previous = {"early": {"seed": 71, "pool": 32, "selection": "first"}}
        pq.write_table(pa.table({"run": ["early"], "status": ["same"]})
                       .replace_schema_metadata({"runs": json.dumps(previous)}), old)
        (self.root / "sample.jsonl").write_text(json.dumps({"cp": "cat/p", "stratum": "demo"}) + "\n")
        package = self.root / "pkgs/cat__p"
        result = dict(cpv="cat/p-1", build_system="cmake", mode="lld", status="same")
        for arm in ("ref", "bald"):
            (package / arm).mkdir(parents=True)
            result[arm] = {"build_exit": 0, "test_exit": 0, "links": 8}
            (package / arm / "test.log").write_bytes(b"No tests were found!\n")
        (package / "result.json").write_text(json.dumps(result))
        subprocess.run([sys.executable, str(SCRIPT), str(self.root), str(out), "--run", "new",
                        "--bald-commit", "abc", "--append", str(old)], check=True,
                       stdout=subprocess.PIPE)
        table = pq.read_table(out)
        self.assertEqual(table["status"].to_pylist(), ["same", "same"])
        self.assertEqual(table["reference_coverage"].to_pylist(), [None, "empty"])
        self.assertEqual(table["bald_empty_reason"].to_pylist(), [None, "CTest"])
        self.assertEqual(json.loads(table.schema.metadata[b"runs"])["early"], previous["early"])


if __name__ == "__main__":
    unittest.main()
