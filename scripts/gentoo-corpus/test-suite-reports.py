#!/usr/bin/env python3
"""Regression tests for package-level evidence and misleading phase exits."""
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
TABLE = runpy.run_path(str(HERE / "tests-table.py"))
RUN = runpy.run_path(str(HERE / "run-tests.py"))
from suite_reports import adverse, extra_failures, normalized, reports, serial_automake, tail  # noqa: E402


class Reports(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.path = self.root / "test.log"

    def test_pytest_before_abort_recovers_only_directly_named_rows(self):
        prefix = (b"python3.14 -m pytest -vv -ra --junit-xml=/temp/test.xml -o junit_family=xunit1\n"
                  b"================ test session starts ================\n"
                  b"rootdir: /var/tmp/portage/app/demo/work/demo-2.0\n"
                  b"collecting ... collected 6 items / 1 deselected / 5 selected\n")
        base = b"../work/demo-2.0/tests/test_app.py::"
        cases = (base + b"TestApp::test_first PASSED\n" + base + b"test_plain FAILED\n" +
                 base + b"test_x[1] PASSED\n" + base + b"test_out noise\nPASSED\n" +
                 base + b"test_last \n")
        end = b"Fatal Python error: Aborted\n" + base + b"test_late PASSED\n"
        log = prefix + cases + end
        self.path.write_bytes(log)
        arm = RUN["arm_summary"]
        self.assertFalse(arm(self.root)["tests"])
        status = self.root / "test.exit"
        status.write_text("0\n")
        self.assertFalse(arm(self.root)["tests"])
        status.write_text("1\n")
        result = arm(self.root)
        self.assertEqual(result["test_exit"], 1)
        self.assertEqual(result["tests"], {"junit:tests.test_app.TestApp::test_first": "pass",
                                          "junit:tests.test_app::test_plain": "fail"})
        for bad in (prefix + cases, prefix + log, prefix + cases * 2 + end,
                    log.replace(b"xunit1", b"xunit2"), log.replace(b"5 selected", b"3 selected"),
                    log.replace(b"rootdir:", b"dir:"), log.replace(b"../work/demo", b"../work/other")):
            self.path.write_bytes(bad)
            self.assertFalse(arm(self.root)["tests"])

    def test_rust_package_tools_require_individual_and_total_verdicts(self):
        run = RUN["suite_streams"].rust
        message = b"shell-init: error retrieving current directory: getcwd: cannot access parent directories: gone\n"
        shell = b"running 1 test\ntest pkg::env ... " + message + b"FAILED\n"
        end = b"test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out;\n"
        case = {"cargo:pkg::env": "fail"}
        self.assertEqual(run("sys-apps/pkgcraft-tools", shell + end), case)
        patch = shell.replace(message, b"patching file HeaderInvalid-2.ebuild\npatching file bar.ebuild\n")
        self.assertEqual(run("dev-util/pkgcruft", patch + end), case)
        self.assertFalse(run("sys-apps/pkgcraft-tools", patch + end))
        self.assertFalse(run("dev-util/pkgcruft", patch.replace(b"FAILED", b"ok") + end))
        self.assertFalse(run("dev-util/pkgcruft", patch.replace(b"FAILED", b"") + end))

    def test_rust_preset_output_between_test_name_and_verdict(self):
        raw = (b'running 1 test\ntest print::preset ... "$schema" = \'https://starship.rs/config-schema.json\'\n'
               b'example = true\nok\ntest result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;\n')
        run = RUN["suite_streams"].rust
        self.assertEqual(run("app-shells/starship", raw), {"cargo:print::preset": "pass"})
        self.assertFalse(run("another/project", raw))
        self.assertFalse(run("app-shells/starship", raw.replace(b"ok\n", b"")))
        self.assertFalse(run("app-shells/starship", raw.replace(b"ok\n", b"FAILED\n")))

    def test_tcl_summary_must_describe_executed_checks(self):
        head = b"Tests running in interp: /usr/bin/tclsh\n"
        def suite(count, passed, skipped, failed):
            return head + f"all.tcl:\tTotal\t{count}\tPassed\t{passed}\tSkipped\t{skipped}\tFailed\t{failed}\n".encode()

        log = suite(8, 4, 3, 1)
        self.assertEqual(reports("dev-tcltk/mysqltcl", log),
                         [{"unit": "Tcl tests", "total": 8, "pass": 4, "skip": 3, "fail": 1}])
        for bad in (suite(0, 0, 0, 0), suite(1, 0, 1, 0), suite(4, 1, 1, 1), log + log, log[len(head):]):
            self.assertEqual(reports("dev-tcltk/mysqltcl", bad), [])

    def test_tcl_names_require_all_starts_and_matching_failure_footers(self):
        cp = "dev-tcltk/mysqltcl"
        case = RUN["sr"].script_results
        log = (b"Tests running in interp: /usr/bin/tclsh\n---- handle-1.2 start\n"
               b"---- handle-1.2 start\n==== handle-1.2 check FAILED\n==== handle-1.2 FAILED\n"
               b"all.tcl:\tTotal\t2\tPassed\t1\tSkipped\t0\tFailed\t1\nSourced 0 Test Files.\n")
        self.assertEqual(case(cp, log), {"mysqltcl:handle-1.2#1": "pass", "mysqltcl:handle-1.2#2": "fail"})
        for bad in (log.replace(b"1.2 FAILED", b"1.3 FAILED"), log.replace(b"----", b"", 1),
                    log.replace(b"1.2 FAILED", b"1.2"), log + log,
                    log.replace(b"Passed\t1\tSkipped\t0", b"Passed\t0\tSkipped\t1")):
            self.assertEqual(case(cp, bad), {})

    def test_freeradius_file_echoes_are_activity_only(self):
        command = b"make -j4 -l125   test\n"
        body = b"UNIT-TEST rfc.txt\nUNIT-TEST xlat.txt\n"
        self.assertEqual(reports("net-dialup/freeradius", command + body + b"make: *** Error 2\n"),
                         [{"unit": "unit test files", "total": 2}])
        for bad in (command, body, command + body + body):
            self.assertEqual(reports("net-dialup/freeradius", bad), [])

    def test_freeradius_server_success_needs_a_complete_unique_list(self):
        cp = "net-dialup/freeradius"
        case = RUN["sr"].script_results
        log = (b"make -j1 -l125   test\nUNIT-TEST rfc.txt\nUNIT-TEST wimax\nUNIT-TEST wimax\n"
               b"MODULE-TEST always replace\nRunning tests:\nsimple_1 : Success\n"
               b"simple_2 : Success\nAll tests succeeded\nEAP tests are disabled\n")
        self.assertEqual([r["total"] for r in reports(cp, log)], [1, 2, 1, 2])
        self.assertEqual(case(cp, log), {"freeradius:simple_1": "pass", "freeradius:simple_2": "pass"})
        for bad in (log.replace(b"_2", b"_1"), log.replace(b"Success", b"Error", 1),
                    log.split(b"All tests")[0], log + log):
            self.assertEqual(case(cp, bad), {})

    def test_axtls_does_not_trust_the_scripts_last_exit(self):
        cp = "net-libs/axtls"
        sample = (b"### C SAMPLE ###\nconnect: Connection refused\nC Test passed\n"
                  b"### C tests complete\naxTLS sample exit 0\n")
        log = b"/bin/sh: line 1: ssltest: command not found\n" + sample
        self.assertEqual(adverse(reports(cp, log)), 2)
        self.assertEqual(reports(cp, log.split(b"###")[0]), [])
        ran = b"All AES tests passed\naxTLS selftest exit 1\n" + sample
        result = reports(cp, ran.replace(b"connect: Connection refused", b"C Test passed"))
        self.assertEqual([r["pass"] for r in result], [0, 2])
        self.assertEqual(adverse(result), 1)
        self.assertEqual(reports(cp, log + log), [])

    def test_libsass_counts_separate_executables(self):
        cp = "dev-libs/libsass"
        log = (b"build/test_util_string: Passed: 16, failed: 0.\n"
               b"build/test_shared_ptr: Passed: 10, failed: 1.\n")
        result = reports(cp, log)
        self.assertEqual([r["total"] for r in result], [11, 16])
        self.assertEqual(adverse(result), 1)
        self.assertEqual(reports(cp, log + log), [])

    def test_game_driver_needs_moves_and_completion(self):
        cp = "games-board/grhino"
        move = b" Score:-64 Move:a7 1436:921\n"
        end = b"grhino endgame driver completed\n"
        for partial in (move, end, b"g++ -o test test.o\n"):
            self.assertEqual(reports(cp, partial), [])
        self.assertEqual(reports(cp, move + move + end), [{"unit": "endgame runs", "total": 1, "turns": 2}])

    def test_vpnc_needs_both_local_test_and_success(self):
        cp = "net-vpn/vpnc"
        program = b"/build/bin/test-crypto src/test/sig_data.bin src/test/dec_data.bin src/test/ca_list.pem\n"
        end = b"Success\n>>> Completed testing net-vpn/vpnc-1.0\n"
        self.assertEqual(reports(cp, program + end)[0]["pass"], 1)
        for partial in (program, b"\n" + end, program + end.replace(b"Success", b"Error")):
            self.assertEqual(reports(cp, partial), [])

    def test_dotnet_native_and_sdk_checks_are_separate(self):
        cp = "dev-dotnet/dotnet-sdk"
        digest = b"a" * 64 + b"  /work/test_fx_ver\n"
        native = b"PASS test_fx_ver (invalid, parsing, precedence)\n"
        sdk = b"PASS built SDK 9.0.111 and runtime 9.0.10\n"
        for bad in (digest, native + sdk, digest + sdk, digest + native + digest + native):
            self.assertEqual(reports(cp, bad), [])
        self.assertEqual(len(reports(cp, digest + native)), 1)
        self.assertEqual(len(reports(cp, digest + native + sdk.replace(b"9.0.10", b"8.0.10"))), 1)
        self.assertEqual([x["unit"] for x in reports(cp, digest + native + sdk)], ["programs", "smoke checks"])

    def test_silent_checks_require_a_completed_test_phase(self):
        for package, text in [
            ("dev-libs/libisoburn", b"\nxorriso/xorriso -no_rc -version -list_extras all\nxorriso version : 1.5\n"),
            ("sci-mathematics/ent", b"\nsh entest.bat\ndiff entest.mas entest.bak\n"),
            ("app-crypt/libscrypt", b"LD_LIBRARY_PATH=. ./reference\n"),
        ]:
            end = b">>> Completed testing " + package.encode() + b"-1.0\n"
            self.assertEqual(reports(package, text), [])
            self.assertEqual(reports(package, end), [])
            row, = reports(package, text + end)
            self.assertEqual(row["total"], 1)
            self.assertNotIn("pass", row)

    def test_explicitly_missing_or_disabled_checks_are_empty(self):
        for marker in (b"There are no batch-tests for this program", b"This interactive program has no automated tests",
                       b"There is no validation suite for this package.", b'"clitest" not found, test target disabled'):
            self.path.write_bytes(marker)
            self.assertEqual(TABLE["evidence"]({"test_exit": 0}, self.path)[0], "empty")
            self.path.write_bytes(marker + b"\nPASS: independent\n")
            self.assertEqual(TABLE["evidence"]({"test_exit": 0}, self.path)[0], "reported")

    def test_zero_exit_with_error_and_duplicate_progress(self):
        raw = (b"FAILED: B\nFAILED: A\n2 failures:\nFAILED: B\nFAILED: A\n"
               b"2 errors out of 15 tests in 00:01 on localhost\n")
        self.path.write_bytes(raw)
        (self.root / "test.exit").write_text("0\n")
        a = RUN["arm_summary"](self.root, package="dev-db/sqlite")
        self.assertEqual(a["test_exit"], 0)
        self.assertEqual(a["reports"], [dict(total=15, error=2, failures=["A", "B"], unit="tests")])
        self.assertFalse(a["counts"])
        row = {"package": "dev-db/sqlite"}
        TABLE["arm"](row, "bald", {"test_exit": 0}, self.path)
        self.assertTrue(row["bald_failure_despite_zero"])
        self.assertEqual(row["bald_coverage"], "reported")
        self.assertEqual(row["bald_test_exit"], 0)
        self.assertIsNone(row["bald_pass"])
        self.assertFalse(RUN["bald_only"](a, a))
        b = {**a, "reports": reports("dev-db/sqlite", raw.replace(b"FAILED: B", b"FAILED: C"))}
        self.assertEqual(RUN["bald_only"](a, b), ["report 0: C"])

    def test_incomplete_failure_list(self):
        raw = b"2 failures:\nFAILED: B\n2 errors out of 15 tests in 00:01 on localhost\n"
        rows = reports("dev-db/sqlite", raw)
        self.assertEqual(adverse(rows), 2)
        self.assertNotIn("failures", rows[0])
        self.assertEqual(extra_failures([], rows), [])
        self.assertEqual(extra_failures([dict(unit="tests", total=15, error=1)], rows), ["report 0: more errors"])
        self.assertEqual(extra_failures([dict(unit="tests", total=10, error=1)], rows), [])
        self.assertEqual(reports("dev-db/other", raw), [])

    def test_multiple_summaries_and_redraw(self):
        raw = b"\x1b[32mOK (4 tests)\x1b[m\rOK (10 tests)\r\n"
        self.assertEqual([r["pass"] for r in reports("dev-java/jna", normalized(raw))], [4, 10])
        self.assertEqual(reports("app-emulation/hercules-sdl", b"Did 271 tests.  All OK.")[0]["pass"], 271)
        text = b"SUCCESS 188\nFAILURE 0\nNOT TESTABLE 13\nTOTAL TESTABLE 188\n"
        self.assertEqual(reports("media-libs/netpbm", text)[0]["untestable"], 13)

    def test_skip_and_inconsistent_counts(self):
        for text in (b"Total parses: 0; successful parses: 0; failed parses: 0; success percentage: N/A",
                     b"Total parses: 4; successful parses: 3; failed parses: 2; something"):
            self.assertFalse(reports("dev-libs/tree-sitter-c", text))
        self.assertFalse(reports("app-shells/yash", b"TOTAL: 4\nOK: 0\nERROR: 0\nSKIPPED: 4"))
        self.assertFalse(reports("app-arch/cpio", b"All 0 tests were successful."))
        self.assertFalse(reports("app-arch/cpio", b"echo All 4 tests were successful."))

    def test_expected_vs_unexpected(self):
        raw = b"OK: out of 848 tests, 784 passed, 64 failed\n64 of them are known to fail\n"
        self.assertEqual(adverse(reports("sys-devel/sparse", raw)), 0)
        self.assertEqual(adverse(reports("sys-devel/sparse", raw.splitlines()[0])), 64)
        self.assertEqual(adverse(reports("dev-lang/c-intercal", b"Regression test of A FAILED.\n")), 1)

    def test_missing_phase_and_serial_automake(self):
        data = b"make check-TESTS\nPASS: foo\nPASS: bar\nAll 2 tests passed\n"
        self.assertEqual(len(serial_automake(data)), 2)
        self.assertEqual(serial_automake(b"PASS: foo\n"), {})
        self.path.write_bytes(data)
        self.assertEqual(len(RUN["arm_summary"](self.root)["tests"]), 2)
        row = {"package": "dev-db/sqlite"}
        TABLE["arm"](row, "ref", {}, self.path)
        self.assertEqual(row["ref_coverage"], "not-run")
        self.assertFalse(row["ref_failure_despite_zero"])

    def test_automake_colon_is_a_skip(self):
        (self.root / "results").mkdir()
        (self.root / "results" / "f.trs").write_text(":test-result: SKIP: feature not enabled\n")
        self.path.write_bytes(b"# TOTAL: 1\n# PASS: 0\n# SKIP: 1\n")
        (self.root / "test.exit").write_text("0")
        a = RUN["arm_summary"](self.root)
        self.assertEqual(a["counts"], {"skip": 1})
        self.assertEqual(TABLE["evidence"](a, self.path), ("skipped-only", None))

    def test_ctest_summary_includes_skips_but_excludes_disabled(self):
        # The LastTest.log file alone reports the first entry as passed.
        (self.root / "results").mkdir()
        (self.root / "results" / "LastTest.log").write_text("2/4 Testing: bar\nTest Passed.\n")
        raw = (b"1/4 Test  #2: bar ....***Not Run (Disabled)  0.00 sec\n"
               b"2/4 Test  #4: bad ....***Failed  0.03 sec\n"
               b"3/4 Test  #1: foo ....   Passed  0.01 sec\n"
               b"4/4 Test  #7: baz ....***Skipped  0.00 sec\n"
               b"67% tests passed, 1 tests failed out of 3\n")
        self.path.write_bytes(raw)
        a = RUN["arm_summary"](self.root)
        self.assertEqual(a["ctest"], dict(passed=1, skipped=1, disabled=1, failed=1, scheduled=4, standalone=True, not_run=0))
        self.assertEqual(a["counts"], {"pass": 1, "fail": 1, "skip": 2})
        for log in (raw[60:], raw + raw, raw.replace(b"1 tests failed", b"0 tests failed"),
                    raw.replace(b"#7", b"#4"), raw.replace(b"3/4", b"1/4")):
            self.path.write_bytes(log)
            a = RUN["arm_summary"](self.root)
            self.assertIsNone(a["ctest"])
            self.assertEqual(a["counts"], {"pass": 1})

    def test_ctest_opaque_parameters_use_exact_google_ids(self):
        log = self.root / "results" / "LastTest.log"
        log.parent.mkdir()
        label = "Utf/Utf.Encode/2-byte object <AB-01>"
        other = label.replace("AB-01", "AC-02")
        record = (f"1/2 Testing: {label}\n1/2 Test: {label}\n"
                  'Command: "runner" "--gtest_filter=Utf/Utf.Encode/5"\nTest Passed.\n')
        second = record.replace(label, other).replace("1/2", "2/2").replace("/5", "/3").replace("Passed", "Failed")
        original = {"ctest:case:" + label: "pass", "ctest:case:" + other: "fail"}
        cases = original.copy()
        log.write_text(record + second)
        RUN["sr"].ctest_google_ids(log.parent, cases)
        self.assertEqual(cases, {"ctest:case:Utf/Utf.Encode/5": "pass", "ctest:case:Utf/Utf.Encode/3": "fail"})
        for bad in ("", second.replace("/3", "/5"), second.replace("/3", "/*"),
                    second.replace("filter=Utf", "filter=Other"), second.replace("Command:", "Output:")):
            log.write_text(record + bad)
            cases = original.copy()
            RUN["sr"].ctest_google_ids(log.parent, cases)
            self.assertEqual(cases, original)

    def test_ctest_numbers_are_local_to_the_build(self):
        raw = (b"1/2 Test #2: other ....***Failed  0.02 sec\n"
               b"2/2 Test #3: sample ....   Passed    0.32 sec\n"
               b"50% tests passed, 1 tests failed out of 2\n")
        x, y, repeated = {}, {}, {}
        for case, log in [(x, raw), (y, raw.replace(b"#2", b"#4")), (repeated, raw.replace(b"other", b"sample"))]:
            self.assertTrue(RUN["sr"].ctest(log, case)["standalone"])
        self.assertEqual(x, y)
        self.assertEqual(repeated, {"ctest:#2:sample": "fail", "ctest:#3:sample": "pass"})

    def test_interleaved_ctest_output_requires_file_confirmation(self):
        raw = (b"1/2 Test #2: other ....***Failed  0.02 sec\n"
               b"2/2 Test #3: sample ....a diagnostic from another process\n   Passed    0.32 sec\n"
               b"50% tests passed, 1 tests failed out of 2\n")
        cases = {"ctest:file:sample": "pass", "ctest:file:other": "fail"}
        for partial in ({}, {"ctest:file:sample": "pass"}, {**cases, "ctest:file:sample": "fail"},
                        {"ctest:file:unrelated": "pass", "ctest:file:other": "fail"}):
            self.assertIsNone(RUN["sr"].ctest(raw, partial))
        self.assertIsNone(RUN["sr"].ctest(raw.replace(b"1 tests failed", b"0 tests failed"), cases))
        self.assertIsNone(RUN["sr"].ctest(raw.replace(b"Passed", b"Failed"), cases))
        self.assertTrue(RUN["sr"].ctest(raw, cases)["standalone"])
        self.assertEqual(cases, {"ctest:case:sample": "pass", "ctest:case:other": "fail"})

    def test_missing_ctest_executable_is_a_failure_but_no_execution(self):
        raw = (b"Could not find executable missing\n1/2 Test #1: first ....***Not Run   0.00 sec\n"
               b"2/2 Test #2: other ....***Not Run (Disabled)   0.00 sec\n"
               b"0% tests passed, 1 tests failed out of 1\n")
        self.path.write_bytes(raw)
        (self.root / "test.exit").write_text("1")
        a = RUN["arm_summary"](self.root)
        self.assertEqual(a["counts"], {"fail": 1, "skip": 1})
        row = {}
        TABLE["arm"](row, "bald", a, self.path)
        self.assertEqual(row["bald_coverage"], "phase-only")
        self.assertEqual(row["bald_ctest_not_run"], 1)
        self.assertEqual(row["bald_ctest"]["failed"], 1)
        self.assertNotIn("not_run", row["bald_ctest"])
        self.assertEqual(TABLE["as_table"]([row]).to_pylist(), [row])
        raw = raw.replace(b"Not Run (Disabled)", b"Failed").replace(b"1 tests failed out of 1",
                                                                     b"2 tests failed out of 2")
        self.path.write_bytes(raw)
        a = RUN["arm_summary"](self.root)
        self.assertEqual(TABLE["evidence"](a, self.path), ("named", None))

    def test_mixed_ctest_does_not_replace_other_harnesses(self):
        self.path.write_bytes(b"1/1 Test #1: foo ...***Skipped\n100% tests passed, 0 tests failed out of 1\n"
                              b"test foo ... ok\n")
        a = RUN["arm_summary"](self.root)
        self.assertFalse(a["ctest"]["standalone"])
        self.assertEqual(a["tests"], {"cargo:foo": "pass"})

    def test_tap_inside_serial_wrapper(self):
        raw = (b"make check-TESTS\n1..3\nok 1 - active\nnot ok 2 - priority\n"
               b"ok 3 - close # SKIP windows\nFAIL: test/run-tests\n1 of 1 test failed\n")
        self.path.write_bytes(raw)
        a = RUN["arm_summary"](self.root, package="dev-libs/libuv")
        self.assertEqual(a["tests"], {"tap:active": "pass", "tap:priority": "fail", "tap:close": "skip"})
        for bad in (raw.replace(b"1..3", b"1..4"), raw.replace(b"not ok", b"ok"), raw + b"Bail out!\n"):
            self.path.write_bytes(bad)
            a = RUN["arm_summary"](self.root, package="dev-libs/libuv")
            self.assertEqual(a["tests"], {"automake-serial:test/run-tests": "fail"})

    def test_lit_summary(self):
        raw = (b"Total Discovered Tests: 5\n  Passed     : 3 (60.00%)\n"
               b"  Unsupported: 1 (20.00%)\n  Expectedly Failed: 1 (20.00%)\n")
        self.assertEqual(reports("llvm-core/lld", raw), [
            dict(unit="lit tests", total=5, **{"pass": 3, "unsupported": 1, "xfail": 1})])
        self.assertFalse(reports("llvm-core/clang", raw.replace(b"Tests: 5", b"Tests: 6")))
        fail = raw.replace(b"Expectedly Failed", b"Unexpectedly Passed")
        self.assertEqual(adverse(reports("llvm-core/clang", raw + fail)), 1)

    def test_lit_includes_subsuites_outside_tail_in_stable_order(self):
        isolated = (b"Total Discovered Tests: 2\n  Passed: 2 (100.00%)\n")
        good = b"Total Discovered Tests: 3\n  Passed: 3 (100.00%)\n"
        fail = (b"FAIL: Clang :: Driver/option.c (1 of 3)\n"
                b"Total Discovered Tests: 3\n  Passed: 2 (66.67%)\n  Failed: 1 (33.33%)\n")
        shell = (HERE / "test-one.sh").read_text()
        function = "save_test_log() {" + shell.split("save_test_log() {", 1)[1].split("\n}", 1)[0] + "\n}"
        result = []
        for raw in (good + isolated, isolated + fail):
            src = self.root / "test.full.log"
            src.write_bytes(raw + b"compiler output\n" * 130000)
            subprocess.run(["bash", "-ec", function + '\nrec=$1; save_test_log "$2" ""',
                            "check", self.root, src], check=True)
            self.assertEqual((self.root / "test.cases").read_bytes(), raw)
            result.append(RUN["arm_summary"](self.root, package="llvm-core/clang"))
        self.assertEqual(RUN["bald_only"](*result), ["report 1: Clang :: Driver/option.c"])
        self.assertEqual(result[0]["reports"][0], result[1]["reports"][0])
        self.assertNotIn("failures", reports("llvm-core/clang", fail.split(b"\n", 1)[1])[0])
        self.assertEqual(reports("llvm-runtimes/offload", isolated)[0]["pass"], 2)

    def test_custom_coverage(self):
        raw = b"Regression test of A succeeded.\nRegression test of B FAILED.\n"
        rows = reports("dev-lang/c-intercal", raw)
        self.assertEqual((rows[0]["total"], rows[0]["pass"], rows[0]["failures"]), (2, 1, ["B"]))
        self.assertFalse(adverse(reports("dev-lang/c-intercal", raw.replace(b"FAILED", b"succeeded"))))

    def test_dejagnu(self):
        raw = (b"\t=== gas Summary ===\n\n# of expected passes\t3\n# of expected failures\t2\n"
               b"\t=== ld Summary ===\n\n# of expected passes\t10\n# of unresolved testcases\t1\n")
        rows = reports("sys-devel/binutils", raw)
        self.assertEqual([r["suite"] for r in rows], ["gas", "ld"])
        self.assertEqual(adverse(rows), 1)
        self.assertEqual(reports("dev-libs/libffi", b"=== gcc Summary ===\n# of unsupported tests 42\n"), [])

    def test_whole_suite_requires_matching_start(self):
        raw = b"INPUT: a : interleaved\nINPUT: b : ok\nResults: All runs look okay.\n"
        self.assertEqual(reports("app-text/teseq", raw), [{"unit": "completed suites", "pass": 1}])
        self.assertFalse(reports("app-text/teseq", raw.split(b"Results")[0]))
        self.assertFalse(reports("app-text/teseq", raw.split(b"ok\n")[-1]))
        self.assertFalse(reports("other/example", raw))

    def test_python_success_preserves_skips(self):
        raw = (b"Total tests: run=48,713 skipped=1,930\n"
               b"Total test files: run=523/530 skipped=69 resource_denied=7\nResult: SUCCESS\n")
        self.assertEqual(reports("dev-lang/python", raw), [{"unit": "tests", "total": 48713, "skip": 1930}])
        self.assertFalse(reports("dev-lang/python", raw.replace(b"SUCCESS", b"FAILURE")))
        self.assertFalse(reports("dev-lang/python", raw.replace(b"48,713", b"1,930")))

    def test_transitions_include_absence_and_changes_in_both_directions(self):
        ref = {"m": "pass", "n": "skip", "a": "fail", "b": "pass", "c": "pass"}
        bald = {"m": "skip", "n": "pass", "x": "fail", "b": "pass", "c": "skip"}
        self.assertEqual(RUN["sr"].transitions(ref, bald), {
            "pass_to_skip": 2, "skip_to_pass": 1, "fail_to_absent": 1, "absent_to_fail": 1,
        })
        self.assertEqual(RUN["sr"].transitions(ref, ref), {})

    def test_ocaml_distinguishes_blocked_tests_and_rejects_bad_totals(self):
        raw = (b"Summary:\n  2996 tests passed\n   40 tests skipped\n    0 tests failed\n"
               b"  105 tests not started (parent test skipped or failed)\n"
               b"    0 unexpected errors\n  3141 tests considered\n")
        row, = reports("dev-lang/ocaml", raw)
        self.assertEqual((row["pass"], row["skip"], row["not_started"]), (2996, 40, 105))
        self.assertFalse(reports("dev-lang/ocaml", raw.replace(b"3141", b"3140")))

    def test_perl_module_teardown(self):
        tap = b"Files=92, Tests=4136, 23 wallclock secs\nResult: PASS\n"
        self.path.write_bytes(tap + b"Stopping test instance...\nrm: Directory not empty\n")
        (self.root / "test.exit").write_text("1\n")
        arm = RUN["arm_summary"](self.root, package="dev-perl/DBD-MariaDB")
        self.assertEqual(arm["test_exit"], 1)
        self.assertEqual(arm["reports"], [dict(unit="TAP results", files=92, total=4136, result="PASS")])
        failed = b"Files=1, Tests=0, 1 wallclock sec\nResult: FAIL\n"
        self.assertFalse(reports("dev-perl/Wx", failed))
        self.assertEqual(adverse(reports("dev-perl/Wx", tap + failed)), 1)

    def test_perl_file_summary(self):
        raw = b"Files=2941, Tests=1379770, 282 wallclock secs\nResult: PASS\n"
        row, = reports("dev-lang/perl", raw)
        self.assertEqual((row["files"], row["total"]), (2941, 1379770))
        self.assertNotIn("pass", row)
        self.assertEqual(adverse(reports("dev-lang/perl", raw.replace(b"PASS", b"FAIL"))), 1)
        self.assertFalse(reports("dev-lang/perl", raw.replace(b"1379770", b"0")))

    def test_go_distribution_counts_repeat_runs_without_cached_or_unavailable(self):
        raw = (b"##### Testing packages.\nok  \tfmt\t0.03s\nFAIL\tcmd/link\t0.2s\n"
               b"?    foo [no test files]\nok   abc (cached)\nFAIL\tbad [build failed]\n"
               b"##### Testing cgo\nok   fmt 1.2s\nok   fmt 0.1s\n")
        result = RUN["sr"].script_results("dev-lang/go", raw)
        self.assertEqual(len(result), 4)
        self.assertEqual(result["go:Testing packages.:cmd/link#1"], "fail")
        self.assertEqual(result["go:Testing cgo:fmt#2"], "pass")
        self.assertFalse(RUN["sr"].script_results("dev-lang/go", b"ok   fmt 0.02s"))

    def test_script_requires_matching_start(self):
        raw = b"Testing a/c.py ...\nPASS: a/c.py\nTesting d.py ...\nFAIL: d.py (1)\n"
        reader = RUN["sr"].script_results
        self.assertEqual(reader("net-irc/telepathy-idle", raw), {"script:a/c.py": "pass", "script:d.py": "fail"})
        self.assertFalse(reader("net-irc/telepathy-idle", raw.replace(b"FAIL: d", b"FAIL: a")))
        self.assertFalse(reader("other/pkg", raw))

    def test_messages_are_scoped_to_the_harness(self):
        data = b"pdfioContentFill(even_odd=false): PASS\npdfioOpen(test.png): FAIL\n"
        row, = reports("app-text/pdfio", data)
        self.assertEqual((row["pass"], row["fail"], row["unit"]), (1, 1, "log tail messages"))
        self.assertFalse(reports("other/pkg", data))
        self.assertEqual(adverse(reports("media-sound/ptabtools", b"50%: Checks: 2, Failures: 0, Errors: 1")), 1)

    def test_plain_go_and_distribution_empty_packages(self):
        reader = RUN["sr"].script_results
        data = (b"ok  \tfoo.com/bar\t0.03s\nok  \tfoo.com/baz\t0.02s [no tests to run]\n"
                b"FAIL\tfoo.com/broken\t0.5s\nok  \tfoo.com/broken\t0.3s\n"
                b"?   \tmissing\t[no test files]\nok  \tcached\t(cached)\n")
        self.assertEqual(reader("other/pkg", data),
                         {"go:foo.com/bar": "pass", "go:foo.com/baz": "skip", "go:foo.com/broken": "fail"})
        self.assertEqual(reader("dev-lang/go", b"##### Testing packages.\n" + data)["go:Testing packages.:foo.com/baz#1"],
                         "skip")

    def test_rust_terminal_resets_do_not_mask_verdicts(self):
        raw = (b"\x1b=\x1b>running 1 test\r\ntest first ... \x1b[32mok\x1b(B\x1b[0m\r\n"
               b"test result: \x1b[32mok\x1b(B\x1b[0m. 1 passed; 0 failed; 0 ignored; 0 measured; "
               b"0 filtered out; finished in 0.02s\n")
        clean = RUN["sr"].normalized(raw)
        self.assertNotIn(b"\x1b", clean)
        self.assertEqual(RUN["suite_streams"].rust("net-news/newsboat", clean), {"cargo:first": "pass"})
        self.assertEqual(RUN["sr"].normalized(b"a(B=c>"), b"a(B=c>")

    def test_rust_checks_complete_blocks_and_keeps_repeated_names(self):
        from suite_streams import rust
        raw = (b"running 3 tests\n"
               b"test my_crate::thing     ... ok\n"
               b"test my_crate::thing (line 22) - should panic ... ok\n"
               b"test ignored ... ignored, long\n"
               b"test result: ok. 2 passed; 0 failed; 1 ignored; 0 measured; 1 filtered out; finished in 0.02s\n"
               b"running 1 test\n"
               b"test my_crate::thing ... FAILED\n"
               b"test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out;\n")
        self.assertEqual(rust("", raw), {"cargo:my_crate::thing": "pass",
                                         "cargo:my_crate::thing (line 22) - should panic": "pass",
                                         "cargo:ignored": "skip", "cargo[2]:my_crate::thing": "fail"})
        for bad in (raw.replace(b"2 passed", b"3 passed"), raw.replace(b"3 tests", b"1 test"),
                    raw.replace(b"1 ignored", b"0 ignored"), raw.replace(b"FAILED.", b"ok."),
                    raw.split(b"test result: FAILED.")[0], raw.split(b"tests\n", 1)[1]):
            self.assertFalse(rust("", bad))

    def test_rust_split_result_only_with_known_logger(self):
        from suite_streams import rust
        debug = b"2026-12-22 07:33:44.654321 DEBUG thing\n"
        raw = (b"running 1 test\ntest example ... " + debug + b"ok" + debug
               + b"test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;\n")
        self.assertEqual(rust("dev-util/ruff", raw), {"cargo:example": "pass"})
        self.assertFalse(rust("other/crate", raw))
        self.assertFalse(rust("dev-util/ruff", raw.replace(b"ok2", b"FAILED2")))

    def test_ruffle_recovers_only_validated_interleaving(self):
        from suite_streams import rust
        message = b"2026-12-22T18:28:57.383028Z ERROR ruffle_core::loader: file not found\n"
        raw = (b"running 2 tests\ntest         sample ... " + message + b"ok\n"
               + b"test [!fp10] other ... ignored" + message
               + b"test result: ok. 1 passed; 0 failed; 1 ignored; 0 measured; 0 filtered out;\n")
        self.assertEqual(rust("app-emulation/ruffle", raw),
                         {"cargo:sample": "pass", "cargo:[!fp10] other": "skip"})
        self.assertFalse(rust("dev-util/ruff", raw))
        for bad in (raw.replace(b"ruffle_core", b"unknown"), raw.replace(b"ok\n", b"FAILED\n"),
                    raw.replace(b"ok\n", b""), raw.replace(b"2 tests", b"1 test")):
            self.assertFalse(rust("app-emulation/ruffle", bad))

    def test_go_separate_package_build_failure(self):
        data = (b'go test -json ./...\n{"Package":"good","Action":"pass","Test":"TestIt"}\n'
                b'{"Package":"good","Action":"pass"}\n{"Package":"broken","Action":"fail"}\n'
                b'{"Package":"empty","Action":"skip"}\n')
        self.path.write_bytes(data)
        a = RUN["arm_summary"](self.root)
        self.assertEqual(a["tests"], {"go:good:TestIt": "pass"})
        self.assertEqual(a["reports"], [{"unit": "Go packages", "total": 3, "pass": 1, "fail": 1, "skip": 1,
                                         "failures": ["broken"]}])
        self.assertEqual(adverse(a["reports"]), 1)
        self.path.write_bytes(b'go test -json .\n{"Package":"empty","Action":"skip"}\n')
        a = RUN["arm_summary"](self.root)
        self.assertEqual((a["tests"], a["reports"]), ({}, []))

    def test_go_all_skips_even_when_package_succeeded(self):
        self.path.write_bytes(b'go test -json ./...\n{"Package":"good","Action":"skip","Test":"TestIt"}\n'
                              b'{"Package":"good","Action":"pass"}\n')
        (self.root / "test.exit").write_text("0\n")
        a = RUN["arm_summary"](self.root)
        self.assertEqual(a["counts"], {"skip": 1})
        self.assertFalse(a["reports"])
        self.assertEqual(TABLE["evidence"](a, self.path)[0], "skipped-only")

    def test_parallel_google_shards_require_complete_and_distinct_cases(self):
        raw = (b"Note: This is test shard 2 of 2.\n[==========] Running 1 test from 1 test suite.\n"
               b"[ RUN      ] A.a\nNote: This is test shard 1 of 2.\n"
               b"[==========] Running 2 tests from 2 test suites.\n[ RUN      ] B.b/0\n"
               b"[  SKIPPED ] B.b/0 (0 ms)\n[ RUN      ] C.c\n[       OK ] A.a (2 ms)\n"
               b"[==========] 1 test from 1 test suite ran. (2 ms total)\n[  PASSED  ] 1 test.\n"
               b"[  FAILED  ] C.c (3 ms)\n[==========] 2 tests from 2 test suites ran. (3 ms total)\n"
               b"[  PASSED  ] 0 tests.\n[  SKIPPED ] 1 test, listed below:\n[  SKIPPED ] B.b/0\n"
               b"[  FAILED  ] 1 test, listed below:\n[  FAILED  ] C.c\n")
        parse = RUN["suite_streams"].google
        cp = "media-libs/libvpx"
        self.assertEqual(parse(cp, raw, named=True),
                         ({"gtest:A.a": "pass", "gtest:B.b/0": "skip", "gtest:C.c": "fail"}, []))
        for bad in (raw.replace(b"1 of 2", b"2 of 2"), raw.replace(b"1 of 2", b"1 of 3"),
                    raw.replace(b"B.b/0", b"A.a"), raw.replace(b"RUN      ] C.c", b"RUN      ] C.d"),
                    raw.replace(b"2 tests from", b"3 tests from", 1), raw.replace(b"0 tests.", b"1 test."),
                    raw.replace(b"FAILED  ] 1 test", b"SKIPPED ] 1 test"), raw.replace(b"C.c (3 ms)", b"C.c")):
            self.assertEqual(parse(cp, bad, named=True), ({}, []))
        self.assertEqual(parse(cp, raw, named=False), ({}, []))
        self.assertEqual(parse("other/package", raw, named=True), ({}, []))

    def test_google_results_and_bounded_log(self):
        block = (b"[==========] Running 3 tests from 1 test suite.\n"
                 b"[       OK ] Foo.a (1 ms)\n[  SKIPPED ] Foo.b (0 ms)\n[  FAILED  ] Foo.c (2 ms)\n"
                 b"[==========] 3 tests from 1 test suite ran. (3 ms total)\n"
                 b"[  PASSED  ] 1 test.\n[  SKIPPED ] 1 test, listed below:\n[  SKIPPED ] Foo.b\n"
                 b"[  FAILED  ] 1 test, listed below:\n[  FAILED  ] Foo.c\n")
        self.path.write_bytes(block)
        a = RUN["arm_summary"](self.root)
        self.assertEqual(a["tests"], {"gtest:Foo.a": "pass", "gtest:Foo.b": "skip", "gtest:Foo.c": "fail"})
        for bad in (block.replace(b" 1 test.", b" 2 tests."), block + block,
                    block.replace(b"Foo.b", b"Foo.a"), block[:100], block + block[:100]):
            self.path.write_bytes(bad)
            a = RUN["arm_summary"](self.root)
            self.assertFalse(a["tests"] or a["reports"])
        script = HERE.joinpath("test-one.sh").read_text()
        function = "save_test_log() {" + script.split("save_test_log() {", 1)[1].split("\n}", 1)[0] + "\n}"
        src = self.root / "test.full.log"
        src.write_bytes(block * 2 + b"Tests run:  2\nTests passed:  2\nTests skipped: 0\nTests disabled: 1\n"
                        + b"noisy output\n" * 155000)
        subprocess.run(["bash", "-ec", function + '\nrec=$1; save_test_log "$2" ""',
                        "check", self.root, src], check=True)
        a = RUN["arm_summary"](self.root)
        self.assertFalse(a["tests"])
        self.assertEqual(a["reports"], [{"unit": "GoogleTest", "total": 6, "pass": 2, "fail": 2, "skip": 2}])
        a = RUN["arm_summary"](self.root, package="dev-libs/intel-compute-runtime")
        self.assertEqual(a["reports"], [{"unit": "GoogleTest", "total": 8, "pass": 4, "fail": 2, "skip": 2}])
        self.assertEqual(adverse(a["reports"]), 2)

    def test_long_log_recovers_go_and_cargo_without_losing_the_tail(self):
        script = HERE.joinpath("test-one.sh").read_text()
        function = "save_test_log() {" + script.split("save_test_log() {", 1)[1].split("\n}", 1)[0] + "\n}"
        src = self.root / "test.full.log"
        event = (b'go test -json ./...\n{"Package":"demo","Action":"pass","Test":"TestLong"}\n'
                 b'{"Package":"demo","Action":"pass"}\n')
        split = (b"running 1 test\ntest doctest (line 5) ... 2026-12-22 07:33:44.654321 DEBUG a\n"
                 b"ok2026-12-22 07:33:44.654321 DEBUG b\n"
                 b"test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;\n")
        for first, name in [(b"ok  \texample.org/test\t0.5s\n", "go:example.org/test"),
                            (event, "go:demo:TestLong"),
                            (split, "cargo:doctest (line 5)"),
                            (b"test crate::scope::case ... ok\n", "cargo:crate::scope::case")]:
            raw = first + b"some build output\n" * 112000 + b"done\n"
            src.write_bytes(raw)
            subprocess.run(["bash", "-ec", function + '\nrec=$1; save_test_log "$2" ""',
                            "check", self.root, src], check=True)
            self.assertEqual(self.path.read_bytes(), raw[-2_000_000:])
            self.assertEqual((self.root / "test.cases").read_bytes(), first)
            a = RUN["arm_summary"](self.root, package="dev-util/ruff")
            self.assertEqual(a["tests"], {name: "pass"})
            if first == event:
                self.assertEqual(a["reports"][0]["pass"], 1)
        src.write_bytes(b"ok  \texample.org/test\t0.5s\n" * 85000)
        subprocess.run(["bash", "-ec", function + '\nrec=$1; save_test_log "$2" ""',
                        "check", self.root, src], check=True)
        self.assertFalse((self.root / "test.cases").exists())

    def test_cmake_nested_negative_project(self):
        p = self.root / "results/work/cmake_build/Tests/Errors/Testing/Temporary/LastTest.log"
        p.parent.mkdir(parents=True)
        p.write_text("1/1 Testing: InnerFailure\nTest Failed.\n")
        self.path.write_text("1/1 Test #1: Outer .....   Passed 0.1 sec\n100% tests passed, 0 tests failed out of 1\n")
        a = RUN["arm_summary"](self.root, package="dev-build/cmake")
        self.assertEqual(a["counts"], {"pass": 1})
        self.assertTrue(a["ctest"]["standalone"])
        self.assertEqual(RUN["arm_summary"](self.root, package="other/pkg")["counts"], {"fail": 1})

    def test_google_xml_replaces_one_matching_automake_wrapper(self):
        results = self.root / "results"
        tree = results / "work/project"
        (tree / "test").mkdir(parents=True)
        trs = tree / "test/unit_test.trs"
        trs.write_text(":test-result: PASS\n")
        log = tree / "junit-gtest.xml"
        totals = 'tests="2" failures="0" errors="0" disabled="0"'
        xml = (f'<testsuites name="AllTests" {totals}><testsuite name="X" {totals}>'
               '<testcase classname="X" name="a" status="run" result="completed"/>'
               '<testcase classname="X" name="b" status="run"/></testsuite></testsuites>')
        parse = RUN["parse_results"]

        def counts():
            return RUN["arm_summary"](self.root, package="media-libs/zimg")["counts"]

        self.assertEqual(counts(), {"pass": 1})
        log.write_text(xml)
        self.assertEqual(counts(), {"pass": 2})
        self.assertEqual(len(parse(results, "dev-libs/c-capnproto")), 3)
        self.assertEqual(len(parse(results, "other/package")), 3)
        for bad in (xml.replace("AllTests", "Example"), xml.replace('tests="2"', 'tests="3"', 1),
                    xml.replace('name="b"', 'name="a"'), xml.replace("completed", "skipped"),
                    xml.replace("run", "notrun"), xml.replace('errors="0"', 'errors="1"'), xml[:-1]):
            log.write_text(bad)
            self.assertEqual(parse(results, "media-libs/zimg")["automake:work/project/test/unit_test"], "pass")
        log.write_text(xml.replace('name="b" status="run"/>', 'name="b" status="run"><failure/></testcase>'))
        self.assertEqual(counts(), {"pass": 2, "fail": 1})
        log.write_text(xml)
        trs.write_text(":test-result: FAIL\n")
        self.assertEqual(counts(), {"pass": 2, "fail": 1})

    def test_only_a_complete_google_inventory_replaces_a_successful_wrapper(self):
        results = self.root / "results"
        results.mkdir()
        (results / "logging-junit.xml").write_text(
            '<testsuite><testcase classname="Suite/A" name="Check"/></testsuite>')
        (results / "others-junit.xml").write_text(
            '<testsuite><testcase classname="Suite/A" name="DISABLED_Check" result="suppressed"/></testsuite>')
        last = results / "LastTest.log"
        last.write_text("1/1 Testing: bpftrace_test\nTest Passed.\n")
        listing = self.root / "registered.txt"
        inventory = "Suite/A.  # TypeParam = T<int>\n  Check\n  DISABLED_Check\n"
        parse = RUN["parse_results"]
        for bad in (inventory + "  Check\n", inventory + "  Extra\n", inventory.split("  DISABLED")[0], ""):
            listing.write_text(bad)
            self.assertEqual(len(parse(results, "dev-debug/bpftrace")), 3)
        listing.write_text(inventory)
        self.assertEqual(parse(results, "dev-debug/bpftrace"),
                         {"junit:Suite/A::Check": "pass", "junit:Suite/A::DISABLED_Check": "skip"})
        self.assertEqual(len(parse(results, "other/package")), 3)
        last.write_text("1/1 Testing: bpftrace_test\nTest Failed.\n")
        self.assertIn("fail", parse(results, "dev-debug/bpftrace").values())

    def test_bundled_junit_examples(self):
        for pkg, path in [("dev-ml/ounit2", "test/log-html/junit.xml"),
                          ("dev-util/cargo-nextest", "fixtures/fixture-project-junit.xml")]:
            p = self.root / "results/work" / path
            p.parent.mkdir(parents=True)
            p.write_text('<testsuite><testcase name="example"><failure/></testcase></testsuite>')
            self.assertFalse(RUN["arm_summary"](self.root, package=pkg)["tests"])
            self.assertEqual(RUN["arm_summary"](self.root, package="other/pkg")["counts"], {"fail": 1})
            p.unlink()
        self.assertEqual(reports("dev-ml/ounit2", b"Ran: 12 tests in: 1.15 seconds.\nOK\n"),
                         [{"unit": "tests", "pass": 12}])

    def test_arcade_example_requires_matching_contents(self):
        import hashlib
        from unittest.mock import patch
        parser = RUN["parse_results"]
        path = self.root / "work/src/arcade/tests/Junit/junit-results.xml"
        path.parent.mkdir(parents=True)
        path.write_text('<testsuite><testcase name="example"><error/></testcase></testsuite>')
        example = hashlib.sha256(path.read_bytes()).hexdigest()
        with patch.dict(parser.__globals__, ARCADE_EXAMPLE=example):
            self.assertFalse(parser(self.root, "dev-dotnet/dotnet-sdk"))
            self.assertEqual(parser(self.root, "other/pkg"), {"junit:::example": "fail"})
            path.write_text('<testsuite><testcase name="from-test"><failure/></testcase></testsuite>')
            self.assertEqual(parser(self.root, "dev-dotnet/dotnet-sdk"), {"junit:::from-test": "fail"})

    def test_parallel_ounit_reports_keep_repeated_sizes(self):
        small = b"Ran: 1 tests in: 0.09 seconds.\nOK\n"
        large = b"Ran: 50 tests in: 1.15 seconds.\nOK\n"
        a = reports("dev-ml/ounit2", small + large + small)
        self.assertEqual(a, reports("dev-ml/ounit2", large + small + small))
        self.assertEqual([r["pass"] for r in a], [1, 1, 50])

    def test_ppx_ounit_requires_completed_ok(self):
        run = b"        bash alias test/runtest\n" + b"." * 55 + b"\nRan: 55 tests in: 0.04 seconds.\n"
        cp = "dev-ml/ppx_bin_prot"
        self.assertEqual(reports(cp, run + b"OK\n"), [{"unit": "tests", "pass": 55}])
        self.assertFalse(reports(cp, run))
        self.assertFalse(reports(cp, b'Error: Library "ounit2" not found.\n'))
        self.assertFalse(reports(cp, run + b"FAILED\n"))

    def test_catch_success_does_not_count_assertions_as_cases(self):
        cp = "x11-libs/wxGTK"
        raw = b"==============================\nAll tests passed (1248520 assertions in 297 test cases)\n"
        self.assertEqual(reports(cp, raw), [
            {"unit": "Catch test cases", "pass": 297, "assertions": 1248520}])
        self.assertFalse(reports(cp, raw + raw))
        self.assertFalse(reports(cp, raw.split(b"\n", 1)[1]))
        self.assertFalse(reports(cp, raw + b"test cases: 1 | 1 failed\n"))

    def test_catch_failure_requires_both_reconciled_counts(self):
        cp = "net-news/newsboat"
        raw = (b"==============================\ntest cases:   696 |   695 passed | 1 failed\n"
               b"assertions: 24203 | 24202 passed | 1 failed\n")
        self.assertEqual(reports(cp, raw), [
            {"unit": "Catch test cases", "pass": 695, "fail": 1, "assertions": 24203, "failed_assertions": 1}])
        self.assertFalse(reports(cp, raw + raw))
        self.assertFalse(reports(cp, raw.split(b"assertions:")[0]))
        self.assertFalse(reports(cp, raw.replace(b" 695 ", b" 694 ")))
        self.assertFalse(reports(cp, raw.replace(b" 24203 ", b" 24204 ")))
        self.assertFalse(reports(cp, raw.replace(b" 696 ", b" 6960 ")))
        self.assertFalse(reports(cp, raw.replace(b"695 passed | 1", b"694 passed | 2")))
        all_failed = b"==============================\ntest cases: 1 | 1 failed\nassertions: 3 | 3 failed\n"
        self.assertEqual(reports(cp, all_failed), [
            {"unit": "Catch test cases", "pass": 0, "fail": 1, "assertions": 3, "failed_assertions": 3}])

    def test_custom_comparisons_and_silent_failures(self):
        reader = RUN["sr"].script_results
        data = b'PASSED: "ffi/test"\nFAILED: "runtime/test-arith"\nPASSED: "runtime/test-arith"\n'
        self.assertEqual(reader("dev-scheme/mit-scheme", data),
                         {"case:ffi/test": "pass", "case:runtime/test-arith": "fail"})
        self.assertEqual(reader("dev-scheme/gauche-qdbm", b"Testing qdbm ...    failed.\n"),
                         {"case:qdbm": "fail"})
        self.assertFalse(reader("other/pkg", data))
        self.assertEqual(reader("net-misc/chrony", b"Testing array      PASS\n001-foo SKIP\n"),
                         {"case:array": "pass"})
        data = (b"====> Differences found in correct.pcl test <====\n"
                b"===> There were differences.  Check failed. <==\n")
        self.assertEqual(adverse(reports("dev-util/ftnchek", data)), 1)
        self.assertFalse(reports("dev-util/ftnchek", data.splitlines()[0]))
        self.assertEqual(reports("dev-util/ftnchek", b"No differences found.  Check successful.\n"),
                         [{"unit": "completed suites", "pass": 1}])

    def test_separate_units_and_consistency(self):
        data = b"Tests OK    : 83 of 87  ( 95%)\nTests FAILED:  4 of 87  (  4%)\n"
        self.assertEqual(adverse(reports("media-gfx/jp2a", data)), 4)
        self.assertFalse(reports("media-gfx/jp2a", data.replace(b" 4 of", b" 2 of")))
        data = b"597 tests: 597 ok, 0 failure(s).  7 test(s) skipped"
        self.assertEqual(reports("mail-client/s-nail", data), [{"unit": "tests", "pass": 597, "fail": 0, "skip": 7}])
        data = b"# TOTAL: 5\n# PASS: 3\n# SKIP: 1\n# XFAIL: 0\n# FAIL: 1\n# XPASS: 0\n# ERROR: 0\n"
        self.assertEqual(adverse(reports("dev-util/babeltrace", data)), 1)
        self.assertFalse(reports("dev-util/babeltrace", data.replace(b"TOTAL: 5", b"TOTAL: 4")))
        data = b" - Passed: 3\n - Failed: 0\n - Total:  3\n"
        self.assertFalse(reports("games-arcade/open-supaplex", data))
        self.assertEqual(reports("games-arcade/open-supaplex", data * 2),
                         [{"unit": "tests", "pass": 3, "fail": 0, "total": 3}])
        self.assertFalse(reports("games-arcade/open-supaplex", data * 3))

    def test_complete_progress_requires_all_indices(self):
        raw = b"[0/2] Running tests...\n[1/2] Case1 (9 ms)\n[2/2] Case2 (90 ms)\n"
        self.assertEqual(reports("media-libs/svt-av1", raw), [{"unit": "completed tests", "total": 2}])
        self.assertFalse(reports("media-libs/svt-av1", raw.replace(b"1/2", b"2/2")))
        self.assertFalse(reports("media-libs/svt-av1", raw.split(b"\n", 1)[1]))

    def test_ghc_cases_are_not_test_names(self):
        data = (b"  9 total tests, which gave rise to\n 20 test cases, of which\n 10 were skipped\n"
                b"  0 had missing libraries\n\n  5 expected passes\n  2 expected failures\n\n"
                b"  0 caused framework failures\n  1 caused framework warnings\n  0 unexpected passes\n"
                b"  1 unexpected failures\n  1 unexpected stat failures\n  1 fragile tests\n")
        row, = reports("dev-lang/ghc", data)
        self.assertEqual((row["total"], row["tests"], adverse([row])), (20, 9, 2))
        self.assertFalse(reports("dev-lang/ghc", data.replace(b"20 test cases", b"19 test cases")))

    def test_checked_board_results(self):
        reader = RUN["suite_gnu"].reports
        p = self.root / "work/pcb-4.3.0/tests/test-suite.log"
        p.parent.mkdir(parents=True)
        s = ("Test:  part\nPASSED\nTest:  another\nFAIL\n"
             "Test:  missing\nmissing had missing input files.  Skipping test\n"
             "Passed 1, failed 1, skipped 1 out of 3 tests.\n")
        p.write_text(s)
        row, = reader("sci-electronics/pcb", self.root)
        self.assertEqual(row["total"], 3)
        self.assertEqual(adverse([row]), 1)
        log = p.with_name("run_tests.sh.log")
        log.write_text(s.replace("FAIL", "PASSED").replace("1, failed 1", "2, failed 0"))
        passed, = reader("sci-electronics/pcb", self.root)
        self.assertEqual((passed["pass"], passed["skip"], adverse([passed])), (2, 1, 0))
        log.unlink()
        p.write_text(s.replace("failed 1", "failed 2"))
        self.assertFalse(reader("sci-electronics/pcb", self.root))
        p.write_text(s.replace("  another\n", "  part\n"))
        self.assertFalse(reader("sci-electronics/pcb", self.root))

    def test_glibc_results_keep_abis_and_detect_name_mismatches(self):
        files = RUN["suite_gnu"].reports
        for arch in ("amd64", "x86"):
            p = self.root / "work" / ("build-" + arch) / "tests.sum"
            p.parent.mkdir(parents=True)
            p.write_text("   === glibc tests ===\nRunning . ...\nPASS: name\nXFAIL: expected\nFAIL: bad\n")
        a, b = files("sys-libs/glibc", self.root)
        self.assertEqual(a["total"], 3)
        self.assertEqual(adverse([a]), 1)
        self.assertNotEqual(a["suite"], b["suite"])
        self.assertEqual(a["outcomes_sha256"], b["outcomes_sha256"])
        p.write_text(p.read_text().replace("FAIL: bad", "FAIL: different"))
        self.assertNotEqual(files("sys-libs/glibc", self.root)[1]["outcomes_sha256"], a["outcomes_sha256"])

    def test_dejagnu_summary_excludes_worker_shards(self):
        base = self.root / "work/build/gcc/testsuite"
        header = "Running target unix\n"
        footer = "=== gcc Summary ===\n# of expected passes   1\n# of unexpected failures  1\n"
        lines = ["FAIL: repeated\n", "PASS: repeated\n"]
        for sub in ("gcc1", "gcc"):
            p = base / sub / "gcc.sum"
            p.parent.mkdir(parents=True)
            p.write_text(header + "".join(lines) + footer)
        read = RUN["suite_gnu"].reports
        row, = read("sys-devel/gcc", self.root)
        self.assertEqual(row["total"], 2)
        p.write_text(header + "".join(reversed(lines)) + footer)
        self.assertEqual(read("sys-devel/gcc", self.root), [row])
        p.write_text(p.read_text().replace("target unix", "target other"))
        self.assertNotEqual(read("sys-devel/gcc", self.root), [row])
        p.write_text(header + lines[0] + footer)
        self.assertFalse(read("sys-devel/gcc", self.root))

    def test_retest_needs_both_sides_to_run_the_suspect(self):
        retry = RUN["retest_status"]
        a = dict(test_exit=0, tests={"go:foo": "pass"})
        b = dict(test_exit=1, tests={"go:foo": "fail"})
        missing = dict(test_exit=0, tests={})
        self.assertEqual(retry(["go:foo"], a, b), ("bald-failures", ["go:foo"]))
        self.assertEqual(retry(["go:foo"], a, a), ("flaky", []))
        for ref, bald in ((missing, a), (a, missing), (a, dict(b, tests={"go:foo": "skip"}))):
            self.assertEqual(retry(["go:foo"], ref, bald), ("inconclusive", []))
        self.assertEqual(retry(["report 0: more errors"], a, missing), ("inconclusive", []))

    def test_partial_retry_is_inconclusive_even_with_repeated_name(self):
        retry = RUN["retest_status"]
        a = dict(test_exit=0, tests={"foo": "pass"})
        b = dict(test_exit=1, tests={"foo": "fail"})
        for partial in (dict(b, test_exit=137), dict(b, nspawn_exit=2)):
            self.assertEqual(retry(["foo"], a, partial), ("inconclusive", []))

    def test_interrupted_collector_is_not_a_comparison(self):
        check = RUN["collection_error"]
        a = dict(build_exit=0, test_exit=0, nspawn_exit=0)
        self.assertIn("container", check(self.root, "lld", dict(a, nspawn_exit=2)))
        self.assertIn("link", check(self.root, "lld", a))
        (self.root / "end").touch()
        (self.root / "links-lld").mkdir()
        self.assertIsNone(check(self.root, "lld", dict(a, build_exit=1)))
        self.assertIn("test", check(self.root, "lld", a))
        self.path.touch()
        (self.root / "results").mkdir(exist_ok=True)
        self.assertIsNone(check(self.root, "lld", a))
        self.assertIn("test", check(self.root, "lld", a, retry=True))

    def test_retest_drops_stale_structured_results(self):
        script = HERE.joinpath("test-one.sh").read_text()
        func = "save_results() {" + script.split("save_results() {", 1)[1].split("\n}", 1)[0] + "\n}"
        work = self.root / "build"
        (work / "temp/pytest-xml").mkdir(parents=True)
        (work / "stale.trs").touch()
        (work / "temp/pytest-xml/old.xml").touch()
        dest = self.root / "results.2"
        subprocess.run(["bash", "-ec", func + """
            cpv=dev-libs/pkg-1
            touch "$3"
            sleep 0.02
            touch "$1/new.trs"
            truncate -s 21M "$1/temp/pytest-xml/test.xml"
            save_results "$1" "$2" -newer "$3"
        """, "check", work, dest, self.root / "marker"], check=True)
        self.assertEqual(sorted(p.name for p in dest.rglob("*") if p.is_file()), ["new.trs", "test.xml"])

    def test_pytest_eclass_in_other_categories(self):
        cp = "sci-ml/torchvision"
        marker = b"- generated xml file: /var/tmp/portage/pkg/temp/pytest-xml/python3.14-a1.xml -\n"
        text = (b"= 14 failed, 24158 passed, 17904 skipped, 35 deselected, 350 xfailed, "
                b"4177 warnings, 2606 subtests passed in 2514.64s (0:41:54) =\n")
        self.assertEqual(reports(cp, marker + text), [
            {"unit": "pytest results", "fail": 14, "pass": 24158, "skip": 17904,
             "deselected": 35, "xfail": 350, "subtests_passed": 2606}])
        self.assertEqual(adverse(reports(cp, marker + text)), 14)
        self.assertFalse(reports(cp, text))
        self.assertFalse(reports(cp, marker))
        self.assertFalse(reports(cp, marker.replace(b"pytest-xml", b"elsewhere") + text))

    def test_pytest_expected_results(self):
        text = (b"= 16 passed, 1 skipped, 2 xfailed, 3 xpassed, 5 warnings in 61.2s (0:01:01) =\n"
                b"=== 1 failed, 9 passed, 2 errors in 1.0s ===\n")
        a, b = reports("dev-python/example", text)
        self.assertEqual(a, {"unit": "pytest results", "pass": 16, "skip": 1, "xfail": 2, "xpass": 3})
        self.assertEqual(adverse([a]), 0)
        self.assertEqual(adverse([b]), 3)
        self.assertFalse(reports("dev-python/example", b"=== 12 skipped in 0.1s ==="))
        self.assertFalse(reports("dev-python/example", b"=== 1 passed, 5 passed in 1.0s ==="))
        self.assertFalse(reports("dev-python/example", b"=== 1 passed, 2 unknown in 0.1s ==="))

    def test_ruby_units(self):
        data = (b"24 tests, 99 assertions, 0 failures, 0 errors, 2 skips\n"
                b"4 files, 328 examples, 860 expectations, 0 failures, 1 errors, 0 tagged\n")
        a, b = reports("dev-lang/ruby", data)
        self.assertEqual((a["total"], b["total"], adverse([a, b])), (24, 328, 1))
        self.assertNotEqual(a["unit"], b["unit"])

    def test_stable_table_for_missing_reports(self):
        row = dict(package="pkg/x", report=None, fail_both=[], reports_differ=None)
        for arm in ("reference", "bald"):
            TABLE["arm"](row, arm, None, self.path)
        a = TABLE["as_table"]([row])
        TABLE["arm"](row, "bald", {"counts": {"pass": 1}, "seconds": 0.1, "test_exit": 0,
                                  "ctest": dict(passed=1, skipped=0, failed=0, disabled=0,
                                                scheduled=1, standalone=True)}, self.path)
        b = TABLE["as_table"]([row])
        self.assertEqual(a.schema, b.schema)
        self.assertEqual(b.to_pylist()[0]["bald_ctest"]["passed"], 1)

    def test_load_hook_preserves_job_count_and_compile_settings(self):
        script = (HERE / "test-one.sh").read_text()
        hook = script.split("<<'BASHRC' || exit 1\n", 1)[1].split("\nBASHRC\n", 1)[0]
        for opts in ["-j4 -l125", "--load-average=15 -j4", "-j4 -l 4.5", "-j4 --load-average 4"]:
            for phase in ["compile", "test"]:
                output = subprocess.check_output(
                    ["bash", "-ec", 'MAKEOPTS=$1; EBUILD_PHASE=$2\n' + hook + '\nprintf "%s" "$MAKEOPTS"',
                     "bash", opts, phase], text=True)
                self.assertEqual(output.split(), opts.split() if phase == "compile" else ["-j4"])

    def test_summary_whitespace_and_intermediate_commands(self):
        data = (b"Number of tests to perform 2\nRunning command: prog\nRunning command: prog2\n\n"
                b"Number of succesful tests 1\nNumber of failed tests 1\n")
        self.assertEqual(adverse(reports("sci-mathematics/gfan", data)), 1)
        self.assertFalse(reports("sci-mathematics/gfan", data.replace(b"perform 2", b"perform 3")))
        data = b"    Functions      Checks  \n   Success  6  1234\n    Failed  1  9\n"
        row, = reports("dev-libs/mimetic", data)
        self.assertEqual((row["pass"], row["fail"], row["unit"]), (1234, 9, "checks"))
        data = (b" Run Summary:    Type  Total    Ran Passed Failed Inactive\n"
                b"     suites     3  3  n/a    0    0\n"
                b"     tests     50     49     49      0        1\n")
        self.assertEqual(reports("media-sound/xmms2", data)[0]["total"], 49)

    def test_activity_does_not_infer_passes_from_commands(self):
        data = (b"./minitests-c++ > minitests-c++.out\n"
                b"LC_ALL=C uniq -u < minitests-c++.out > minitests-c++.output.x86_64-pc-linux-gnu\n"
                b"test '!' -s minitests-c++.output.x86_64-pc-linux-gnu\n")
        self.assertEqual(reports("dev-libs/ffcall", data), [{"unit": "minitest comparisons", "total": 1}])
        self.assertFalse(reports("dev-libs/ffcall", data.replace(b"test '!'", b"echo")))
        data = b"./check-local a b\nChecking a...\nChecking b...\n"
        self.assertEqual(reports("sys-process/runit", data), [{"unit": "check-local programs", "total": 2}])
        self.assertFalse(reports("sys-process/runit", data.replace(b"Checking b", b"Checking c")))

    def test_gtest_inventory_and_disabled_xml(self):
        root = self.root / "results"
        root.mkdir(exist_ok=True)
        (root / "junit-expected.xml").write_text('<testsuite><testcase name="first"/></testsuite>')
        self.assertFalse(RUN["arm_summary"](self.root, package="media-libs/libaom")["counts"])
        (root / "junit-shard-1.xml").write_text(
            '<testsuite><testcase name="first" classname="a" status="run" result="completed"/>'
            '<testcase name="second" status="notrun" result="suppressed"/>'
            '<testcase name="third" status="disabled"/><testcase name="fourth" status="fail"/></testsuite>')
        self.assertEqual(RUN["arm_summary"](self.root, package="media-libs/libaom")["counts"],
                         {"pass": 1, "skip": 2, "fail": 1})

    def test_greatest_repeated_cases_and_incomplete_output(self):
        cp = "x11-misc/dunst"
        cases = RUN["sr"].script_results
        names = b"* Suite one:\nPASS helper: (1 ticks)\nFAIL helper: mismatch\n* Suite two:\nSKIP helper: optional\n"
        totals = b"Total: 3 tests (99 ticks, 0.1 sec), 5 assertions\nPass: 1, fail: 1, skip: 1.\n"
        self.assertEqual(cases(cp, names + totals), {
            "greatest:one/helper": "pass", "greatest:one/helper#2": "fail", "greatest:two/helper": "skip"})
        self.assertEqual(adverse(reports(cp, totals)), 1)
        self.assertFalse(cases(cp, totals))
        self.assertFalse(cases(cp, names))
        self.assertFalse(cases(cp, names.replace(b"FAIL", b"PASS") + totals))
        self.assertFalse(reports(cp, totals + totals))
        self.assertFalse(reports(cp, totals.replace(b"3 tests", b"2 tests")))
        self.assertFalse(reports(cp, b"Total: 1 test (1 ticks), 0 assertions\nPass: 0, fail: 0, skip: 1.\n"))

    def test_jp2a_case_numbers_and_multiline_errors(self):
        cp = "media-gfx/jp2a"
        cases = RUN["sr"].script_results
        success = b"test ( 1) (size)  OK\n"
        failure = b"test ( 2) (size)  Can't open fixture\nFAILED\n"
        summary = b"Tests OK    : 1 of 2  (50%)\nTests FAILED: 1 of 2  (50%)\n"
        self.assertEqual(cases(cp, success + failure + summary), {"jp2a:1 size": "pass", "jp2a:2 size": "fail"})
        self.assertFalse(cases(cp, success + success + failure + summary))
        self.assertFalse(cases(cp, failure + summary))
        self.assertFalse(cases(cp, success + failure))
        self.assertFalse(cases(cp, success + failure.replace(b"FAILED", b"OK") + summary))

    def test_discount_script_verdicts(self):
        cases = RUN["sr"].script_results
        cp = "app-text/discount"
        good = b"\nheaders ... GOOD\nautomatic links ........ OK\n"
        bad = b"styles: 3 tests; 2 failed/1 passed\n"
        results = {"discount:automatic links": "pass", "discount:styles": "fail"}
        self.assertEqual(cases(cp, good + bad), results)
        self.assertFalse(cases(cp, good + good))
        self.assertFalse(cases(cp, good + bad.replace(b"1 passed", b"2 passed")))
        self.assertFalse(cases(cp, b"other ........ OK\n"))
        self.assertFalse(cases("other/pkg", good + bad))

    def test_pysvn_comparisons(self):
        cases = RUN["sr"].script_results
        cp = "dev-python/pysvn"
        head = b"Info: Comparing test-01.unix.known_good-py3-svn1.14.log\nInfo: Against   test-01.unix.new.log\n"
        good = head + b"Info: Test succeeded\n"
        bad = (head + b"Error: Test failed - test-01.unix.new.log\n").replace(b"-01", b"-09")
        self.assertEqual(cases(cp, bad + good), {"pysvn:test-01.unix": "pass", "pysvn:test-09.unix": "fail"})
        self.assertFalse(cases(cp, good.replace(b"01.unix.new", b"03.unix.new")))
        self.assertFalse(cases(cp, good + good))
        self.assertFalse(cases(cp, head))
        self.assertFalse(cases("other/pkg", good))

    def test_openblas_both_programs_and_non_unit_counts(self):
        raw = (b"./openblas_utest\nTEST 1/2 dot:small [OK]\nTEST 2/2 dot:large [SKIPPED]\n"
               b"RESULTS: 2 tests (1 ok, 0 failed, 1 skipped) ran in 25 ms\n"
               b"./openblas_utest_ext\nTEST 1/1 dot:small [FAIL]\n"
               b"RESULTS: 1 tests (0 ok, 1 failed, 0 skipped)\n"
               b" Test of subprogram number  1             SDOT \n            ----- PASS -----\n"
               b" cblas_dgemm PASSED THE ROW-MAJOR    COMPUTATIONAL TESTS ( 17284 CALLS)\n"
               b" cblas_csymm WAS NOT TESTED\n>>> Completed testing sci-libs/openblas-0.3.34\n")
        cp = "sci-libs/openblas"
        case = RUN["sr"].script_results
        self.assertEqual(case(cp, raw), {"openblas_utest:dot:small": "pass", "openblas_utest:dot:large": "skip",
                                         "openblas_utest_ext:dot:small": "fail"})
        result = reports(cp, raw)
        self.assertEqual(adverse(result), 1)
        self.assertEqual(result[-2:], [{"unit": "BLAS subprogram runs", "pass": 1},
                                      {"unit": "BLAS computational groups", "pass": 1, "calls": 17284}])
        for bad in (raw.replace(b"1/2", b"2/2"), raw.replace(b"dot:large", b"dot:small"),
                    raw.replace(b"SKIPPED", b"OK"), raw.replace(b"2 tests", b"3 tests")):
            self.assertEqual(case(cp, bad), {"openblas_utest_ext:dot:small": "fail"})
        self.assertFalse(case(cp, raw.split(b"RESULTS:")[0]))
        self.assertFalse(case("sci-libs/blas", raw))

    def test_pjproject_groups_keep_real_errors_and_timeouts(self):
        cp = "net-libs/pjproject"
        case = RUN["sr"].script_results
        demo = (b"10:20:30.000 Testing the unit-test framework (basic)\n"
                b"[ 1/2] mock_test [OK] [0.100s]\n[ 2/2] intentional [Err: -123] [0.200s]\n")
        first = (b"10:21:30.000 Performing 1 essential tests\n[ 1/1] os_test [OK] [0.000s]\n"
                 b"10:22:30.000 Unit test statistics for essential tests:\n")
        start = b"10:23:30.000      test.c Performing 4 pjnath tests with 1 worker thread\n"
        tests = (b"[ 1/4] ice_test (arg: 1) [Err: -120] [0.518s]\n"
                 b"[ 2/4] concur_test [OK] [0.091s]\n[ 3/4] concur_test [OK] [0.127s]\n")
        observed = demo + first + demo + start + tests
        self.assertFalse(case(cp, demo))
        self.assertEqual(len(case(cp, observed)), 4)
        self.assertEqual(adverse(reports(cp, observed)), 1)
        self.assertEqual(case(cp, observed)["pjproject:pjnath:ice_test (arg: 1)"], "fail")
        self.assertEqual(reports(cp, observed)[1], {"unit": "completed tests", "suite": "pjnath",
                                                    "total": 3, "pass": 2, "fail": 1, "scheduled": 4})
        self.assertFalse(case(cp, start + tests.replace(b" 3/4", b" 2/4")))
        self.assertFalse(case(cp, start + tests.replace(b" 1/4", b" 1/7")))
        self.assertFalse(case(cp, start + tests + start + tests))
        self.assertFalse(case(cp, tests))

    def test_libspf2_separate_plans_and_todos(self):
        cp = "mail-filter/libspf2"
        first = b"libspf2 TAP parser\n1..1\nok 1 - command\n"
        second = (b"libspf2 TAP many_tdns\n1..4\nnot ok 1 - check\n"
                  b"not ok 2 - bad # TODO issue\nok 3 - good # TODO issue\nok 4 # skip Not a libspf2 test\n")
        rows = reports(cp, first + second)
        self.assertEqual(adverse(rows), 1)
        self.assertEqual(rows[1], {"unit": "TAP checks", "suite": "many_tdns", "total": 4,
                                   "pass": 1, "fail": 1, "skip": 1, "xfail": 1, "todo_pass": 1})
        for bad in (second.replace(b"1..4", b"1..5"), second.replace(b"ok 3", b"ok 2"),
                    second + b"Bail out!\n", second + second):
            self.assertFalse(reports(cp, bad))
        self.assertFalse(reports(cp, b"1..1\nok 1 - command\n"))

    def test_decoder_identifies_comparisons_and_rejects_repeated_runs(self):
        names = RUN["sr"].script_results
        cp = "media-sound/dcadec"
        trace = (b"\ncd test && ./test.sh\ndecoded/dmix_6/multi.wav: OK\n"
                 b"decoded/mono/test_L.wav: FAILED\n")
        self.assertEqual(names(cp, trace), {"dcadec:dmix_6/multi.wav": "pass", "dcadec:mono/test_L.wav": "fail"})
        for bad in (trace + trace, trace[8:], trace + b"decoded/dmix_6/multi.wav: OK\n"):
            self.assertFalse(names(cp, bad))

    def test_stack_flag_needs_the_actual_shell_assertion(self):
        names = RUN["sr"].script_results
        cp = "sys-apps/fix-gnustack"
        trace = (b"\n../tests/gnustacktest.sh\n++ ../fix-gnustack -f bad-gnustack\n+ before=RWX\n"
                 b"++ ../fix-gnustack bad-gnustack\n+ after=RW\n+ rm bad-gnustack\n"
                 b"+ '[' RWX = RWX -a RW = RW ']'\n+ exit 0\n")
        self.assertEqual(names(cp, trace), {"fix-gnustack:remove-executable-stack": "pass"})
        for bad in (trace + trace, trace[:-4], trace.replace(b"after=RW", b"after=RWX")):
            self.assertFalse(names(cp, bad))

    def test_offline_file_source_is_supplemental(self):
        cp = "net-wireless/gr-osmosdr"
        mark = b"PASS gr-osmosdr offline Python file-source integration with 4096 complex samples\n"
        self.assertEqual(reports(cp, mark), [{"unit": "supplemental file-source integrations", "total": 1, "pass": 1}])
        for bad in (mark + mark, b"echo " + mark, mark[:32]):
            self.assertFalse(reports(cp, bad))

    def test_numactl_stops_at_the_first_failed_command(self):
        cases = RUN["sr"].script_results
        cp = "sys-process/numactl"
        steps = b"distance nodemap checkaffinity checktopology tbitmap bind_range".split()
        lines = [b"./../test/" + name + b"\n" for name in steps]
        start = b"\ncd test && ./regress2\n"
        end = b">>> Completed testing sys-process/numactl-2.0.19\n"
        good = start + b"output\n".join(lines)
        bad = start + b"".join(lines[:4]) + b"./../test/checktopology FAILED!!!!\n"
        self.assertEqual(list(cases(cp, good + end).values()), ["pass"] * 6)
        self.assertEqual(list(cases(cp, bad).values()), ["pass"] * 3 + ["fail"])
        self.assertEqual(cases(cp, bad)["regress2:checktopology"], "fail")
        self.assertFalse(cases(cp, good))
        self.assertFalse(cases(cp, start + lines[1] + end))
        self.assertFalse(cases(cp, bad + lines[4]))
        self.assertFalse(cases(cp, bad.replace(b"checktopology FAILED", b"distance FAILED")))
        self.assertFalse(cases("other/pkg", good + end))

    def test_both_calibrators_must_complete(self):
        cp = "x11-apps/xinput_calibrator"
        row = b"Old axis: XYinfo: x.min=1000, x.max=0\n11001021. OK\n"
        ok = b"CalibratorTester\n" + row * 14 + b"\nCalibratorEvdevTester\n" + row * 14
        end = b">>> Completed testing x11-apps/xinput_calibrator-0.8.0\n"
        self.assertEqual(reports(cp, ok + end), [{"unit": "axis configurations", "pass": 28, "fail": 0}])
        self.assertFalse(reports(cp, ok))
        self.assertFalse(reports(cp, ok.replace(row, b"", 1) + end))
        self.assertFalse(reports(cp, ok.replace(b". OK", b". ERROR", 1) + end))
        self.assertFalse(reports(cp, ok.replace(b"Evdev", b"") + end))
        self.assertFalse(reports("other/pkg", ok + end))

    def test_cookbook_caught_exceptions(self):
        cp = "sci-libs/ccfits"
        ok = (b" writeImage() \n writeAscii() \n writeBinary()  \n copyHDU() \n readHeader() \n"
              b" readImage() \n readTable() \n readExtendedSyntax() \n selectRows() \n")
        end = b">>> Completed testing sci-libs/ccfits-2.5\n"
        self.assertEqual(reports(cp, ok + end), [{"unit": "CCfits cookbook", "pass": 1, "fail": 0}])
        self.assertFalse(reports(cp, ok))
        self.assertFalse(reports(cp, ok.replace(b"copyHDU()", b"") + end))
        self.assertFalse(reports("other/pkg", ok + end))
        caught = b" writeImage() \n Fits Exception Thrown by test function \n"
        self.assertEqual(adverse(reports(cp, caught + end)), 1)

    def test_tinytest_skips_are_separate(self):
        cp = "net-vpn/tor"
        ok = b"1605 tests ok.  (37 skipped)\n"
        bad = b"2/7 TESTS FAILED. (4 skipped)\n"
        self.assertEqual(reports(cp, ok + bad), [
            {"unit": "tinytest", "pass": 1605, "fail": 0, "skip": 37},
            {"unit": "tinytest", "pass": 5, "fail": 2, "skip": 4}])
        self.assertEqual(adverse(reports(cp, bad)), 2)
        self.assertFalse(reports(cp, bad.replace(b"2/7", b"8/7")))
        self.assertFalse(reports(cp, b"0 tests ok.  (0 skipped)\n"))
        self.assertFalse(reports("other/pkg", ok))

    def test_explicit_native_outcomes(self):
        cases = RUN["sr"].script_results
        log = (b'sh ./tests.sh\nok     channels=3 "a" <--> "b".\nok     synth size\n'
               b'sox=../../src/sox_ng sh ./check.sh -n\nregression: FAIL\nregression: OK\noptional: VOID\n')
        self.assertEqual(cases("media-sound/sox", log), {
            'sox:channels=3 "a" <--> "b".': "pass", "sox:synth size": "pass",
            "sox:regression": "fail", "sox:optional": "skip"})
        self.assertFalse(cases("media-sound/sox", b"script: OK\n"))
        self.assertEqual(cases("sys-apps/checkpolicy", b"==== Testing local.conf\n==== local.conf success\n"),
                         {"case:local.conf": "pass"})
        self.assertEqual(reports("media-libs/libgig", b"OK (6 tests)\n")[0]["pass"], 6)
        self.assertEqual(reports("sci-calculators/units", b"Checking units\nUnits seems to work\n"),
                         [{"unit": "completed suites", "pass": 1}])
        self.assertFalse(reports("sci-calculators/units", b"Checking units\n"))
        self.assertFalse(reports("media-sound/alsa-scarlett-gui", b"Results: 4 tests, 2 passed, 1 failed\n"))
        log = b'make simple_test\ninput:  "x0"\noutput: "x1"\n'
        self.assertEqual(adverse(reports("media-libs/libdmtx", log)), 1)
        self.assertFalse(reports("media-libs/libdmtx", log.split(b"output:")[0]))

    def test_boron_runs_are_checked_against_completion(self):
        reader = RUN["sr"].script_results
        part = b"make -C test test \nTest: one.b\nTest: two.b\n"
        diff = b"1c1\n< a\n---\n> b\n"
        end = b"make: Leaving directory 'work'\n"
        completed = end + b">>> Completed testing dev-libs/boron-2.1\n"
        self.assertFalse(reader("dev-libs/boron", part))
        self.assertFalse(reader("dev-libs/boron", part + diff + completed))
        self.assertEqual(reader("dev-libs/boron", part + completed),
                         {"boron:one.b": "pass", "boron:two.b": "pass"})
        self.assertEqual(reader("dev-libs/boron", part + diff + end),
                         {"boron:one.b": "pass", "boron:two.b": "fail"})

    def test_execution_evidence_without_per_case_verdicts(self):
        for package, log in [
            ("dev-lang/gforth", b"*** Check successful ***\n*** no performance problems ***\n"),
            ("app-benchmarks/ioping", b"\n./ioping -c 3\n2 requests completed in 10 ms\n"),
            ("net-proxy/squidguard", b"Running test1 with 5 requests..\nsquidGuard handled 5 requests in 1.0 seconds\n"),
            ("dev-util/gperf", b"diff ./x.exp x.out\ncd doc; make check\n>>> Completed testing dev-util/gperf-1\n"),
            ("sci-libs/cholmod", b"./cholmod_simple < ./Matrix/c.tri || exit 1\nnorm(b-Ax)  1e-12\n"),
            ("sys-fs/bees", b"./t >t.txt 2>&1 || (RC=$?; cat t.txt; exit $RC)\n>>> Completed testing sys-fs/bees-1\n"),
            ("sys-apps/install-xattr", b"$(pwd)/checkcopyattrs.sh\n+ ./install-xattr --version\n"),
            ("dev-ml/ocaml-augeas", b"LD_LIBRARY_PATH=. ./test_augeas\n/augeas/context -> 'x'\n"
                                     b"/files/etc/hosts/1\n>>> Completed testing dev-ml/ocaml-augeas-1\n"),
            ("dev-ml/camldbm", b"ocamlrun -I . ./testdbm.byte\nkey 'one' -> data 'un'\n"
                               b"./testdbm.opt\nkey 'one' -> data 'un'\n"),
            ("net-misc/minissdpd", b"./testminissdpd.sh\nConnected to socket\ntouch validateminissdpd\n"
                                   b"./testcodelength\ntouch validatecodelength\n"),
        ]:
            with self.subTest(package=package):
                row, = reports(package, log)
                self.assertGreater(row["total"], 0)
                self.assertNotIn("pass", row)
                self.assertFalse(reports(package, log.splitlines()[0] + b"\n"))

    def test_native_suite_totals_and_anomalies(self):
        sr = RUN["sr"]
        self.assertEqual(sr.reports("dev-util/colm", b"---- cases\n6\n---- failures\n1\n"),
                         [{"unit": "tests", "total": 6, "fail": 1}])
        self.assertEqual(sr.reports("sci-physics/fastjet-contrib", b"2 out of 3 tests passed\n")[0]["fail"], 1)
        log = (b"Any output from any test, unless otherwise noted, indicates a possible anomaly\n"
               b"run-one\n12,13c12\n< 2\n---\n> 3\n99a101\n> 9\nrun-two\n")
        rows = sr.reports("app-shells/bash", log)
        self.assertEqual(rows, [{"unit": "Bash scripts", "total": 2, "diff_scripts": 1,
                                 "scripts_with_diffs": ["run-one"]}])
        self.assertEqual(sr.adverse(rows), 1)
        self.assertFalse(sr.reports("app-shells/bash", b"run-a\n1c1\n< foo\n"))
        log = b"Running test: ./tests/t\n./tests/t.testfile: data\n"
        self.assertEqual(sr.reports("sys-apps/file", log)[0]["total"], 1)
        self.assertFalse(sr.reports("sys-apps/file", log.replace(b"t.testfile", b"s.testfile")))
        log = (b"Run Summary:  Type  Total  Ran Passed Failed Inactive\n"
               b"  suites  3  3 n/a 0 0\n    tests  6  5  4  1  1\n")
        self.assertEqual(sr.reports("net-misc/openrsync", log * 2)[1]["pass"], 4)
        self.assertFalse(sr.reports("net-misc/openrsync", log.replace(b" 6 ", b" 8 ")))

    def test_native_case_formats(self):
        reader = RUN["sr"].script_results
        lua = b"==> Test [1] one: PASS\n==> Test [2] two: FAIL\n"
        self.assertEqual(reader("dev-lua/lua-cjson", lua), {"lua:1:one": "pass", "lua:2:two": "fail"})
        self.assertFalse(reader("dev-lua/lua-cjson", lua.split(b"\n", 1)[1]))
        start = b"parallel --bar ./test.sh {} ::: ../test.nsf  \n"
        self.assertEqual(reader("media-libs/game-music-emu", start + b"0%   test.nsf.out differed\n"),
                         {"audio:test.nsf": "fail"})
        self.assertFalse(reader("media-libs/game-music-emu", b"All checks has been passed!\n"))
        tests = b"Suite: c\n  Test: ascii ...passed\nSuite: utf8\n  Test: ascii ...failed\n"
        self.assertEqual(reader("net-misc/openrsync", tests), {"cunit:c:ascii": "pass", "cunit:utf8:ascii": "fail"})
        for package, line in [("net-libs/miniupnpc", b"testreplyparse/a.xml : passed"),
                              ("dev-libs/lzo", b"Simple compression test passed."),
                              ("media-radio/xastir", b"  2: read: normal         ok")]:
            self.assertEqual(list(reader(package, line).values()), ["pass"])
            self.assertFalse(reader("app-other/unrelated", line))

    def test_editor_qtest_blocks(self):
        cases = RUN["sr"].script_results

        def reader(data):
            return cases("app-office/texstudio", data)

        text = (b'"********* Start testing of EditorTest *********"\n'
                b'"XFAIL  : EditorTest::run(alpha) expected"\n'
                b'"PASS   : EditorTest::run(alpha)"\n'
                b'"FAIL!  : EditorTest::run(alpha) message"\n'
                b'"SKIP   : EditorTest::read() reason"\n'
                b'"Totals: 1 passed, 1 failed, 1 skipped, 0 blacklisted, 5ms"\n'
                b'"********* Finished testing of EditorTest *********"\n')
        self.assertEqual(reader(text), {"qt:EditorTest::run(alpha)#1": "fail",
                                        "qt:EditorTest::run(alpha)#2": "pass",
                                        "qt:EditorTest::read()#1": "skip"})
        self.assertFalse(reader(text.replace(b"1 failed", b"0 failed")))
        self.assertFalse(reader(text.replace(b"Finished", b"Incomplete")))
        raw = text.replace(b'"', b'')
        self.assertFalse(reader(raw))
        self.assertEqual(cases("app-misc/qlcplus", raw), reader(text))
        self.assertFalse(cases("app-misc/qlcplus", raw.replace(b"EditorTest::read", b"Other::read")))
        self.assertFalse(cases("app-misc/qlcplus", raw.replace(b"0 blacklisted", b"1 blacklisted")))
        self.assertEqual(len(cases("app-misc/qlcplus", raw + raw)), 6)

    def test_node_tap_repeated_variants_and_cpp(self):
        data = (b"[ RUN      ] Test.a\n[       OK ] Test.a (2 ms)\n[==========] 1 test from 1 test suite ran.\n"
                b"1..3\nok 1 parallel/name\nok 2 message/b # skip linux\n"
                b"not ok 3 parallel/name # TODO : Fix flaky test\n")
        cases = RUN["sr"].node_cases
        self.assertEqual(cases(data), {"node:parallel/name#1": "fail", "node:parallel/name#2": "pass",
                                       "node:message/b#1": "skip", "cctest:Test.a": "pass"})
        self.assertEqual(cases(data.replace(b"ok 1", b"not ok 1").replace(b"not ok 3", b"ok 3")), cases(data))
        self.assertFalse(cases(data.replace(b"1..3", b"1..4")))
        self.assertFalse(cases(data.replace(b"ok 2", b"ok 1")))

    def test_each_arm_has_its_own_loopback(self):
        from argparse import Namespace
        args = Namespace(timeout=20, root=self.root, jobs=3, load=12, test_linker=self.root / "linkers")
        for store in [None, self.root / "scratch"]:
            cmd = RUN["nspawn_arm"](args, self.root, self.root, store, ["/usr/lib/corpus/test-one.sh"], "")
            self.assertEqual(cmd.count("--private-network"), 1)
            self.assertIn("--resolv-conf=off", cmd)
            self.assertNotIn("--resolv-conf=copy-host", cmd)
            self.assertIn("--setenv=CORPUS_PRIVATE_LOOPBACK=1", cmd)
            self.assertLess(cmd.index("--private-network"), cmd.index("-D"))

    def test_socket_failure_and_repeated_glib_tests(self):
        script = RUN["sr"].script_results
        data = b"Testing clock       PASS\nTesting socket     FAIL (on line 165)\n"
        self.assertEqual(script("net-misc/chrony", data), {"case:clock": "pass", "case:socket": "fail"})
        data = b"TEST: test-parser... (pid=123)\nPASS: test-parser\n"
        self.assertEqual(script("net-libs/loudmouth", data * 2),
                         {"program:test-parser#1": "pass", "program:test-parser#2": "pass"})
        self.assertFalse(script("net-libs/loudmouth", b"PASS: test-parser\n"))

    def test_silent_regression_mismatches(self):
        reader = RUN["sr"].script_results
        data = (b"\nTests:\nChecking one...\n1c2,3\n> a\n*** FAIL ***\nChecking two...\n"
                b">>> Completed testing dev-util/splint-3.1\n")
        self.assertEqual(reader("dev-util/splint", data), {"comparison:one": "fail", "comparison:two": "pass"})
        self.assertFalse(reader("dev-util/splint", data.split(b">>>")[0]))
        data = b"Util: OK\nJID: 4 test(s) failed\nJID: OK\n"
        self.assertEqual(reader("net-libs/gloox", data * 3), {"group:Util": "pass", "group:JID": "fail"})
        data = b"testing world1\nworld1: difference with -type-check true \n"
        self.assertEqual(adverse(reports("dev-lang/mlton", data)), 1)
        self.assertFalse(reports("dev-lang/mlton", b"unrelated diff\n"))

    def test_worker_failures_and_summary_counts(self):
        raw = (b'./runtest1.sh\nsummary: 3 failed, 7 succeeded, executed in 10.91s\n'
               b' * The "failed" tally is from xjobs and NOT from the test suite.\n')
        items = reports("sys-process/xjobs", raw)
        self.assertEqual(items[0]["nonzero_jobs"], 3)
        self.assertEqual(adverse(items), 0)
        self.assertEqual(reports("dev-libs/xxhash", b"OK. (passes 49948 tests)")[0]["pass"], 49948)
        self.assertEqual(adverse(reports("dev-scheme/stklos", b"Number of tests: 12 (OK: 11 Error: 1)")), 1)

    def test_octave_interrupted_before_summary(self):
        cp = "sci-mathematics/octave"
        data = (b"  test.m ... pass    3/7   [ 0.1s / 0.1s]\n    FAIL    2\n   REGRESSION 1\n"
                b"    (missing feature) SKIP    5\n    (reported bug) XFAIL   1\n"
                b"  directory/long.tst  pass    1/1\n")
        partial = reports(cp, data + b"  publish/publish.tst ...element number 1 undefined\n"
                          b"Contents of test/fntests.log:\n" + data)
        self.assertEqual(partial, [{"unit": "Octave tests", "total": 13, "files": 2, "partial": True,
                                    "pass": 4, "skip": 5, "fail": 2, "regression": 1, "xfail": 1}])
        self.assertEqual(adverse(partial), 3)
        self.assertFalse(reports(cp, data.replace(b"3/7", b"3/8")))
        self.assertFalse(reports(cp, b"  skip.m ... pass 0/0\n    (missing feature) SKIP    5\n"))
        result = reports(cp, data + b"\nFailure Summary:\n" + data + b"\nSummary:\n\n  PASS     4\n"
                         b"  FAIL      2\n  REGRESSION    1\n  XFAIL (reported bug)  1\n"
                         b"  SKIP (missing feature)   4\n  SKIP (run-time condition)    1\n")
        self.assertEqual(result, [{"unit": "Octave tests", "total": 13,
                                   "pass": 4, "skip": 5, "fail": 2, "regression": 1, "xfail": 1}])

    def test_gnucobol_and_palp(self):
        raw = (b"  1: basic help     ok\n  2: standard   expected failure (f.at:24)\n"
               b"  3: extensions  skipped (f.at:54)\n  4: CALL   FAILED (e.at:51)\n"
               b"ERROR: 3 tests were run,\n2 failed (1 expected failure).\n1 tests were skipped.\n")
        items = reports("dev-lang/gnucobol", raw)
        self.assertEqual(adverse(items), 1)
        self.assertEqual(items[0]["failures"], ["4"])
        self.assertFalse(reports("dev-lang/gnucobol", raw.replace(b"  2:", b"  1:")))
        self.assertFalse(reports("dev-lang/gnucobol", raw.replace(b"3 tests", b"4 tests")))
        self.assertEqual(RUN["sr"].script_results("sci-mathematics/palp", b"Checking f -x... PASS\n"),
                         {"case:f -x": "pass"})

    def test_program_calls_and_missing_comparisons(self):
        raw = (b"examples/test_lwt_unit\nOK\nexamples/test_lwt_unit.opt\nOK\n"
               b">>> Completed testing dev-ml/ocurl-1\n")
        self.assertEqual(reports("dev-ml/ocurl", raw), [{"unit": "test program calls", "total": 2}])
        self.assertFalse(reports("dev-ml/ocurl", raw.split(b">>>")[0]))
        self.assertFalse(reports("dev-ml/ocurl", b"make examples/test_lwt_unit\n"))
        raw = (b"perl performtest.pl --nasm=../nasm *.asm\nCan't compare at one/v1 file stdout\n"
               b"Can't compare at one/v1 file a.bin\n")
        result = reports("dev-lang/nasm", raw)[0]
        self.assertEqual((result["missing_comparisons"], result["total"]), (2, 1))
        self.assertNotIn("pass", result)
        raw = b"Checking f -x... SKIP (unknown)\nChecking f -y... FAIL\n"
        self.assertEqual(RUN["sr"].script_results("sci-mathematics/palp", raw),
                         {"case:f -x": "skip", "case:f -y": "fail"})

    def test_package_specific_reports_and_empty_recipes(self):
        raw = b"  Testing group ........ ok\n  Testing group ........ failed\n"
        self.assertEqual(adverse(reports("dev-libs/openpace", raw)), 1)
        self.assertFalse(reports("dev-libs/other", raw))
        data = b"1 failed individual tests with THRESHOLD 0.001000 on 462 individual tests\n"
        self.assertEqual(adverse(reports("sys-apps/haveged", data)), 1)
        self.assertFalse(reports("sys-apps/haveged", data.replace(b"462", b"0")))
        for raw in (b"Sourced 0 Test Files.\n", b"# Unit tests go here. None currently.\n*** ALL TESTS PASSED ***"):
            self.path.write_bytes(raw)
            self.assertEqual(TABLE["evidence"]({"test_exit": 0}, self.path)[0], "empty")
            self.assertEqual(TABLE["evidence"]({"test_exit": 0, "counts": {"pass": 1}}, self.path)[0], "named")

    def test_independent_execution_units(self):
        raw = (b"./qrdemo < ../Matrix/demo.mtx || exit 1\n./qrsimple < ../Matrix/demo.mtx || exit 1\n"
               b">>> Completed testing sci-libs/spqr-2\n")
        self.assertEqual(reports("sci-libs/spqr", raw), [{"unit": "matrix runs", "total": 2,
                                                          "programs": 2, "matrices": 1}])
        self.assertFalse(reports("sci-libs/spqr", raw.split(b">>>")[0]))
        rows = reports("app-admin/sudo", b"sample: 17 tests run, 0 errors, 100% success rate\n"
                       b"other: 2 tests run, 1 errors, 50% success rate\n")
        self.assertEqual(sum(r["total"] for r in rows), 19)
        self.assertEqual(adverse(rows), 1)
        self.assertEqual(rows[1]["suite"], "sample")
        # A repeat of the same label can be a new failure.
        a = dict(unit="calls", total=2, fail=1, failures=["one"])
        b = dict(unit="calls", total=2, fail=2, failures=["one", "one"])
        self.assertEqual(extra_failures([a], [b]), ["report 0: one"])
        self.assertEqual(extra_failures([a], [{**b, "failures": ["one"]}]), ["report 0: more errors"])

    def test_nim_keeps_backend_and_options(self):
        parse = RUN["sr"].script_results
        raw = (b"PASS: tests/x.nim c --mm:orc ( 2.61 sec)\nSKIP: tests/x.nim cpp --mm:refc\n"
               b"FAIL: tests/x.nim c --mm:refc ( 1.07 sec)\nFAILURE! total: 3 passed: 1 skipped: 1 failed: 1\n")
        cases = parse("dev-lang/nim", raw)
        self.assertEqual(cases, {"case:tests/x.nim c --mm:orc": "pass", "case:tests/x.nim cpp --mm:refc": "skip",
                                 "case:tests/x.nim c --mm:refc": "fail"})
        self.assertEqual(cases, parse("dev-lang/nim", raw.replace(b"2.61", b"4.5")))
        self.assertFalse(parse("some/other", raw))

    def test_failures_in_test_inputs_do_not_count(self):
        message = b"Subject: Autoresponse failed\n\nAutoresponse test 2 failed\nEOF\n"
        cmd = b"diff -U 3 ./testsuite.mailbot.txt testsuite.diff\n"
        done = b">>> Completed testing mail-filter/maildrop-3.3.0\n"
        self.assertFalse(reports("mail-filter/maildrop", message + done))
        self.assertFalse(reports("mail-filter/maildrop", message + cmd))
        self.assertEqual(reports("mail-filter/maildrop", message + cmd + done),
                         [{"unit": "test program calls", "total": 1}])

    def test_ctags_separate_counters(self):
        lines = (b"  #passed: 23\n  #FIXED: 2\n\tparser/example\n  #FAILED (broken args.ctags?): 0\n"
                 b"  #FAILED (unexpected-exit-status): 1\n  #FAILED (unexpected-output): 0\n"
                 b"  #TIMED-OUT (10s): 1\n  #skipped (features): 2\n  #skipped (languages): 3\n"
                 b"  #known-bugs: 7\n")
        rows = reports("dev-util/ctags", lines)
        self.assertEqual(adverse(rows), 2)
        self.assertEqual(rows[0]["pass"], 23)
        self.assertEqual(rows[0]["skip"], 5)
        self.assertFalse(reports("dev-util/ctags", lines.split(b"  #known-bugs")[0]))

    def test_ounit_completed_count(self):
        messages = b"Cases: 42.\nTried: 42.\nErrors: 0.\nFailures: 1.\nSkip: 2.\nTodo: 0.\nTimeout: 0."
        prefix = b"2026-01-01T10:00:00+00:00 localhost#00 I: "
        report = b"\n".join(prefix + s for s in messages.splitlines())
        self.assertEqual(adverse(reports("dev-ml/ocaml-sha", report)), 1)
        self.assertFalse(reports("dev-ml/ocaml-sha", report.replace(b"Tried: 42", b"Tried: 35")))

    def test_completed_and_declared_cases(self):
        msg = b'Running 1 test case...\nt.cpp(3): Leaving test case "Check"; testing time: 23us\n'
        self.assertFalse(reports("dev-embedded/libftdi", msg))
        self.assertEqual(reports("dev-embedded/libftdi", msg + b"*** No errors detected\n")[0]["pass"], 1)
        self.assertFalse(reports("dev-ml/ocamlbuild", b"[SKIPPED] foo requires something\n"))
        self.assertEqual(reports("dev-ml/ocamlbuild", b"[SKIPPED] foo\n[PASSED] bar\n")[0]["skip"], 1)
        self.assertEqual(reports("media-libs/libxmp", b"Testing ........ pass\n")[0]["pass"], 1)
        self.assertEqual(reports("sci-libs/fftw", b"   FFTW threaded transforms passed a few tests!\n"),
                         [{"unit": "pass messages", "pass": 1}])
        self.assertEqual(reports("dev-libs/libvterm", b"** t/01.test **\n"), [])
        self.assertEqual(reports("dev-libs/libvterm", b"** t/01.test **\n>>> Completed testing dev-libs/libvterm-2\n"),
                         [{"unit": "test files", "total": 1}])

    def test_named_script_results_and_duplicate_errors(self):
        from suite_reports import script_results
        t = (b"[0012_example / 0.02s] ==== Test 0012_example PASSED ====\n"
             b'### Test "0012_example (sub:123)" failed at x.c:14:xyz\n'
             b'### Test "0012_example" failed at x.c:14:xyz\n')
        self.assertEqual(script_results("dev-libs/librdkafka", t), {"case:0012_example": "fail"})
        self.assertEqual(script_results("sys-libs/talloc", b"test: a\nsuccess: a\nfailure: a [\n"),
                         {"case:a": "fail"})
        self.assertEqual(script_results("sys-cluster/lmod", b"passed R 1.204 rt/test/arg  \n"),
                         {"case:rt/test/arg": "pass"})

    def test_freecad_keeps_cli_and_gui_separate(self):
        cp = "media-gfx/freecad"
        cli = b" * /work/build/bin/FreeCADCmd --run-test 0 --set-config x\nRan 696 tests in 90.284s\n\nOK (skipped=1)\n"
        gui = b" * /work/build/bin/FreeCAD --run-test 0\nRan 764 tests in 2.62e+02s\n\nOK\n"
        self.assertEqual(reports(cp, cli + gui), [
            {"unit": "unittest results", "suite": "FreeCADCmd", "total": 696, "skip": 1},
            {"unit": "unittest results", "suite": "FreeCAD", "total": 764}])
        self.assertFalse(reports(cp, gui + gui))
        self.assertFalse(reports(cp, gui.replace(b"2.62e+02s", b"2.62e+s")))
        self.assertFalse(reports(cp, gui.split(b"\n", 1)[1]))

    def test_unittest_multiple_outcomes(self):
        raw = (b"Ran 8 tests in 0.027s\n\n"
               b"FAILED (failures=1, errors=2, skipped=2, expected failures=1, unexpected successes=1)\n")
        rows = reports("dev-python/lib", raw)
        self.assertEqual(adverse(rows), 4)
        self.assertEqual(rows[0]["total"], 8)
        self.assertNotIn("pass", rows[0])
        self.assertFalse(reports("dev-python/lib", raw.replace(b"FAILED", b"OK")))
        self.assertFalse(reports("dev-python/lib", b"Ran 1 test in 1.0s\n\nOK (skipped=1)\n"))
        self.assertFalse(reports("dev-python/lib", raw.replace(b"errors=2", b"something=7")))

    def test_cython_shards(self):
        first = b"Ran 6213 tests in 2316.897s\n\nFAILED (errors=2, skipped=1)\nFAILED (2/4)\n"
        second = b"Ran 4349 tests in 2578.031s\n\nOK (skipped=24)\n"
        rows = reports("dev-python/cython", first + second)
        self.assertEqual(rows, reports("dev-python/cython", second + first))
        self.assertEqual(adverse(rows), 2)
        self.assertEqual([r["total"] for r in rows], [4349, 6213])
        self.assertFalse(reports("dev-python/pygame", first + second))

    def test_go_top_level_cases(self):
        from suite_streams import go
        data = (b'{"Action":"pass","Package":"example.net/data","Test":"TestInput/child"}\n'
                b'{"Action":"fail","Package":"example.net/data","Test":"TestInput"}\n'
                b'{"Action":"pass","Package":"example.net/data","Test":"TestInput"}\n'
                b'{"Action":"skip","Package":"example.net/other","Test":"TestInput"}\n'
                b'{"Action":"pass","Package":"example.net/data"}\n'
                b'{"Action":"run","Package":"example.net/data","Test":"TestPending"}\n'
                b'{"Action":"fail","Package":"example.net/data","Test":\n')
        self.assertEqual(go(data), ({}, []))
        self.assertEqual(go(b"go test -count=1 -json ./...\n" + data)[0],
                         {"go:example.net/data:TestInput": "fail", "go:example.net/other:TestInput": "skip"})

    def test_long_log(self):
        self.path.write_bytes(b"x" * 2000001 + b"\nSummary: 9 tests, 1 failures\n")
        self.assertEqual(len(tail(self.path)), 2000000)
        self.assertEqual(adverse(reports("app-editors/kakoune", tail(self.path))), 1)

    def test_missing_or_unrelated_named_results_do_not_mask_phase(self):
        arm = dict(tests={"bar": "pass"}, test_exit=0)
        self.assertEqual(RUN["bald_only"](arm, dict(tests={}, test_exit=1)), ["<phase>"])


if __name__ == "__main__":
    unittest.main()
