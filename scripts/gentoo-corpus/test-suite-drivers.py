#!/usr/bin/env python3
"""Check the evidence required before accepting an upstream driver result."""
import unittest

from suite_reports import adverse, reports, script_results


class Drivers(unittest.TestCase):
    def test_highlight_requires_explicit_script_verdicts(self):
        prefix = b"../highlight-test-suite-" + b"c" * 40 + b"/"
        log = (b"<span>OK</span>\n" + prefix + b"org/syntax_test_a-&-b.org OK\n"
               + prefix + b"cpp/syntax_test_b.cpp FAILED\n" + prefix + b"nim/syntax_test_c.nim\n")
        self.assertEqual(script_results("app-text/highlight", log),
                         {"highlight:org/syntax_test_a-&-b.org": "pass", "highlight:cpp/syntax_test_b.cpp": "fail"})
        self.assertFalse(script_results("other/pkg", log))
        self.assertFalse(script_results("app-text/highlight", log + log))
        self.assertFalse(script_results("dev-ml/mew_vi", b"inline-test-runner alias test/runtest-test\n"))

    def test_lua_requires_complete_scripts_per_implementation(self):
        begin = b" * lua5-1: running lua_src_test\n"
        runs = {
            "lpeg": b"General tests for LPeg library\nLPeg 1.1.0\ntesting 're' module\nOK\n",
            "luafilesystem": b"LuaFileSystem 1.9.0\n.............Ok!\n",
            "compat53": b"testing utf8...\nutf8... OK\nstring... OK\ntable... OK\ntests PASSED\n",
            "lua-utf8": b"OK\ntesting utf8 library\n+\nOK\ntesting pattern matching\n+\n+\nOK\n",
        }
        for pkg, body in runs.items():
            with self.subTest(pkg=pkg):
                cp = "dev-lua/" + pkg
                raw = begin + body
                self.assertEqual(script_results(cp, raw), {"lua:lua5-1": "pass"})
                self.assertEqual(script_results(cp, raw + raw.replace(b"lua5-1", b"luajit")),
                                 {"lua:lua5-1": "pass", "lua:luajit": "pass"})
                self.assertFalse(script_results(cp, raw + raw))
                self.assertFalse(script_results(cp, raw[:-3]))
                self.assertFalse(script_results(cp, body))

    def test_parser_driver_runs_the_debug_and_fast_binaries(self):
        cp = "net-libs/http-parser"
        unit = b"./test_g\nhttp_parser v2.9.4\nresponses okay\nrequests okay\n"
        run = unit + unit.replace(b"test_g", b"test_fast")
        self.assertEqual(script_results(cp, run), {"http-parser:test_g": "pass", "http-parser:test_fast": "pass"})
        self.assertFalse(script_results(cp, unit + unit))
        self.assertFalse(script_results(cp, run[:-9]))
        self.assertFalse(script_results(cp, run.replace(b"responses okay", b"", 1)))

    def test_archive_smoke_tests(self):
        examples = {
            "lzop": (b" * compressing config.status to test\ntesting config.status.lzo OK\n", "pass", 1),
            "advancecomp": (b"".join(b" %d %d 40%% /work/temp/advancecomp-2.6.tar.gz\n %d %d 40%%\n"
                                      % (n, n - 1, n, n - 1) for n in range(10, 5, -1)), "total", 5),
            "zpaq": (b"./zpaq add archive.zpaq zpaq\n0.02 seconds (all OK)\n"
                     b"./zpaq extract archive.zpaq zpaq -to zpaq.new\n0.01 seconds (all OK)\n"
                     b"cmp zpaq zpaq.new\n", "total", 1),
        }
        files = b"".join(b"./pigz -kf%s pigz.c ; ./pigz -t pigz.c.%s\n" % (a, b) for a, b in
                         ((b"", b"gz"), (b"b 32", b"gz"), (b"p 1", b"gz"), (b"z", b"zz"), (b"K", b"zip")))
        lengths = b""
        for prefix in (0, 1):
            for n in range(prefix, 4):
                cmd = (b'(printf "w" | gzip ; printf "%s")' if prefix else b'printf "%s"') % b"xyz"[:n]
                lengths += cmd + b" | ./pigz -cdf | wc -c | test \x60cat\x60 -eq %d\n" % (n + prefix)
        examples["pigz"] = (files + lengths + b"compress -f < pigz.c | ./unpigz | cmp - pigz.c\n", "total", 13)
        for pkg, (body, key, n) in examples.items():
            with self.subTest(pkg=pkg):
                name = "app-arch/" + pkg
                end = b">>> Completed testing " + name.encode() + b"-1.0\n"
                row, = reports(name, body + end)
                self.assertEqual(row[key], n)
                self.assertFalse(reports(name, end + body))
                self.assertFalse(reports(name, body))
                self.assertFalse(reports(name, body.split(b"\n", 1)[1] + end))
                self.assertFalse(reports(name, body + end + end))

    def test_bmake_requires_the_comparison_summary(self):
        start = b"#      test  a\n#      test  b.c\n"
        def read(suffix):
            return script_results("dev-build/bmake", start + suffix)
        self.assertEqual(read(b""), {})
        self.assertEqual(read(b"Failed tests: unknown\n"), {})
        self.assertEqual(read(b"Failed tests: b.c\n"), {"bmake:a": "pass", "bmake:b.c": "fail"})
        self.assertEqual(read(start + b"All tests passed\n"), {})
        self.assertEqual(read(b"All tests passed\n"), {"bmake:a": "pass", "bmake:b.c": "pass"})

    def test_snowball_checks_each_plan(self):
        text = b"1..1\nok - errors/one\n1..1\nnot ok - syntax/two\n"
        self.assertEqual(script_results("dev-libs/snowball-stemmer", text),
                         {"snowball:errors/one": "pass", "snowball:syntax/two": "fail"})
        self.assertEqual(script_results("dev-libs/snowball-stemmer", text.replace(b"1..1", b"1..2")), {})
        self.assertEqual(script_results("dev-libs/snowball-stemmer", text.replace(b"1..1", b"1..0", 1)), {})

    def test_package_specific_verdicts(self):
        for cp, line, expected in (
            ("dev-libs/mxml", b"String test passed!\nFile descriptor test failed!\n",
             {"mxml:String": "pass", "mxml:File descriptor": "fail"}),
            ("dev-ml/camlzip", b"Gzip 1: passed\nZip 4: failed\n", {"camlzip:Gzip 1": "pass", "camlzip:Zip 4": "fail"}),
            ("app-misc/abduco", b"Running test detached: false OK\nRunning dvtm test: SKIPPED\n",
             {"abduco detached: false": "pass", "abduco:dvtm": "skip"}),
        ):
            self.assertEqual(script_results(cp, line), expected)
            self.assertEqual(script_results(cp, line * 2), {})
            self.assertEqual(script_results("other/pkg", line), {})
        self.assertEqual(script_results("app-misc/abduco", b"Running dvtm test: SKIPPED\n"), {})

    def test_cunit_programs(self):
        table = (b"Run Summary: Type Total Ran Passed Failed Inactive\n"
                 b"  suites 1 1 n/a 0 0\n  tests 11 8 7 1 3\n")
        for cp in ("net-mail/cyrus-imapd", "app-misc/mosquitto"):
            self.assertEqual(adverse(reports(cp, table * 2)), 2)
            self.assertEqual(reports(cp, table)[0]["skip"], 3)
            self.assertFalse(reports(cp, table.replace(b"8 7", b"8 6")))
        title = b"Testing CUnit internals...\n"
        stats = b"  Total Number of Assertions: 80\n     Successes: 76\n     Failures: 4\n"
        self.assertFalse(reports("dev-util/cunit", stats))
        self.assertEqual(adverse(reports("dev-util/cunit", title + stats)), 4)
        self.assertFalse(reports("dev-util/cunit", title + stats.replace(b"76", b"77")))

    def test_regression_counts(self):
        row = b"209 tests failed, 49 tests skipped, 5 tests passed\nTotal skipped tests: 69\n"
        self.assertEqual(reports("net-proxy/haproxy", row), [
            {"unit": "VTest cases", "fail": 209, "skip": 49, "pass": 5, "total": 263}])
        self.assertFalse(reports("net-proxy/haproxy", b"0 tests failed, 49 tests skipped, 0 tests passed\n"))
        row = (b"Regression test successful: no errors in 3 tests (0 not found).\n"
               b"Regression test FAILED: 2 errors in 1 tests total (0 not found).\n")
        got = reports("sci-geosciences/gpsd", row)
        self.assertEqual((len(got), adverse(got)), (2, 2))
        self.assertEqual([x["total"] for x in got], [3, 1])
        self.assertFalse(reports("sci-geosciences/gpsd", row.replace(b"0 not found", b"1 not found")))
        quiet = b"Regression test test/daemon/polarx2.log successful\n"
        got = reports("sci-geosciences/gpsd", quiet * 2 + row)
        self.assertEqual((got[-1]["pass"], adverse(got)), (2, 2))
        self.assertFalse(reports("sci-geosciences/gpsd", b"Processing test/daemon/polarx2.log\n"))

    def test_library_drivers_require_completion(self):
        for cp, start, end in (
            ("media-libs/Field3D", b"Running 92 test cases...\n", b"*** No errors detected\n"),
            ("sci-libs/blis", b"Running test_libblis.x with output redirected to 'output.testsuite'\n",
             b"check-blistest.sh: All BLIS tests passed!\n"),
        ):
            self.assertFalse(reports(cp, start))
            self.assertFalse(reports(cp, end))
            self.assertTrue(reports(cp, start + end))
        row = b"---->\tTests checks succeeded: 12/13\t\t FAILED\n"
        self.assertEqual(adverse(reports("media-libs/vidstab", row)), 1)
        self.assertFalse(reports("media-libs/vidstab", row.replace(b"FAILED", b"PASSED")))

    def test_boost_waits_for_status(self):
        line = b" * Running tests in: /work/boost/libs/context/test ...\n"
        self.assertEqual(script_results("dev-libs/boost", line), {})
        self.assertEqual(script_results("dev-libs/boost", line + b" [ !! ]\n"), {"boost:context": "fail"})
        self.assertEqual(script_results("dev-libs/boost", line + b" [ ok ]\n"), {"boost:context": "pass"})
        self.assertEqual(script_results("dev-libs/boost", (line + b" [ ok ]\n") * 2), {})

    def test_ksh_driver(self):
        log = (b"test pty(shcomp) begins at 2026-01-02+12:10:30\n"
               b"test alias(shcomp) passed at 2026-01-02+12:12:22 [ 49 tests 0 errors ]\n"
               b"test pty(shcomp) failed at 2026-01-02+12:12:24 with exit code 1 [ 62 tests 1 error ]\n"
               b"test empty(shcomp) passed at 2026-01-02+12:12:25 [ 0 tests 0 errors ]\n")
        self.assertEqual(script_results("app-shells/ksh", log),
                         {"shtests:alias(shcomp)": "pass", "shtests:pty(shcomp)": "fail"})

    def test_mercury_counts_groups_once(self):
        log = (b"PASSED ALL TESTS in group1 in grade asm_fast.gc\n"
               b"FAILED TEST valid/dummy in grade asm_fast.gc\n"
               b"FAILED tests in valid in grade asm_fast.gc\n")
        self.assertEqual(script_results("dev-lang/mercury", log),
                         {"mmake:asm_fast.gc/group1": "pass", "mmake:asm_fast.gc/valid": "fail"})

    def test_clients(self):
        self.assertEqual(script_results("app-containers/lxc", b" * Running ./lxc-test-list\n"), {})
        self.assertEqual(script_results("app-containers/lxc", b" * ./lxc-test-list passed\n"),
                         {"lxc:lxc-test-list": "pass"})
        log = b"#01 Build: PASSED\n#02 Release: FAILED\n"
        self.assertEqual(script_results("dev-libs/hiredis", log), {"hiredis:01": "pass", "hiredis:02": "fail"})
        self.assertEqual(script_results("dev-libs/hiredis", log.replace(b"#02", b"#03")), {})

    def test_cabal_suite_both_markers(self):
        start = b"Test suite sample: RUNNING...\n"
        end = b"Test suite sample: FAIL\n"
        self.assertEqual(script_results("dev-haskell/example", end), {})
        self.assertEqual(script_results("dev-haskell/example", start + end), {"cabal:sample": "fail"})
        self.assertEqual(script_results("dev-haskell/example", start + end.replace(b"sample", b"other")), {})
        self.assertEqual(script_results("dev-haskell/example", (start + end) * 2), {})

    def test_libmaa_requires_the_matching_subdirectory_and_verdict(self):
        cp = "dev-libs/libmaa"
        line = b"test ===> tests/prm\nTesting /work/libmaa/tests/prm... \n      succeeded\n"
        self.assertEqual(script_results(cp, line), {"mkc:prm": "pass"})
        self.assertEqual(script_results(cp, line.replace(b"succeeded", b"failed")), {"mkc:prm": "fail"})
        errors = line.replace(b"prm", b"err").replace(
            b"      succeeded", b"/tmp/m: line 1: 42 Aborted   (core dumped) /work/errtest 7 >err.log\n      succeeded")
        self.assertEqual(script_results(cp, errors), {"mkc:err": "pass"})
        self.assertFalse(script_results(cp, errors.replace(b"succeeded", b"")))
        for bad in (line + line, line.replace(b"prm", b"err", 1), line.split(b"succeeded")[0]):
            self.assertFalse(script_results(cp, bad))

    def test_tcc_expected_rejections_are_successes(self):
        package = "dev-lang/tcc"
        checks = b"Test 1 succeeded as expected\n Test 2 failed as expected\nFailed negative test 3\n"
        self.assertFalse(script_results(package, checks))
        checks = b"------------ btest ------------\n" + checks
        self.assertEqual(script_results(package, checks),
                         {"tcc:btest:1": "pass", "tcc:btest:2": "pass", "tcc:btest:3": "fail"})
        self.assertFalse(script_results(package, checks + checks))

    def test_json_parser_ignores_file_probes(self):
        cp = "dev-libs/json-parser"
        row = b"valid-0014.json\nstring comparison on line 217 succeeded\nstring comparison on line 218 failed\n"
        self.assertEqual(script_results(cp, row), {"json:string:217": "pass", "json:string:218": "fail"})
        self.assertFalse(script_results(cp, b"invalid-0000.json\n"))
        self.assertFalse(script_results(cp, row + row))

    def test_alex_requires_all_generated_variants_and_success(self):
        cp = "dev-haskell/alex"
        programs = b"./lexer.n.bin\n./lexer.i.bin\n./lexer.g.bin\n./lexer.d.bin\n"
        end = b">>> Completed testing dev-haskell/alex-3.5.4.2\n"
        self.assertEqual(script_results(cp, programs + end), {"alex:lexer." + c: "pass" for c in "nigd"})
        for bad in (programs, end + programs, programs.replace(b".g.", b".n.") + end, programs[14:] + end):
            self.assertFalse(script_results(cp, bad))

    def test_levmar_requires_the_solution_and_minimization_report(self):
        cp = "sci-libs/levmar"
        row = (b"Results for Meyer's (reformulated) problem:\nLevenberg-Marquardt returned 209 in 209 iter, reason 2\n"
               b"Solution: 2.481778 6.181346 3.502236 \n\nMinimization info:\n"
               b"1308.25 8.79459e-05 1.10429e-07 1.55759e-32 16868.2 209 2 273 21 210 \n")
        self.assertEqual(reports(cp, row), [{"unit": "lmdemo numerical examples", "total": 1}])
        for bad in (row + row, row[:-6], row.replace(b"6.181346", b"nan"), b"undefined symbol: dgeqrf_"):
            self.assertFalse(reports(cp, bad))

    def test_scm_requires_separate_verdicts(self):
        cp = "dev-scheme/scm"
        block = b"\n(+ 1 1)  ==> 2\nPassed all tests\n"
        row = b"./scm -fr4rstest.scm -e'(test-sc4)(test-cont)(test-delay)(gc)'" + block
        row += b";testing scheme 4 functions;" + block + b";testing continuations;" + block
        row += b";testing DELAY and FORCE;" + block
        self.assertEqual(reports(cp, row), [{"unit": "SCM test groups", "pass": 4}])
        for bad in (row[:-2], row.replace(b"continuations", b"scheme 4 functions"), block * 4):
            self.assertFalse(reports(cp, bad))

    def test_gauche_combines_results_and_aborts(self):
        cp = "dev-scheme/gauche"
        row = b"Total: 39829 tests, 39826 passed,     1 failed,     2 aborted.\n"
        self.assertEqual(reports(cp, row), [
            {"unit": "Gauche tests", "total": 39829, "pass": 39826, "fail": 1, "error": 2}])
        self.assertEqual(adverse(reports(cp, row)), 3)
        for bad in (row + row, row.replace(b"39826", b"39829"), row[:-2]):
            self.assertFalse(reports(cp, bad))

    def test_emacs_counts_only_the_final_ert_summary(self):
        cp = "app-editors/emacs"
        detail = b"Ran 45 tests, 0 results as expected, 41 unexpected, 4 skipped (12.00 sec)\n"
        total = b"Files examined: 545\nRan 8586 tests, 8223 results as expected, 41 unexpected, 322 skipped\n"
        self.assertEqual(reports(cp, detail + total), [
            {"unit": "ERT tests", "total": 8586, "as_expected": 8223, "fail": 41, "skip": 322}])
        self.assertEqual(adverse(reports(cp, total)), 41)
        for bad in (detail, total + total, total.replace(b"8223", b"8222"), total.split(b"\n", 1)[1]):
            self.assertFalse(reports(cp, bad))

    def test_text_tools_count_work_at_the_reported_level(self):
        examples = [
            ("lowdown", b"bmake -j2 regress\nregress/a.md\nregress/diff/b.md -> regress/diff/c.md\n",
             b">>> Completed testing app-text/lowdown-3.2.1\n", {"unit": "regression inputs", "total": 2}),
            ("crf++", b"\nCRF++: Yet Another CRF Tool Kit\nDone!0.03 s\nNumber of sentences: 45\nDone!0.15 s\n",
             b">>> Completed testing app-text/crf++-0.58\n", {"unit": "training runs", "total": 1}),
            ("tokyodystopia", b"LD_LIBRARY_PATH=.:/lib  ./tcqtest write casket 50000\nok\n",
             b"# Checking completed.\n", {"unit": "test commands", "total": 1, "pass": 1}),
            ("hyperestraier", b"LD_LIBRARY_PATH=.:/lib  ./estmttest regression casket\n"
             b"./estmttest: INFO: # finished successfully: elapsed time: 0h 0m 1s\n",
             b"# Checking completed.\n", {"unit": "estmttest commands", "total": 1, "pass": 1}),
        ]
        for name, run, end, result in examples:
            cp = "app-text/" + name
            with self.subTest(cp=cp):
                self.assertEqual(reports(cp, run + end), [result])
                self.assertFalse(reports(cp, run))
                self.assertFalse(reports(cp, end))
        self.assertFalse(reports("app-text/tokyodystopia", b"ok\n# Checking completed.\n"))

    def test_berkeley_queue(self):
        text = (b"Loaded 42 records: 2 in serial, 40 in parallel.\n"
                b"Process 0: 2 commands executed in 00:01\n"
                b"Process 1: 40 commands executed in 01:59\n"
                b"Checking output from ALL.OUT.0 ...  done.\n"
                b"Checking output from ALL.OUT.1 ...  done.\n"
                b"Regression tests succeeded.\n")
        self.assertEqual(reports("sys-libs/db", text),
                         [{"unit": "regression commands", "total": 42, "result": "PASS"}])
        for bad in (text.replace(b"OUT.1", b"OUT.0"), text.replace(b"42", b"41"),
                    text.replace(b"40 commands", b"41 commands"), text.replace(b"succeeded", b"failed"),
                    text.replace(b"Process 0", b"Process 1"), text + text):
            self.assertFalse(reports("sys-libs/db", bad))

    def test_tasty(self):
        start = b"Test suite doc: RUNNING...\n"
        cases = b"  First:   OK (0.01s)\n  Second: FAIL\n"
        end = b"1 out of 2 tests failed (1.22s)\nTest suite doc: FAIL\n"
        failed = start + cases + end
        passed = start + cases.replace(b"FAIL", b"OK") + b"All 2 tests passed (1s)\nTest suite doc: PASS\n"
        cp = "dev-haskell/example"
        self.assertEqual(reports(cp, failed), [
            {"unit": "Tasty cases", "suite": "doc", "total": 2, "pass": 1, "fail": 1}])
        both = reports(cp, failed + passed.replace(b"doc", b"cli"))
        self.assertEqual([r["pass"] for r in both], [1, 2])
        self.assertEqual(adverse(both), 1)
        self.assertEqual(script_results(cp, failed), {"cabal:doc": "fail"})
        for raw in (start + end, cases + end, failed + failed, start + cases + end.replace(b"doc", b"cli"),
                    failed.replace(b"out of 2", b"out of 3"), failed.replace(b"doc: FAIL", b"doc: PASS"),
                    failed.replace(b"Second: FAIL", b"Second: OK"), start + start + cases + end):
            self.assertFalse(reports(cp, raw))

    def test_phpt_counts(self):
        log = (b"Number of tests :     4                 1\n"
               b"Tests skipped   :     3 ( 75.0%) --------\nTests warned    :     0 (  0.0%) (  0.0%)\n"
               b"Tests failed    :     1 ( 25.0%) (100.0%)\nTests passed    :     0 (  0.0%) (  0.0%)\n"
               b"---------------------------------------------------------------------\nTime taken      : 0.117 seconds\n")
        package = "dev-php/example"
        self.assertEqual(adverse(reports(package, log)), 1)
        self.assertEqual(reports(package, log.replace(b":     4", b":     5")), [])
        self.assertEqual(reports(package, log.replace(b" 4  ", b" 3  ").replace(b" 1", b" 0")), [])

    def test_curb_early_exits(self):
        package = "dev-ruby/curb"
        header = b"Loaded suite /usr/lib/rake/rake_test_loader\nStarted\n"
        early = b"Skipping fiber scheduler test (Async gem not available)\n"
        failure = b"Failure: test_case(TestCurbHelpers)\n"
        self.assertEqual(reports(package, header + early), [])
        self.assertEqual(reports(package, failure), [])
        result, = reports(package, header + failure + early)
        self.assertTrue(result["partial"])
        self.assertNotIn("total", result)
        self.assertEqual(result["failures"], ["test_case(TestCurbHelpers)"])
        summary = (b"4 tests, 8 assertions, 1 failures, 0 errors, 0 pendings, 1 omissions, 0 notifications\n")
        result, = reports(package, header + failure + early + summary)
        self.assertEqual((result["fail"], result["total"], result["skip"], result["missing_async"]), (1, 4, 1, 1))
        self.assertNotIn("partial", result)

    def test_interrupted_curb_summary(self):
        text = (b"Loaded suite /usr/lib/rake/rake_test_loader\nStarted\n"
                b"SignalException: SIGTERM (SignalException)\n"
                b"186 tests, 677 assertions, 3 failures, 0 errors, 0 pendings, 3 omissions, 0 notifications\n")
        result, = reports("dev-ruby/curb", text)
        self.assertTrue(result["partial"])
        self.assertEqual(result["total"], 186)
        self.assertNotIn("pass", result)

    def test_compact_summaries(self):
        run = b"Running test case: 001.txt\n"
        summary = b"1 tests executed, 0 successful, 1 failed.\n"
        self.assertEqual(reports("app-misc/boxes", summary), [])
        self.assertEqual(adverse(reports("app-misc/boxes", b"\n" + run + summary)), 1)
        self.assertEqual(reports("app-misc/boxes", b"\n" + run + summary.replace(b"0 successful", b"1 successful")), [])
        self.assertEqual(reports("app-text/recode", b"Summary: 486 good tests in 2.81 seconds.\n")[0]["pass"], 486)
        self.assertEqual(adverse(reports("dev-erlang/fast_tls", b"  Failed: 4.  Skipped: 0.  Passed: 6.\n")), 4)

    def test_cpputest_ignored(self):
        log = b"OK (5 tests, 3 ran, 10 checks, 1 ignored, 1 filtered out, 29 ms)\n"
        report, = reports("media-libs/roc-toolkit", log)
        self.assertEqual((report["pass"], report["skip"]), (3, 2))
        self.assertEqual(reports("media-libs/roc-toolkit", log.replace(b"3 ran", b"2 ran")), [])

    def test_validation_known_failures(self):
        log = (b"KO: out of 7 tests, 4 passed, 3 failed\n"
               b"\t2 of them are known to fail\n\t1 tests were disabled\n")
        self.assertEqual(adverse(reports("sys-devel/smatch", log)), 1)
        self.assertEqual(reports("sys-devel/smatch", log.replace(b"2 of", b"4 of")), [])

    def test_tdb(self):
        end = b"testsuite returned 0\n"
        self.assertEqual(reports("sys-libs/tdb", end), [])
        python = b"Running Python test with /usr/bin/python3.14: python/tests/simple.py\npython testsuite returned 1\n"
        results = reports("sys-libs/tdb", b"...tdb1-run-example\n" + end + python)
        self.assertEqual([r["result"] for r in results], ["PASS", "FAIL"])

    def test_draw(self):
        package = "sci-libs/opencascade"
        start = b"Running tests (total 25 test cases)...\n"
        end = b"Total cases: 1 BAD, 2 FAILED, 3 IMPROVEMENT, 12 OK, 7 SKIPPED\n"
        report, = reports(package, start + end * 2)
        self.assertEqual(report["total"], 25)
        self.assertEqual(adverse([report]), 2)
        self.assertEqual(reports(package, start + end + end.replace(b"2 FAILED", b"1 FAILED")), [])
        start = b"Running tests (total 3 test cases)...\n"
        lines = b"CASE a b A1: BAD (known problem)\nCASE a b A2: FAILED (error)\nCASE a b A3: OK\n"
        end = b"Total cases: 1 BAD, 1 FAILED, 0 IMPROVEMENT, 1 OK, 0 SKIPPED\n"
        self.assertEqual(reports(package, start + lines + end)[0]["failures"], ["a b A2"])
        for bad in (lines[lines.index(b"\n")+1:], lines + lines,
                    lines.replace(b"A2", b"A1"), lines.replace(b"OK", b"BAD")):
            self.assertNotIn("failures", reports(package, start + bad + end)[0])

    def test_archive_driver_requires_real_work(self):
        start = b"\n#####  testing extraction\n"
        end = b"\n#####  testing unzipsfx (self-extractor)\n#####  testing complete.\n"
        self.assertEqual(reports("app-arch/unzip", start + end), [])
        self.assertTrue(reports("app-arch/unzip", start + b"inflating: notes" + end))
        commands = b"\n./bzip2 -x" * 6 + b"\n"
        pairs = b"".join(b"cmp sample%d.%s sample%d.%s\n" % (i, a, i, b)
                         for a, b in ((b"bz2", b"rb2"), (b"tst", b"ref")) for i in (1, 2, 3))
        self.assertEqual(reports("app-arch/bzip2", pairs), [])
        self.assertEqual(reports("app-arch/bzip2", commands + pairs), [{"unit": "file comparisons", "total": 6}])


if __name__ == "__main__":
    unittest.main()
