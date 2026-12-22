"""Read the outcomes recorded by specific package test drivers.

The unit is the level at which the driver gives a verdict. A failed
library suite, for instance, can contain many individual failing checks.
"""
from __future__ import annotations

from collections import Counter
import re


def lua_suites(package: str, text: bytes) -> dict[str, str]:
    # Treat a script as one suite, without counting individual plus
    # signs, printed examples or timing lines as test cases.
    markers = {
        "dev-lua/lpeg": (rb"^General tests for LPeg library$", rb"^testing 're' module\nOK$"),
        "dev-lua/luafilesystem": (rb"^LuaFileSystem \d+\.\d+\.\d+$", rb"^\.+Ok!$"),
        "dev-lua/compat53": (rb"^testing utf8\.\.\.$", rb"^utf8\.\.\. OK$", rb"^string\.\.\. OK$",
                             rb"^table\.\.\. OK\ntests PASSED$"),
        "dev-lua/lua-utf8": (rb"^OK\ntesting utf8 library$", rb"^OK\ntesting pattern matching$",
                             rb"^(?:\+\n)+OK$"),
    }
    if package not in markers:
        return {}
    parts = re.split(rb"^ \* ([\w.-]+): running lua_src_test\n", text, flags=re.M)
    verdicts = {}
    for runtime, output in zip(parts[1::2], parts[2::2], strict=True):
        key = "lua:" + runtime.decode("ascii")
        if key in verdicts:
            return {}
        for marker in markers[package]:
            match = re.search(marker, output, re.M)
            if not match:
                return {}
            output = output[match.end():]
        verdicts[key] = "pass"
    return verdicts


def named(package: str, text: bytes) -> dict[str, str]:
    def results(prefix: str, rows: list[tuple[bytes, bytes]]) -> dict[str, str]:
        names = {prefix + name.decode("ascii"): "pass" if verdict == b"pass" else "fail"
                 for name, verdict in rows}
        return names if len(names) == len(rows) else {}

    if package.startswith("dev-lua/"):
        return lua_suites(package, text)
    if package == "app-text/highlight":
        rows = re.findall(rb"^\.\./highlight-test-suite-[a-f0-9]{40}/"
                          rb"([\w.+-]+/syntax_test_[\w.+&-]+) (OK|FAILED)$", text, re.M)
        return results("highlight:", [(path, b"pass" if status == b"OK" else b"fail") for path, status in rows])
    if package == "net-libs/http-parser":
        sections = re.split(rb"^\./(test_g|test_fast)\n", text, flags=re.M)
        if sorted(sections[1::2]) != [b"test_fast", b"test_g"]:
            return {}
        for part in sections[2::2]:
            if (not part.startswith(b"http_parser v")
                    or re.findall(rb"^(responses|requests) okay$", part, re.M) != [b"responses", b"requests"]):
                return {}
        return results("http-parser:", [(exe, b"pass") for exe in sections[1::2]])
    if package == "dev-libs/libmaa":
        # A later target can fail to link after earlier comparisons ran.
        # The err suite deliberately exercises err_internal in two
        # subprocesses. Only its final comparison supplies a verdict.
        entries = re.findall(rb"^test ===> tests/([\w-]+)\nTesting /[^\n]+/tests/\1\.\.\. *\n"
                             rb"(?:/[^\n]{1,2048} Aborted +(?:\(core dumped\) )?/[^\n ]+/errtest [78] [^\n]*\n){0,2}"
                             rb" +(succeeded|failed) *$", text, re.M)
        return results("mkc:", [(n, b"pass" if v == b"succeeded" else b"fail") for n, v in entries])
    if package == "dev-lang/tcc" and re.search(rb"^-+ btest -+$", text, re.M):
        # Both outcomes are successes when the bounds-checking
        # driver explicitly confirms they matched its expectation.
        ok = re.findall(rb"^[ \t]*Test ([1-9]\d{0,6}) (?:succeeded|failed) as expected$", text, re.M)
        bad = re.findall(rb"^[ \t]*Failed (?:positive|negative) test ([1-9]\d{0,6})$", text, re.M)
        return results("tcc:btest:", [(n, b"pass") for n in ok] + [(n, b"fail") for n in bad])
    if package == "dev-libs/json-parser":
        # The test also prints filenames before trying to open them.
        # That includes one nonexistent sentinel per input family.
        entries = re.findall(rb"^string comparison on line ([1-9]\d{0,6}) (succeeded|failed)$", text, re.M)
        return results("json:string:", [(n, b"pass" if v == b"succeeded" else b"fail") for n, v in entries])
    if package == "dev-haskell/alex":
        # The tests/Makefile %.run recipe executes each generated
        # program and propagates its exit. Require all four variants
        # and a successful return from the enclosing build.
        parts = re.split(rb"^>>> Completed testing dev-haskell/alex-\S+$", text, flags=re.M)
        if len(parts) == 2:
            entries = re.findall(rb"^\./(\w{1,160})\.([ngid])\.bin$", parts[0], re.M)
            if entries and len(entries) == 4 * len({n for n, _ in entries}):
                return results("alex:", [(n + b"." + variant, b"pass") for n, variant in entries])
    if package == "dev-libs/boost":
        # The ebuild prints Running tests in for each library, then
        # ends its status line once b2 returns. Progress alone is ambiguous.
        entries = re.findall(rb"^ \* Running tests in: /\S+/libs/([\w.-]+)/test \.\.\.\n"
                             rb" \[ (ok|!!) \]$", text, re.M)
        return results("boost:", [(name, b"pass" if code == b"ok" else b"fail") for name, code in entries])
    if package == "app-shells/ksh":
        entries = re.findall(rb"^test ([\w.()+-]+) (passed|failed) at [0-9+:-]+"
                             rb"(?: with exit code \d+)? \[ ([1-9]\d{0,7}) tests? (\d{1,8}) errors? \]$", text, re.M)
        return results("shtests:", [(name, b"pass" if code == b"passed" and int(errors) == 0 else b"fail")
                                   for name, code, _, errors in entries])
    if package == "dev-lang/mercury":
        entries = re.findall(rb"^(PASSED ALL TESTS|FAILED tests) in ([\w./-]+) in grade ([\w.-]+)$", text, re.M)
        return results("mmake:", [(grade + b"/" + name, b"pass" if code == b"PASSED ALL TESTS" else b"fail")
                                 for code, name, grade in entries])
    if package == "app-containers/lxc":
        entries = re.findall(rb"^ \* \./(lxc-test-[\w-]+) (passed|failed)$", text, re.M)
        return results("lxc:", [(name, code[:4]) for name, code in entries])
    if package == "dev-libs/hiredis":
        # The client library can finish a number of local tests before
        # failing to reach a server. Keep the completed checks.
        entries = re.findall(rb"^#(\d{1,4}) [^\n]+: (PASSED|FAILED)$", text, re.M)
        if all(int(n) == i for i, (n, _) in enumerate(entries, 1)):
            return results("hiredis:", [(n, code[:4].lower()) for n, code in entries])
    if package == "dev-build/bmake":
        # The comparison loop lists only the outputs that differ. A
        # missing footer leaves all the earlier recipe lines undecided.
        started = re.findall(rb"^# +test +([\w.-]+)$", text, re.M)
        end = re.findall(rb"^(?:All tests passed|Failed tests: ([\w.-]+(?: +[\w.-]+)*))$", text, re.M)
        if len(end) == 1 and started:
            failed = set(end[0].split())
            if failed.issubset(started):
                return results("bmake:", [(n, b"fail" if n in failed else b"pass") for n in started])
    if package == "dev-libs/snowball-stemmer":
        # These TAP plans have unnumbered cases and repeat the plan
        # for each group. Check each group independently.
        plans = re.split(rb"^1\.\.(\d{1,5})$", text, flags=re.M)[1:]
        cases = []
        for count, body in zip(plans[::2], plans[1::2], strict=True):
            entries = re.findall(rb"^(not )?ok - ((?:syntax|errors)/[\w.-]+)$", body, re.M)
            if len(entries) != int(count):
                return {}
            cases.extend((name, b"fail" if failed else b"pass") for failed, name in entries)
        return results("snowball:", cases)
    if package == "dev-ml/camlzip":
        entries = re.findall(rb"^((?:Gzip|Zip) \d+|Zlib): (passed|failed)$", text, re.M)
        return results("camlzip:", [(name, code[:4]) for name, code in entries])
    if package == "dev-libs/mxml":
        entries = re.findall(rb"^(Stdio file|String|File descriptor) test (passed|failed)!$", text, re.M)
        return results("mxml:", [(name, code[:4]) for name, code in entries])
    if package == "app-misc/abduco":
        entries = re.findall(rb"^Running test((?: attached| detached)?: [\w-]+) (OK|FAIL(?:ED)?)$", text, re.M)
        cases = results("abduco", [(name, b"pass" if code == b"OK" else b"fail") for name, code in entries])
        if cases and re.search(rb"^Running dvtm test: SKIPPED$", text, re.M):
            cases["abduco:dvtm"] = "skip"
        return cases
    if package.startswith("dev-haskell/"):
        entries = re.findall(rb"^Test suite ([\w.-]+): (PASS|FAIL)$", text, re.M)
        starts = re.findall(rb"^Test suite ([\w.-]+): RUNNING\.\.\.$", text, re.M)
        if sorted(starts) == sorted(name for name, _ in entries):
            return results("cabal:", [(name, code.lower()) for name, code in entries])
    return {}


def tasty(text: bytes) -> list[dict]:
    """Keep Tasty case totals separate from the enclosing Cabal suite verdict."""
    starts = list(re.finditer(rb"^Test suite ([\w.-]+): RUNNING\.\.\.$", text, re.M))
    stops = list(re.finditer(rb"^Test suite ([\w.-]+): (PASS|FAIL)$", text, re.M))
    if len(starts) != len(stops) or len({m[1] for m in starts}) != len(starts):
        return []
    out = []
    previous = -1
    for start, stop in zip(starts, stops):
        if not previous < start.start() < stop.start() or start[1] != stop[1]:
            return []
        block = text[start.end():stop.start()]
        previous = stop.end()
        match = re.search(rb"^(?:All ([1-9]\d{0,7}) tests passed|"
                          rb"([1-9]\d{0,7}) out of ([1-9]\d{0,7}) tests failed)"
                          rb" \(\d+(?:\.\d+)?s\)\n\Z", block, re.M)
        if not match:
            continue
        total, fail = int(match[1] or match[3]), int(match[2] or 0)
        cases = re.findall(rb"^ +[^\n]+: +(OK|FAIL)(?: \(\d+(?:\.\d+)?s\))?$", block, re.M)
        if len(cases) == total and cases.count(b"FAIL") == fail and (stop[2] == b"FAIL") == bool(fail):
            out.append({"unit": "Tasty cases", "suite": start[1].decode("ascii"),
                        "total": total, "pass": total - fail, "fail": fail})
    return out


def php(text: bytes) -> list[dict]:
    """The two totals from PHP are all selected cases and cases that ran."""
    pattern = (rb"^Number of tests *: +(\d{1,8}) +(\d{1,8}) *\n"
               rb"Tests skipped *: +(\d{1,8}) +\([^\n]*\n"
               rb"Tests warned *: +(\d{1,8}) +\([^\n]*\n"
               rb"Tests failed *: +(\d{1,8}) +\([^\n]*\n"
               rb"Tests passed *: +(\d{1,8}) +\([^\n]*\n"
               rb"-{5,}\nTime taken *: +[\d.]+ seconds?$")
    out = []
    for m in re.finditer(pattern, text, re.M):
        total, ran, skip, warned, failed, passed = map(int, m.groups())
        if ran and total == skip + ran and ran == warned + failed + passed:
            out.append({"unit": "PHPT cases", "total": total, "pass": passed, "skip": skip,
                        "fail": failed, "warnings": warned})
    return out


def curb(text: bytes) -> list[dict]:
    # Test::Unit counts five early returns as successes when the
    # optional Async gem is missing. Keep those separate from omissions.
    if not re.search(rb"^Loaded suite /\S+/rake_test_loader\nStarted$", text, re.M):
        return []
    missing = text.count(b"Skipping fiber scheduler test (Async gem not available)")
    pattern = (rb"^(\d{1,7}) tests, (\d{1,9}) assertions, (\d{1,7}) failures, (\d{1,7}) errors, "
               rb"(\d{1,7}) pendings, (\d{1,7}) omissions, (\d{1,7}) notifications$")
    matches = re.findall(pattern, text, re.M)
    failures = re.findall(rb"^Failure: (test_\w+\(TestCurb\w+\))$", text, re.M)
    if not matches:
        # A timeout can follow genuine failure records. Neither a
        # start line nor a message that tests were skipped is enough.
        if failures:
            return [{"unit": "Test::Unit failure records", "partial": True, "fail": len(failures),
                     "failures": sorted(name.decode() for name in failures)}]
        return []
    if len(matches) != 1:
        return []
    total, checks, failed, errors, pending, skipped, notices = map(int, matches[0])
    if not (total > skipped + pending + missing and checks) or failed + errors > total:
        return []
    row = {"unit": "Test::Unit cases", "total": total, "assertions": checks, "fail": failed, "error": errors,
           "pending": pending, "skip": skipped, "missing_async": missing, "notifications": notices}
    # Test::Unit can print normal-looking counts from its signal handler.
    if re.search(rb"^SignalException: SIG\w+ \(SignalException\)$", text, re.M):
        row["partial"] = True
    if failures and len(failures) == failed:
        row["failures"] = sorted(name.decode() for name in failures)
    return [row]


def berkeley_db(text: bytes) -> list[dict]:
    """Reconcile the Tcl queue with every worker and its checked output."""
    plan = re.findall(rb"^Loaded (\d{1,8}) records: (\d{1,8}) in serial, (\d{1,8}) in parallel\.$", text, re.M)
    if len(plan) != 1 or text.count(b"\nRegression tests succeeded.\n") != 1:
        return []
    total, serial, parallel = map(int, plan[0])
    workers = re.findall(rb"^Process (\d{1,5}): (\d{1,8}) commands executed in \d+:\d+$", text, re.M)
    checked = re.findall(rb"^Checking output from ALL\.OUT\.(\d{1,5}) \.\.\. +done\.$", text, re.M)
    commands = {int(i): int(n) for i, n in workers}
    if (total and total == serial + parallel and commands.get(0) == serial
            and len(workers) == len(commands) == len(checked)
            and set(commands) == set(map(int, checked)) == set(range(len(workers)))
            and sum(commands.values()) == total):
        return [{"unit": "regression commands", "total": total, "result": "PASS"}]
    return []


def text_tools(package: str, text: bytes) -> list[dict]:
    # These make targets give results at different levels. In particular
    # one Lowdown input can expand to many output-format comparisons.
    if package == "app-text/lowdown":
        paths = re.findall(rb"^regress/[\w./,+-]+(?: -> regress/[\w./,+-]+)?$", text, re.M)
        if (paths and len(set(paths)) == len(paths)
                and re.search(rb"^(?:b?make\b[^\n]* regress *|--- regress ---)$", text, re.M)
                and b"\n>>> Completed testing app-text/lowdown-" in text):
            return [{"unit": "regression inputs", "total": len(paths)}]
    if package == "app-text/crf++":
        # Training and prediction are demonstrations. The test scripts
        # print predictions but do not compare them against expected values.
        n = text.count(b"\nCRF++: Yet Another CRF Tool Kit\n")
        trained = re.findall(rb"^Number of sentences: [1-9]\d*$", text, re.M)
        finished = re.findall(rb"^Done!\d+\.\d+ s$", text, re.M)
        if (n and len(trained) == n and len(finished) == 2 * n
                and b"\n>>> Completed testing app-text/crf++-" in text):
            return [{"unit": "training runs", "total": n}]
    if text.count(b"\n# Checking completed.\n") == 1:
        if package == "app-text/tokyodystopia":
            jobs = re.findall(rb"^LD_LIBRARY_PATH=\S+ +\./(tcq|tcw|dyst|lapu)test \w+ ", text, re.M)
            if jobs and len(jobs) == len(re.findall(rb"^ok$", text, re.M)):
                return [{"unit": "test commands", "total": len(jobs), "pass": len(jobs)}]
        if package == "app-text/hyperestraier":
            jobs = re.findall(rb"^LD_LIBRARY_PATH=\S+ +\./estmttest (wicked|regression) ", text, re.M)
            done = re.findall(rb"^\./estmttest: INFO: (?:# )?finished successfully: elapsed time: ", text, re.M)
            if jobs and len(jobs) == len(done):
                return [{"unit": "estmttest commands", "total": len(done), "pass": len(done)}]
    return []


def archive_checks(package: str, text: bytes) -> list[dict]:
    # Echoed commands alone do not prove execution. Require both the
    # relevant work and the package's completion line in the same phase.
    complete = rb"^>>> Completed testing " + re.escape(package.encode()) + rb"-[0-9][\w.+-]*$"
    parts = re.split(complete, text, flags=re.M)
    if len(parts) != 2:
        return []
    text = parts[0]
    if package == "app-arch/lzop":
        if b"compressing config.status to test\n" in text and b"\ntesting config.status.lzo OK\n" in text:
            return [{"unit": "lzop integrity tests", "pass": 1}]
    if package == "app-arch/zpaq":
        steps = re.findall(rb"^(?:\./zpaq (?:add|extract) archive\.zpaq zpaq(?: -to zpaq\.new)?|"
                           rb"[\d.]+ seconds \(all OK\)|cmp zpaq zpaq\.new)$", text, re.M)
        if (len(steps) == 5 and steps[0] == b"./zpaq add archive.zpaq zpaq"
                and steps[2] == b"./zpaq extract archive.zpaq zpaq -to zpaq.new"
                and steps[4] == b"cmp zpaq zpaq.new" and all(steps[i].endswith(b"(all OK)") for i in (1, 3))):
            return [{"unit": "zpaq round trips", "total": 1}]
    if package == "app-arch/advancecomp":
        # A smoke test exercises five compression levels in succession.
        runs = re.findall(rb"^ +([1-9]\d{0,14}) +([1-9]\d{0,14}) +(\d{1,5})% "
                          rb"(/[^\n ]+/temp/advancecomp-[\w.+-]+\.tar\.gz)\n +\1 +\2 +\3%$", text, re.M)
        if (len(runs) == 5 and len({r[3] for r in runs}) == 1
                and all(left[1] == right[0] for left, right in zip(runs, runs[1:]))):
            return [{"unit": "advdef compression levels", "total": len(runs)}]
    if package == "app-arch/pigz":
        files = re.findall(rb"^\./pigz -kf(?:b 32|p 1|z|K)? pigz\.c ; \./pigz -t pigz\.c\.(gz|zip|zz)$", text, re.M)
        lengths = re.findall(rb'^(?:\(printf "w" \| gzip ; )?printf "[xyz]*"\)? \| \./pigz -cdf \| '
                             rb'wc -c \| test \x60cat\x60 -eq ([0-4])$', text, re.M)
        if (files == [b"gz", b"gz", b"gz", b"zz", b"zip"]
                and lengths == [b"0", b"1", b"2", b"3", b"2", b"3", b"4"]
                and b"\ncompress -f < pigz.c | ./unpigz | cmp - pigz.c\n" in text):
            return [{"unit": "pigz checks", "total": len(files) + len(lengths) + 1}]
    return []


def reports(package: str, text: bytes) -> list[dict]:
    if package in {"app-arch/lzop", "app-arch/zpaq", "app-arch/advancecomp", "app-arch/pigz"}:
        return archive_checks(package, text)
    if package == "sci-libs/levmar":
        # Gentoo runs lmdemo as its test. A completed numerical
        # example establishes execution, without a test verdict.
        number = rb"[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?"
        example = (rb"^Results for Meyer's \(reformulated\) problem:\n"
                   rb"Levenberg-Marquardt returned \d+ in \d+ iter, reason \d+\n"
                   rb"Solution: (?:" + number + rb" +){2}" + number + rb" *\n\nMinimization info:\n"
                   rb"(?:" + number + rb" +){9}" + number + rb" *$")
        if len(re.findall(example, text, re.M)) == 1:
            return [{"unit": "lmdemo numerical examples", "total": 1}]
    if package == "dev-scheme/scm":
        # The R4RS runner prints a verdict for each group of checks.
        cmd = rb"^\./scm -fr4rstest\.scm -e'\(test-sc4\)\(test-cont\)\(test-delay\)\(gc\)'"
        sections = re.split(cmd, text, flags=re.M)
        if len(sections) != 2:
            return []
        parts = re.split(rb"^;testing (scheme 4 functions|continuations|DELAY and FORCE); *$", sections[1],
                         flags=re.M)
        if (parts[1::2] == [b"scheme 4 functions", b"continuations", b"DELAY and FORCE"]
                and all(len(re.findall(rb"^Passed all tests$", block, re.M)) == 1
                        and b" ==> " in block for block in parts[::2])):
            return [{"unit": "SCM test groups", "pass": 4}]
    if package == "dev-scheme/gauche":
        # The separate Automake files describe the bundled collector.
        summary = re.findall(rb"^Total: +(\d{1,9}) tests, +(\d{1,9}) passed, +"
                             rb"(\d{1,9}) failed, +(\d{1,9}) aborted\.$", text, re.M)
        if len(summary) == 1:
            total, passed, failed, aborted = map(int, summary[0])
            if total and total == passed + failed + aborted:
                return [{"unit": "Gauche tests", "total": total, "pass": passed, "fail": failed, "error": aborted}]
    if package == "app-editors/emacs":
        # ERT prints per-file summaries as well. Only the aggregate
        # follows "Files examined" and has no timestamp.
        summary = re.findall(rb"^Files examined: [1-9]\d{0,6}\nRan (\d{1,8}) tests, "
                             rb"(\d{1,8}) results as expected, (\d{1,8}) unexpected, (\d{1,8}) skipped$",
                             text, re.M)
        if len(summary) == 1:
            total, expected, unexpected, skipped = map(int, summary[0])
            if total > skipped and total == expected + unexpected + skipped:
                # Expected failures are part of expected results.
                return [{"unit": "ERT tests", "total": total, "as_expected": expected,
                         "fail": unexpected, "skip": skipped}]
    if package.startswith("app-text/") and (rows := text_tools(package, text)):
        return rows
    if package == "sys-libs/db":
        return berkeley_db(text)
    if package.startswith("dev-haskell/"):
        return tasty(text)
    if package == "dev-util/cunit" and re.search(rb"^Testing CUnit internals\.\.\.$", text, re.M):
        m = re.search(rb"^ +Total Number of Assertions: +(\d{1,9})\n"
                      rb" +Successes: +(\d{1,9})\n +Failures: +(\d{1,9})$", text, re.M)
        if m:
            total, passed, failed = map(int, m.groups())
            if total and total == passed + failed:
                return [{"unit": "CUnit assertions", "total": total, "pass": passed, "fail": failed}]
    if package == "media-libs/Field3D":
        starts = re.findall(rb"^Running ([1-9]\d{0,6}) test cases\.\.\.$", text, re.M)
        if len(starts) == 1 and re.search(rb"^Running [0-9]+ test cases\.\.\.\n.*^\*\*\* No errors detected$",
                                          text, re.M | re.S):
            return [{"unit": "Boost.Test cases", "total": int(starts[0]), "result": "PASS"}]
    if package == "net-proxy/haproxy":
        # This is the summary for cases handed to VTest. HAProxy can
        # separately skip files for unavailable build features.
        m = re.search(rb"^(\d{1,7}) tests failed, (\d{1,7}) tests skipped, (\d{1,7}) tests passed$", text, re.M)
        if m:
            failed, skipped, passed = map(int, m.groups())
            if failed + passed:
                return [{"unit": "VTest cases", "total": failed + skipped + passed,
                         "fail": failed, "skip": skipped, "pass": passed}]
    if package == "sci-geosciences/gpsd":
        # One invocation may report multiple errors for a single test.
        runs = re.findall(rb"^Regression test (?:successful: no errors in ([1-9]\d{0,6}) tests|"
                          rb"FAILED: ([1-9]\d{0,6}) errors in ([1-9]\d{0,6}) tests total) \(0 not found\)\.$", text, re.M)
        out = [{"unit": "GPS regression tests", "total": int(good or total), "error": int(errors or b"0")}
               for good, errors, total in runs]
        # With -q a successful single-file invocation omits the subtotal.
        # The same file can be tested repeatedly and in parallel.
        files = re.findall(rb"^Regression test test/[\w./+-]+ successful$", text, re.M)
        if files:
            out.append({"unit": "GPS single-file comparisons", "total": len(files), "pass": len(files)})
        return out
    if package == "media-libs/vidstab":
        m = re.search(rb"^---->[ \t]+Tests checks succeeded: (\d{1,6})/([1-9]\d{0,5})[ \t]+(PASSED|FAILED)$", text, re.M)
        if m:
            passed, total = int(m[1]), int(m[2])
            if passed <= total and (passed == total) == (m[3] == b"PASSED"):
                return [{"unit": "checks", "total": total, "pass": passed, "fail": total - passed}]
    if package == "sci-libs/blis" and re.search(rb"^Running test_libblis\.x with output redirected to 'output\.testsuite'$",
                                                text, re.M):
        if re.search(rb"^check-blistest\.sh: All BLIS tests passed!$", text, re.M):
            return [{"unit": "BLIS suites", "total": 1, "result": "PASS"}]
    if package == "dev-ruby/curb":
        return curb(text)
    if package.startswith("dev-php/"):
        return php(text)
    if package == "app-misc/boxes":
        m = re.search(rb"^(\d{1,8}) tests executed, (\d{1,8}) successful, (\d{1,8}) failed\.$", text, re.M)
        if m:
            total, passed, failed = map(int, m.groups())
            if total and total == passed + failed == text.count(b"\nRunning test case: "):
                return [{"unit": "tests", "total": total, "pass": passed, "fail": failed}]
    if package == "app-text/recode":
        m = re.search(rb"^Summary: ([1-9]\d{0,7}) good tests in [\d.]+ seconds\.$", text, re.M)
        if m:
            return [{"unit": "tests", "pass": int(m[1])}]
    if package == "dev-erlang/fast_tls":
        m = re.search(rb"^ +Failed: (\d{1,7})\.  Skipped: (\d{1,7})\.  Passed: (\d{1,7})\.$", text, re.M)
        if m and int(m[1]) + int(m[3]):
            return [{"unit": "EUnit tests", "fail": int(m[1]), "skip": int(m[2]), "pass": int(m[3])}]
    if package == "media-libs/roc-toolkit":
        out = []
        for m in re.finditer(rb"^OK \((\d{1,8}) tests?, (\d{1,8}) ran, (\d{1,9}) checks?, "
                             rb"(\d{1,8}) ignored, (\d{1,8}) filtered out, \d+ ms\)$", text, re.M):
            total, ran, checks, ignored, filtered = map(int, m.groups())
            if ran and total == ran + filtered + ignored:
                out.append({"unit": "CppUTest results", "total": total, "pass": ran,
                            "skip": ignored + filtered, "checks": checks})
        return out
    if package == "sys-devel/smatch":
        m = re.search(rb"^(?:KO|OK): out of (\d{1,7}) tests, (\d{1,7}) passed, (\d{1,7}) failed\n"
                      rb"[ \t]*(\d{1,7}) of them are known to fail\n[ \t]*(\d{1,7}) tests were disabled$", text, re.M)
        if m:
            total, passed, failed, known, disabled = map(int, m.groups())
            if total and total == passed + failed and known <= failed:
                return [{"unit": "validation tests", "total": total, "pass": passed, "fail": failed,
                         "expected": known, "disabled": disabled}]
    if package == "sys-libs/tdb":
        # Waf prints a single return code for the entire C suite and
        # another for each Python interpreter's suite.
        out = []
        if re.search(rb"^\.\.\.tdb1-run-\S+$", text, re.M):
            for m in re.finditer(rb"^testsuite returned (\d{1,3})$", text, re.M):
                out.append({"unit": "test suites", "suite": "C", "result": "FAIL" if int(m[1]) else "PASS"})
        for m in re.finditer(rb"^Running Python test with /usr/bin/(python[\d.]+): python/tests/simple\.py\n"
                             rb"python testsuite returned (\d{1,3})$", text, re.M):
            out.append({"unit": "test suites", "suite": m[1].decode(),
                        "result": "FAIL" if int(m[2]) else "PASS"})
        return out
    if package == "sci-libs/opencascade":
        # The Tcl driver repeats its final summary. BAD is a known
        # issue in its baseline. Preserve this alongside FAILED.
        planned = re.findall(rb"^Running tests \(total (\d{1,8}) test cases\)\.\.\.$", text, re.M)
        summaries = set(re.findall(rb"^Total cases: (\d{1,8}) BAD, (\d{1,8}) FAILED, "
                                   rb"(\d{1,8}) IMPROVEMENT, (\d{1,8}) OK, (\d{1,8}) SKIPPED$", text, re.M))
        if len(planned) == len(summaries) == 1:
            known, fail, improved, passed, skip = map(int, summaries.pop())
            total = int(planned[0])
            if total > skip and total == known + fail + improved + passed + skip:
                report = {"unit": "DRAW cases", "total": total, "pass": passed, "fail": fail,
                          "baseline_bad": known, "improved": improved, "skip": skip}
                # Check identities too. Equal totals can hide a new failure.
                cases = re.findall(rb"^CASE ([\w.+ -]{1,256}): (BAD|FAILED|IMPROVEMENT|OK|SKIPPED)"
                                   rb"(?: \([^\n]*\))?$", text, re.M)
                expected = Counter({b"BAD": known, b"FAILED": fail, b"IMPROVEMENT": improved,
                                    b"OK": passed, b"SKIPPED": skip})
                if (fail and len(dict(cases)) == total and Counter(v for _, v in cases) == expected
                        and len(re.findall(rb"^CASE ", text, re.M)) == total):
                    report["failures"] = sorted(n.decode() for n, v in cases if v == b"FAILED")
                return [report]
    if package == "app-arch/bzip2":
        # Require both directions of the supplied regression target.
        # These are observed comparison commands. No outcome is inferred.
        commands = re.findall(rb"^cmp (sample[1-3]\.(?:bz2|tst)) (sample[1-3]\.(?:rb2|ref)) *$", text, re.M)
        expected = [(b"sample%d." % n + a, b"sample%d." % n + b)
                    for a, b in ((b"bz2", b"rb2"), (b"tst", b"ref")) for n in (1, 2, 3)]
        if commands == expected and text.count(b"\n./bzip2 -") == 6:
            return [{"unit": "file comparisons", "total": 6}]
    if package == "app-arch/unzip":
        if (b"\n#####  testing extraction\n" in text and b"\n#####  testing unzipsfx " in text
                and b"\n#####  testing complete.\n" in text and b"inflating: notes" in text):
            return [{"unit": "archive regression runs", "total": 1}]
    return []
