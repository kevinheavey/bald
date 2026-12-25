"""Read make targets with project-specific output.

Command counts establish that a check ran. They are never added to named
pass counts. Only explicit outcomes or verified comparisons get a verdict.
"""
from __future__ import annotations

from collections import Counter
import re


def dcadec(text: bytes) -> dict[str, str]:
    # test.sh compares the decoder outputs against the upstream checksum
    # and deviation tables. Keep partial verdicts when set -e stops it.
    if text.count(b"\ncd test && ./test.sh\n") != 1:
        return {}
    body = text.split(b"\ncd test && ./test.sh\n")[1]
    matches = re.findall(rb"^decoded/((?:dmix_[026]|mono)/[\w-]+\.wav): (OK|FAILED)$", body, re.M)
    if len({name for name, result in matches}) != len(matches):
        return {}
    return {"dcadec:" + name.decode(): "pass" if result == b"OK" else "fail" for name, result in matches}


def gnustack(text: bytes) -> dict[str, str]:
    # Validate the shell trace of the single permission check. Seeing the
    # recipe alone would also match a command printed by make -n.
    if text.count(b"\n../tests/gnustacktest.sh\n") != 1:
        return {}
    body = text.split(b"\n../tests/gnustacktest.sh\n")[1]
    if re.search(rb"^\+\+ \.\./fix-gnustack -f bad-gnustack\n(?:[^\n]*\n){0,5}"
                 rb"\+ before=RWX\n\+\+ \.\./fix-gnustack bad-gnustack\n(?:[^\n]*\n){0,5}"
                 rb"\+ after=RW\n\+ rm bad-gnustack\n\+ '\[' RWX = RWX -a RW = RW '\]'\n\+ exit 0$", body, re.M):
        return {"fix-gnustack:remove-executable-stack": "pass"}
    return {}


def discount(text: bytes) -> dict[str, str]:
    # functions.sh prints one verdict per script, with a different
    # summary for a failed script. The header check has its own output.
    tests = {}
    if b"\nheaders ... GOOD\n" not in text:
        return tests
    for m in re.finditer(rb"^([^\n]{1,63}?) \.{2,} OK$", text, re.M):
        key = "discount:" + m[1].decode(errors="replace")
        if key in tests:
            return {}
        tests[key] = "pass"
    failures = re.findall(rb"^([^:\n]+): (\d{1,9}) tests; (\d{1,9}) failed/(\d{1,9}) passed$", text, re.M)
    for name, count, failed, passed in failures:
        if not int(failed) or int(failed) + int(passed) != int(count):
            return {}
        tests["discount:" + name.decode(errors="replace")] = "fail"
    return tests


def pysvn(text: bytes) -> dict[str, str]:
    # Match the two filenames and verdict from the same benchmark_diff.py
    # invocation. Parallel invocations need not finish in numeric order.
    case = (rb"^Info: Comparing (test-\d+\.unix)\.known_good-[\w.-]+\.log\n"
            rb"Info: Against +\1\.new\.log\n"
            rb"(Info: Test succeeded|Error: Test failed - \1\.new\.log)$")
    tests = {}
    for m in re.finditer(case, text, re.M):
        key = "pysvn:" + m[1].decode()
        if key in tests:
            return {}
        tests[key] = "pass" if m[2].startswith(b"Info:") else "fail"
    return tests


def sox(text: bytes) -> dict[str, str]:
    tests = {}
    if b"sh ./tests.sh\n" in text:
        for m in re.finditer(rb'^ok +(channels=\d+ "[^"\n]+" <--> "[^"\n]+"\.$|synth size$)', text, re.M):
            tests["sox:" + m[1].decode(errors="replace")] = "pass"
    if b" sh ./check.sh -n\n" in text:
        # check.sh calls an unsupported configuration VOID.
        for m in re.finditer(rb"^([-+\w/.]+): (OK|FAIL|VOID)$", text, re.M):
            key = "sox:" + m[1].decode()
            status = {b"OK": "pass", b"FAIL": "fail", b"VOID": "skip"}[m[2]]
            if status == "fail" or tests.get(key, "skip") == "skip":
                tests[key] = status
    return tests


def boron(text: bytes) -> dict[str, str]:
    # The script prints one header per file, followed by diff -a output
    # only on mismatch. Never promote a partial run to a set of passes.
    if b"make" not in text or not re.search(rb" -C test test *$", text, re.M):
        return {}
    parts = re.split(rb"^Test: ([-\w.]+\.b)$", text, flags=re.M)
    if len(parts) == 1:
        return {}
    result = {}
    for name, section in zip(parts[1::2], parts[2::2], strict=True):
        key = "boron:" + name.decode()
        if key in result:
            return {}
        diff = re.search(rb"^\d+(?:,\d+)?[acd]\d+(?:,\d+)?\n[<>] ", section, re.M)
        if diff:
            result[key] = "fail"
        elif not section.strip() or section.startswith(b"\nmake"):
            result[key] = "pass"
        else:
            return {}
    complete = b">>> Completed testing dev-libs/boron-" in text
    if complete != ("fail" not in result.values()):
        return {}
    return result if complete or b"Leaving directory " in parts[-1] else {}


def jp2a(text: bytes, totals: list[dict]) -> dict[str, str]:
    if len(totals) != 1:
        return {}
    # An error message or download progress can separate a name and its result.
    cases = {}
    pattern = (rb"^test \( *(\d{1,8})\) \(([^()\n]+)\) +"
               rb"(?:[^\n]*\n)?(OK|FAILED)$")
    for m in re.finditer(pattern, text, re.M):
        if int(m[1]) != len(cases) + 1:
            return {}
        name = f"jp2a:{int(m[1])} " + m[2].decode(errors="replace")
        cases[name] = "pass" if m[3] == b"OK" else "fail"
    counts = Counter(cases.values())
    if any(counts[key] != totals[0][key] for key in ("pass", "fail")):
        return {}
    return cases


def greatest(text: bytes) -> tuple[list[dict], dict[str, str]]:
    """Check Greatest's final counts before trusting the verbose case list."""
    totals = re.findall(rb"^Total: (\d{1,12}) tests? \([^\n]*\), (\d{1,12}) assertions?\n"
                        rb"Pass: (\d{1,12}), fail: (\d{1,12}), skip: (\d{1,12})\.$", text, re.M)
    if len(totals) != 1:
        return [], {}
    n, assertions, passed, failed, skipped = map(int, totals[0])
    if not passed + failed or n != passed + failed + skipped:
        return [], {}
    summary = [{"unit": "tests", "total": n, "assertions": assertions,
                "pass": passed, "fail": failed, "skip": skipped}]
    suite, tests = "", {}
    counts = Counter()
    for line in text.splitlines():
        if m := re.fullmatch(rb"\* Suite (\w+):", line):
            suite = m[1].decode()
        elif suite and (m := re.match(rb"(PASS|FAIL|SKIP) (\w+):", line)):
            # One helper can appear repeatedly with different arguments.
            key = "greatest:" + suite + "/" + m[2].decode()
            counts[key] += 1
            if counts[key] > 1:
                key += f"#{counts[key]}"
            tests[key] = m[1].decode().lower()
    if Counter(tests.values()) != Counter({"pass": passed, "fail": failed, "skip": skipped}):
        return summary, {}
    return summary, tests


def numactl(text: bytes) -> dict[str, str]:
    # regress2 prints each command, stops at the first nonzero status
    # and prints that command again with a failure suffix.
    parts = text.split(b"\ncd test && ./regress2\n")
    if len(parts) != 2:
        return {}
    body = parts[-1]
    expected = b"distance nodemap checkaffinity checktopology tbitmap bind_range".split()
    steps = re.findall(rb"^\./\.\./test/([-\w]+)( FAILED!!!!)? *$", body, re.M)
    if not steps:
        return {}
    names = [name for name, failed in steps if not failed]
    failed = [name for name, failure in steps if failure]
    if not names or names != expected[:len(names)]:
        return {}
    if failed:
        if failed != names[-1:] or not steps[-1][1]:
            return {}
    elif names != expected or b">>> Completed testing sys-process/numactl-" not in body:
        return {}
    return {"regress2:" + name.decode(): "fail" if name in failed else "pass" for name in names}


def openblas(text: bytes) -> tuple[list[dict], dict[str, str]]:
    """Compare the two unit executables separately from BLAS call counts."""
    blocks = re.split(rb"^\./(openblas_utest(?:_ext)?) *$", text, flags=re.M)
    summary, cases = [], {}
    counts = Counter()
    statuses = {b"OK": "pass", b"SKIPPED": "skip", b"FAIL": "fail"}
    for exe, body in zip(blocks[1::2], blocks[2::2], strict=True):
        totals = re.search(rb"^RESULTS: (\d{1,8}) tests \((\d{1,8}) ok, (\d{1,8}) failed, "
                           rb"(\d{1,8}) skipped\)(?: ran in \d+ ms)?$", body, re.M)
        if not totals:
            continue
        n, passed, failed, skipped = map(int, totals.groups())
        if not n or n != passed + failed + skipped:
            continue
        counts[exe] += 1
        suite = exe.decode() + (f"#{counts[exe]}" if counts[exe] > 1 else "")
        summary.append({"unit": "tests", "suite": suite, "total": n,
                        "pass": passed, "skip": skipped, "fail": failed})
        items = re.findall(rb"^TEST (\d{1,8})/(\d{1,8}) (\w+:\w+) \[(OK|FAIL|SKIPPED)\]$",
                           body[:totals.start()], re.M)
        if len(items) != n or any(int(i) != j or int(m) != n
                                  for j, (i, m, _, _) in enumerate(items, 1)):
            continue
        names = {suite + ":" + name.decode(): statuses[status] for _, _, name, status in items}
        if Counter(names.values()) == Counter({"pass": passed, "skip": skipped, "fail": failed}):
            cases.update(names)
    if summary and b">>> Completed testing sci-libs/openblas-" in text:
        # A routine can be tested for several layouts and thread counts.
        # These are reports of successful groups, not individual unit tests.
        checks = re.findall(rb"^ *Test of subprogram number +\d+ +\w+ *\n +----- PASS ----- *$", text, re.M)
        calls = re.findall(rb"^ *\w+ +PASSED THE (?:[A-Z]+-MAJOR +)?COMPUTATIONAL TESTS \( *(\d{1,10}) CALLS\) *$",
                           text, re.M)
        if checks:
            summary.append({"unit": "BLAS subprogram runs", "pass": len(checks)})
        if calls:
            summary.append({"unit": "BLAS computational groups", "pass": len(calls),
                            "calls": sum(map(int, calls))})
    return summary, cases


def pjproject(text: bytes) -> tuple[list[dict], dict[str, str]]:
    """Read test groups only. The driver also demonstrates intentional failures."""
    header = (rb"^ *\d\d?:\d\d:\d\d\.\d{3} +(?:test\.c +)?Performing +(\d{1,5}) "
              rb"(essential|features|pjlib-util|pjnath|pjmedia|pjsip) tests?"
              rb"(?: with \d+ worker threads?)? *$")
    row = (rb"^\[ *(\d{1,5})/(\d{1,5})\] +(\w+(?: \(arg: -?\d{1,6}\))?) +"
           rb"\[(OK|Err: *-?\d+)\] +\[[\d.]+s\] *$")
    groups = re.split(header, text, flags=re.M)
    summary, cases = [], {}
    seen = set()
    for count, group, block in zip(groups[1::3], groups[2::3], groups[3::3], strict=True):
        if group in seen:
            return [], {}
        seen.add(group)
        # A timeout can leave a well-formed prefix. Never infer the
        # outcome of an unfinished test or of the suite as a whole.
        n = int(count)
        block = re.split(rb"^.*?Unit test statistics for |^cd [\w-]+/build && |"
                         rb"^.*?Testing the unit-test ", block, maxsplit=1, flags=re.M)[0]
        results = re.findall(row, block, re.M)
        if not results or len(results) > n:
            continue
        if any(int(i) != j or int(m) != n for j, (i, m, _, _) in enumerate(results, 1)):
            continue
        suite = group.decode()
        passed = sum(outcome == b"OK" for _, _, _, outcome in results)
        summary.append({"unit": "completed tests", "suite": suite, "scheduled": n,
                        "total": len(results), "pass": passed, "fail": len(results) - passed})
        # The concurrency case is launched repeatedly under the same name.
        # Its workers can finish in either order. Preserve the multiplicity.
        counts = Counter()
        for name, result in sorted((name, status) for _, _, name, status in results):
            counts[name] += 1
            suffix = "" if counts[name] == 1 else f"#{counts[name]}"
            label = f"pjproject:{suite}:{name.decode()}{suffix}"
            cases[label] = "pass" if result == b"OK" else "fail"
    return summary, cases


def spf_tap(text: bytes) -> list[dict]:
    """The driver emits a separate TAP plan for each offline dataset."""
    parts = re.split(rb"^libspf2 TAP (parser|adopt_roll|rfc_examples|single_tdns|many_tdns)$", text, flags=re.M)
    if len(set(parts[1::2])) != len(parts[1::2]):
        return []
    result = []
    for group, block in zip(parts[1::2], parts[2::2], strict=True):
        plans = re.findall(rb"^1\.\.(\d{1,8})$", block, re.M)
        checks = re.findall(rb"^(not )?ok (\d{1,8})(?= |$)(.*)$", block, re.M)
        if len(plans) != 1 or not checks or int(plans[0]) != len(checks) or b"Bail out!" in block:
            continue
        if any(int(i) != j for j, (_, i, _) in enumerate(checks, 1)):
            continue
        counts = Counter()
        for bad, _, name in checks:
            directive = re.search(rb" # +(skip|todo)\b", name, re.I)
            flag = directive[1].lower() if directive else None
            if flag == b"skip":
                counts["skip"] += 1
            elif bad and flag == b"todo":
                counts["xfail"] += 1
            else:
                counts["fail" if bad else "pass"] += 1
                if flag == b"todo":
                    counts["todo_pass"] += 1
        result.append({"unit": "TAP checks", "suite": group.decode(), "total": len(checks),
                       **{k: counts[k] for k in ("pass", "fail", "skip", "xfail", "todo_pass")}})
    return result


def mysqltcl(text: bytes) -> tuple[list[dict], dict[str, str]]:
    """tcltest can report zero files even when it ran test.test in process."""
    pattern = (rb"^all\.tcl:[ \t]+Total[ \t]+(\d{1,8})[ \t]+Passed[ \t]+(\d{1,8})"
               rb"[ \t]+Skipped[ \t]+(\d{1,8})[ \t]+Failed[ \t]+(\d{1,8})[ \t]*$")
    summary = list(re.finditer(pattern, text, re.M))
    if len(summary) != 1 or text.count(b"Tests running in interp:") != 1:
        return [], {}
    total, passed, skipped, failed = map(int, summary[0].groups())
    if total != passed + failed + skipped or not passed + failed:
        # A missing Unix socket can give a successful exit with no cases.
        return [], {}
    report = [{"unit": "Tcl tests", "total": total, "pass": passed, "skip": skipped, "fail": failed}]
    # This driver logs starts and failure footers. Only fill in passes if
    # every case can be accounted for. Two different cases use handle-1.2.
    body = text[:summary[0].start()].partition(b"Tests running in interp:")[2]
    starts = re.split(rb"^---- ([\w.-]+) start$", body, flags=re.M)
    footer = rb"^==== ([\w.-]+) FAILED$"
    if skipped or len(starts) != 1 + 2 * total or re.search(footer, starts[0], re.M):
        return report, {}
    cases = {}
    seen = Counter()
    for name, block in zip(starts[1::2], starts[2::2], strict=True):
        failures = re.findall(footer, block, re.M)
        if failures and failures != [name]:
            return report, {}
        seen[name] += 1
        label = f"mysqltcl:{name.decode()}#{seen[name]}"
        cases[label] = "fail" if failures else "pass"
    if sum(value == "fail" for value in cases.values()) != failed:
        return report, {}
    return report, cases


def freeradius(text: bytes) -> tuple[list[dict], dict[str, str]]:
    """Separate make recipe activity from the local server's explicit results."""
    if len(re.findall(rb"^make(?: +-[\w=]+)* +test *$", text, re.M)) != 1:
        return [], {}
    files = re.findall(rb"^UNIT-TEST ([\w.-]+\.txt)$", text, re.M)
    if not files or len(set(files)) != len(files):
        return [], {}
    # Each file label precedes one radattr call. Other make targets may
    # fail in parallel. Two directories have a unit test called wimax.
    report = [{"unit": "unit test files", "total": len(files)}]
    for unit, pattern in (
        ("other unit test targets", rb"^UNIT-TEST (?![\w.-]+\.txt$)[\w.-]+$"),
        ("module test targets", rb"^MODULE-TEST [\w.-]+ [\w.-]+$"),
        ("map test targets", rb"^MAP_TEST [\w.-]+$"),
        ("expansion test targets", rb"^XLAT-TEST [\w.-]+$"),
    ):
        count = len(re.findall(pattern, text, re.M))
        if count:
            report.append({"unit": unit, "total": count})
    if text.count(b"\nRunning tests:\n") != 1:
        return report, {}
    body, end, _ = text.split(b"\nRunning tests:\n")[1].partition(b"\nAll tests succeeded\n")
    labels = re.findall(rb"^([\w.-]+) : Success$", body, re.M)
    if not end or len(labels) != len(body.splitlines()) or len(set(labels)) != len(labels) or not labels:
        return report, {}
    report.append({"unit": "local server checks", "total": len(labels), "pass": len(labels)})
    return report, {f"freeradius:{name.decode()}": "pass" for name in labels}


def axtls(text: bytes) -> list[dict]:
    """The last cd in make test succeeds even if ssltest never started."""
    parts = re.split(rb"^#+ C SAMPLE #+$", text, flags=re.M)
    if len(parts) != 2 or parts[1].count(b"\n### C tests complete\n") != 1:
        return []
    driver, sample = parts
    sample = sample.split(b"\n### C tests complete\n")[0]
    reports = []
    rc = re.findall(rb"^axTLS selftest exit (\d{1,3})$", driver, re.M)
    if len(rc) == 1 and b"All AES tests passed\n" in driver:
        success = rc == [b"0"]
        reports.append({"unit": "programs", "suite": "ssltest", "total": 1,
                        "pass": int(success), "fail": int(not success)})
    elif b"ssltest: command not found\n" in driver:
        reports.append({"unit": "launch errors", "suite": "ssltest", "total": 1, "error": 1})
    # This script sends the literal string "C Test passed" twice. Only
    # received messages count. A failed connect is visible even on exit 0.
    passed = len(re.findall(rb"^C Test passed$", sample, re.M))
    refused = len(re.findall(rb"^connect: Connection refused$", sample, re.M))
    if passed + refused == 2:
        reports.append({"unit": "loopback exchanges", "suite": "C sample", "total": 2,
                        "pass": passed, "fail": refused})
    return reports if passed + refused == 2 or (len(rc) == 1 and reports) else []


def reports(package: str, text: bytes) -> list[dict]:
    if package == "dev-dotnet/dotnet-sdk":
        # The version parser's main runs three groups of assertions. No
        # per-assertion totals are printed, so record one executable.
        if (len(re.findall(rb"^[0-9a-f]{64}  /\S+/test_fx_ver$", text, re.M)) != 1
                or text.count(b"\nPASS test_fx_ver (invalid, parsing, precedence)\n") != 1):
            return []
        rows = [{"unit": "programs", "suite": "test_fx_ver", "total": 1, "pass": 1}]
        sdk = re.findall(rb"^PASS built SDK (\d+\.\d+\.\d+) and runtime (\d+\.\d+\.\d+)$", text, re.M)
        if len(sdk) == 1 and sdk[0][0].rsplit(b".", 1)[0] == sdk[0][1].rsplit(b".", 1)[0]:
            rows.append({"unit": "smoke checks", "suite": "SDK and runtime", "total": 1, "pass": 1})
        return rows
    if package == "net-libs/axtls":
        return axtls(text)
    if package == "dev-libs/libsass":
        found = re.findall(rb"^build/(test_(?:shared_ptr|util_string)): Passed: (\d{1,6}), failed: (\d{1,6})\.$",
                           text, re.M)
        if len({item[0] for item in found}) != len(found):
            return []
        return [{"unit": "C++ tests", "suite": name.decode(), "total": int(passed) + int(failed),
                 "pass": int(passed), "fail": int(failed)}
                for name, passed, failed in sorted(found) if int(passed) + int(failed)]
    if package == "games-board/grhino":
        # The make target builds test but does not execute it. There are
        # multiple moves in a single endgame, not a verdict per move.
        turns = re.findall(rb"^ Score:-?\d+ Move:(?:[a-h][1-8]|PASS) \d+:\d+$", text, re.M)
        if turns and text.count(b"\ngrhino endgame driver completed\n") == 1:
            return [{"unit": "endgame runs", "total": 1, "turns": len(turns)}]
        return []
    if package == "net-vpn/vpnc":
        if (re.search(rb"^\S+/bin/test-crypto src/test/sig_data\.bin src/test/dec_data\.bin ", text, re.M)
                and b"\nSuccess\n>>> Completed testing net-vpn/vpnc-" in text):
            return [{"unit": "test program calls", "total": 1, "pass": 1}]
        return []
    if package == "dev-tcltk/mysqltcl":
        return mysqltcl(text)[0]
    if package == "net-dialup/freeradius":
        return freeradius(text)[0]
    if package == "sci-mathematics/ent":
        # The commands in the script write a single file for comparison.
        if (b"\nsh entest.bat\ndiff entest.mas entest.bak\n" in text
                and b">>> Completed testing sci-mathematics/ent-" in text):
            return [{"unit": "output comparisons", "total": 1}]
        return []
    if package == "dev-libs/libisoburn":
        if (b"\nxorriso/xorriso -no_rc -version -list_extras all\n" in text
                and re.search(rb"^xorriso version +: +\d+\.", text, re.M)
                and b">>> Completed testing dev-libs/libisoburn-" in text):
            return [{"unit": "version and feature checks", "total": 1}]
        return []
    if package == "net-wireless/gr-osmosdr":
        # Separate from CTest. One offline integration check compares all
        # samples in the freshly built Python extension's file-source graph.
        marker = b"PASS gr-osmosdr offline Python file-source integration with 4096 complex samples"
        if text.splitlines().count(marker) == 1:
            return [{"unit": "supplemental file-source integrations", "total": 1, "pass": 1}]
    if package == "mail-filter/libspf2":
        return spf_tap(text)
    if package == "net-libs/pjproject":
        return pjproject(text)[0]
    if package == "sci-libs/openblas":
        return openblas(text)[0]
    if package == "x11-apps/xinput_calibrator":
        # tester.cpp checks eight sets of input coordinates per axis
        # configuration. A printed OK applies to the whole configuration.
        parts = re.split(rb"^(Calibrator(?:Evdev)?Tester)$", text, flags=re.M)
        if parts[1::2] == [b"CalibratorTester", b"CalibratorEvdevTester"]:
            counts = [len(re.findall(rb"^Old axis: XYinfo: .+\n[0-9]{8}\. OK$", t, re.M))
                      for t in parts[2::2]]
            if (counts == [14, 14] and text.count(b"Old axis: ") == sum(counts)
                    and b"Error: difference between target and result:" not in text
                    and b">>> Completed testing x11-apps/xinput_calibrator-" in parts[-1]):
                return [{"unit": "axis configurations", "pass": sum(counts), "fail": 0}]
        return []
    if package == "sci-libs/ccfits":
        # The CTest case is one cookbook program. Its main returns zero
        # on a caught exception too. Every successful step prints its name.
        operations = (b"writeImage writeAscii writeBinary copyHDU readHeader "
                      b"readImage readTable readExtendedSyntax selectRows").split()
        markers = re.findall(rb"^ *([a-zA-Z]+)\(\) *$", text, re.M)
        if b"Fits Exception Thrown by test function" in text:
            return [{"unit": "CCfits cookbook", "pass": 0, "fail": 1}]
        if markers == operations and b">>> Completed testing sci-libs/ccfits-" in text:
            return [{"unit": "CCfits cookbook", "pass": 1, "fail": 0}]
        return []
    if package == "net-vpn/tor":
        # Tinytest omits skipped cases from both the failure denominator
        # and the count in its all-success summary.
        pattern = (rb"^(?:(\d{1,9}) tests ok\. |(\d{1,9})/(\d{1,9}) TESTS FAILED\.)"
                   rb" \((\d{1,9}) skipped\)$")
        totals = []
        for m in re.finditer(pattern, text, re.M):
            failed, ran = int(m[2] or 0), int(m[1] or m[3])
            if failed > ran or m[2] and not failed:
                return []
            if ran or int(m[4]):
                totals.append({"unit": "tinytest", "pass": ran - failed, "fail": failed, "skip": int(m[4])})
        return totals
    if package == "x11-misc/dunst":
        return greatest(text)[0]
    if package == "dev-lang/gforth":
        if (b"*** Check successful ***\n" in text and b"*** no performance problems ***\n" in text):
            return [{"unit": "regression runs", "total": 1}]
    if package == "dev-ml/ocaml-augeas":
        if (b"LD_LIBRARY_PATH=. ./test_augeas\n" in text and b"\n/augeas/context -> " in text
                and b"\n/files/etc/hosts/" in text and b">>> Completed testing dev-ml/ocaml-augeas-" in text):
            return [{"unit": "test executables", "total": 1}]
    if package == "media-libs/libdmtx":
        before = re.findall(rb'^input: +"([ -~]{1,256})"$', text, re.M)
        after = re.findall(rb'^output: +"([ -~]{1,256})"$', text, re.M)
        if len(before) == len(after) == 1 and b"simple_test" in text:
            return [{"unit": "barcode round trips", "total": 1,
                     "pass": int(before == after), "fail": int(before != after)}]
    if package == "dev-util/gperf":
        commands = re.findall(rb"^diff \./([.\w-]+)\.exp \1\.out$", text, re.M)
        if commands and b"cd doc; make check" in text and b">>> Completed testing dev-util/gperf-" in text:
            return [{"unit": "output comparisons", "total": len(commands)}]
    if package == "sys-fs/bees":
        checks = re.findall(rb"^\./([-\w]+) >\1\.txt 2>&1 \|\| \(RC=\$\?; cat \1\.txt; exit \$RC\)$", text, re.M)
        if checks and b">>> Completed testing sys-fs/bees-" in text:
            return [{"unit": "test executables", "total": len(checks)}]
    if package == "sys-apps/install-xattr":
        calls = text.count(b"\n+ ./install-xattr ")
        if calls and b"$(pwd)/checkcopyattrs.sh\n" in text and b"+ ./install-xattr --version\n" in text:
            return [{"unit": "script invocations of install-xattr", "total": calls}]
    if package == "dev-ml/camldbm":
        commands = [b"ocamlrun -I . ./testdbm.byte\n", b"./testdbm.opt\n"]
        if all(text.count(cmd) == 1 for cmd in commands) and text.count(b"key 'one' -> data 'un'\n") == 2:
            return [{"unit": "bytecode and native test runs", "total": 2}]
    if package == "sci-libs/cholmod":
        runs = re.findall(rb"^\./cholmod_simple < \./Matrix/[-\w.]+ +\|\| exit 1$", text, re.M)
        values = re.findall(rb"^norm\(b-Ax\) +[\d.e+-]+$", text, re.M)
        if runs and len(runs) == len(values):
            return [{"unit": "cholmod_simple runs", "total": len(runs)}]
    if package == "net-proxy/squidguard":
        start = re.findall(rb"^Running (?:test\d+|benchmark test) with ([1-9]\d*) requests\.\.", text, re.M)
        end = re.findall(rb"^squidGuard handled (\d+) requests in [\d.]+ seconds$", text, re.M)
        if start and start == end:
            return [{"unit": "request batches", "total": len(start)}]
    if package == "net-misc/minissdpd":
        if (b"./testminissdpd.sh\n" in text and b"Connected to " in text
                and b"touch validateminissdpd\n" in text and b"./testcodelength\n" in text
                and b"touch validatecodelength\n" in text):
            return [{"unit": "validation targets", "total": 2}]
    if package == "app-benchmarks/ioping":
        if b"\n./ioping " in text and re.search(rb"^[1-9]\d* requests completed in ", text, re.M):
            return [{"unit": "I/O smoke runs", "total": 1}]
    return []
