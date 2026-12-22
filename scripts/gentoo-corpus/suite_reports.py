"""Read harness reports independently of Gentoo's phase status.

Keep multiple numeric summaries separate. For example, an assertion count,
a parse count and a test program count are different units. Zero tests and
all-skipped reports do not establish that a test ran.
"""
from __future__ import annotations

from collections import Counter
import re
from pathlib import Path

import suite_drivers
import suite_gnu
import suite_native


LIMIT = 2_000_000
# With TERM=xterm, a libtest verdict can end with ESC ( B before
# the CSI color reset. Terminal programs can also switch keypad mode.
ANSI = re.compile(rb"\x1b(?:\[[0-?]{0,64}[ -/]{0,8}[@-~]|\(B|[=>])")
# Only interpret these formats in the packages known to use them. A literal
# PASS or an example of a summary in unrelated build output is insufficient.
_SUMMARIES = {
    "media-sound/alsa-scarlett-gui": (r"Results: (\d+) tests, (\d+) passed, (\d+) failed", "total pass fail"),
    "media-libs/libgig": (r"OK \((\d+) tests?\)", "pass"),
    "dev-util/colm": (r"---- cases\n(\d+)\n---- failures\n(\d+)", "total fail"),
    "sci-physics/fastjet-contrib": (r"(\d+) out of (\d+) tests passed", "pass total"),
    "dev-libs/xxhash": (r"OK\. \(passes (\d+) tests\)", "pass"),
    "dev-scheme/stklos": (r"Number of tests: (\d+) \(OK: (\d+) Error: (\d+)\)", "total pass error"),
    "app-arch/cpio app-text/wdiff dev-libs/liblzw dev-util/debugedit dev-util/cflow media-sound/fmtools": (r"All (\d+) tests were successful\.", "pass"),
    "app-crypt/johntheripper-jumbo": (r"All (\d+) formats passed self-tests", "pass", "formats"),
    "app-editors/kakoune": (r"Summary: (\d+) tests, (\d+) failures", "total fail"),
    "app-emulation/hercules-sdl": (r"Did (\d+) tests\. +All OK\.", "pass"),
    "app-shells/yash": (r"TOTAL: +(\d+)\nOK: +(\d+)\nERROR: +(\d+)\nSKIPPED: +(\d+)", "total pass fail skip"),
    "app-text/mandoc": (r"All (\d+) tests OK: .+", "pass"),
    "dev-db/mysql++": (r"Running unit tests: (\d+) tests succeeded", "pass"),
    "dev-debug/gdb": (r"Ran (\d+) unit tests, (\d+) failed", "total fail"),
    "dev-embedded/xa": (r"## ALL SELECTED TESTS PASS \(ALL, n=(\d+)\) ##", "pass"),
    "dev-lang/python-exec": (r"=+ (\d+) passed, (\d+) skipped, (\d+) deselected in .+", "pass skip deselected"),
    "dev-libs/libtomcrypt": (r"SUCCESS: passed=(\d+) failed=(\d+) nop=(\d+) .+", "pass fail nop"),
    "dev-libs/libtommath": (r"Tests OK/NOP/FAIL: (\d+)/(\d+)/(\d+)", "pass nop fail"),
    "dev-libs/libunibreak": (r"[^ \n]+\.txt: Passed (\d+) out of (\d+) \(.+", "pass total", "checks"),
    "dev-libs/libxslt": (r"Total (\d+) tests, no errors", "pass"),
    "dev-libs/xmlsec": (r"--- TOTAL OK: (\d+); OK \(percent\): \d+; TOTAL FAILED: (\d+); TOTAL SKIPPED: (\d+)", "pass fail skip"),
    "dev-lua/cqueues": (r"PASS=(\d+) FAIL=(\d+)", "pass fail"),
    "dev-lua/mpack": (r"(\d+) successes / (\d+) failures / (\d+) errors / (\d+) pending .+", "pass fail error pending"),
    "dev-ml/ounit2 dev-ml/ppx_bin_prot": (r"Ran: (\d+) tests in: \d+(?:\.\d+)? seconds\.\nOK", "pass"),
    "dev-ml/calendar": (r"tests ok : (\d+); tests ko : (\d+)", "pass fail"),
    "dev-lang/harec": (r"(\d+) tests:\s+(\d+) passed\s+(\d+) failed\s+in [\d.]+ seconds?", "total pass fail"),
    "dev-util/shc": (r"Test Summary\n-+\nPASSED: (\d+)\nFAILED: (\d+)\n-+", "pass fail"),
    "sci-mathematics/gfan": (r"Number of tests to perform (\d+)\n(?:Running command:[^\n]*\n)*\n?"
                            r"Number of succesful tests (\d+)\nNumber of failed tests (\d+)", "total pass fail"),
    "media-sound/xmms2": (r"Run Summary: +Type +Total +Ran Passed Failed Inactive\n[^\n]*\n"
                          r"tests +\d+ +(\d+) +(\d+) +(\d+) +\d+", "total pass fail"),
    "dev-libs/mimetic": (r"Functions +Checks\nSuccess +\d+ +(\d+)\nFailed +\d+ +(\d+)", "pass fail", "checks"),
    "dev-util/wiggle": (r"(\d+) succeeded and (\d+) failed", "pass fail"),
    "games-arcade/blobby": (r"(\d+) assertions out of (\d+) passed", "total pass", "assertions"),
    "dev-lang/janet": (r"Finished suite \S+ in [\d.]+ seconds - (\d+) of (\d+) tests passed \(0 skipped\)\.", "pass total"),
    "dev-libs/libgrapheme": (r"\./test/\w+: .*?(\d+)/(\d+) (?:conformance|unit) tests passed\.", "pass total"),
    "sci-mathematics/kissat": (r"All (\d+) test jobs succeeded in [\d.]+ seconds\.", "pass", "test jobs"),
    "media-sound/ptabtools": (r"\d+%: Checks: (\d+), Failures: (\d+), Errors: (\d+)", "total fail error", "checks"),
    "net-libs/liquid-dsp": (r"PASSED ALL (\d+) CHECKS", "pass", "checks"),
    "media-libs/aubio": (r"tests that fail (\d+)/(\d+)", "fail total"),
    "media-libs/netpbm": (r"SUCCESS (\d+)\nFAILURE (\d+)\nNOT TESTABLE (\d+)\nTOTAL TESTABLE (\d+)", "pass fail untestable total"),
    "sys-apps/the_silver_searcher": (r"# Ran (\d+) tests, (\d+) skipped, (\d+) failed\.", "total skip fail"),
    "sys-devel/sparse": (r"OK: out of (\d+) tests, (\d+) passed, (\d+) failed", "total pass fail"),
    "sys-apps/util-linux": (r"(\d+) tests? of (\d+) FAILED", "fail total", "test groups"),
    "sys-fs/e2fsprogs": (r"(\d+) tests succeeded[ \t]+(\d+) tests failed", "pass fail"),
}
SUMMARIES = {name: v for names, v in _SUMMARIES.items() for name in names.split()}
NAMED = {
    "sci-calculators/bc-gh": r"All (?:dc|bc) tests passed\.",
    "sci-geosciences/routino": r"Success: (?:all tests passed|slim and non-slim results match)",
    "sci-libs/fftw": r"FFTW (?:threaded )?transforms passed a few tests!",
    "dev-lang/gprolog": r"All tests succeeded",
    "dev-ml/ocamlgraph": r"check: all tests succeeded",
    "media-libs/jbigkit": r"The (?:T\.85 )?pbmtools have PASSED the functional tests\. Good!",
    "games-util/dzip": r"(?:checking )?[-+.\w/]+: ok",
    "app-accessibility/espeak-ng": r"PASSED +tests/\S+\.test",
    "app-portage/euses": r".+ test succeeded",
    "sys-apps/gptfdisk": r"\*\*SUCCESS\*\* .+",
    "sys-apps/mawk": r".+ (?:test|demo) OK",
    "media-gfx/sane-airscan": r"zeroconf: .*: OK",
    "media-libs/ttf": r"ttf\w+(?:\(\))?: PASS(?: .*)?",
    "dev-libs/liberasurecode": r"(?:Encode|Decode): OK",
    "sci-libs/ldl": r"Test \w+ PASSED\.",
    "app-misc/datefudge": r"Running a simple .+ test\.\.\. OK",
    "sys-process/iotop-c": r"tests/test.*\.sh\.\.\.OK",
    "sys-process/cronutils": r"\d+: OK",
    "dev-libs/libutf8proc": r".+ test SUCCEEDED\.",
    "dev-ml/bstr": r"test\d+: \.+ok",
    "app-arch/cksfv": r"test case \d+ successful",
    "app-misc/interceptty": r"Testing .{1,100}\.\.\.OK",
    "app-text/hd2u": r"testing conversions on \S+: OK",
    "app-text/scdoc": r".{1,90}  +OK",
    "media-gfx/optipng": r"\w+_test \.\.\. ok",
    "net-misc/tinyssh": r"test-[-\w.]+\.sh OK",
    "net-wireless/dump1090": r"\w+ +validation ok",
    "sys-apps/minised": r"Running test \S+ \.\.\. Passed",
    "sys-devel/qbe": r"\S+\.ssa\.\.\. +\[ok\]",
    "app-crypt/scrypt": r"\d+-[-a-zA-Z0-9]+\.\.\. SUCCESS!",
    "app-editors/qhexedit2": r'OK +"logs/[^"\n]+"',
    "app-text/bibutils": r"\w+_test: PASSED",
    "dev-libs/mpdecimal": r"\./testdata/.*\.decTest \.\.\. PASS",
    "dev-libs/udis86": r"DIFFTEST .*: PASS",
    "dev-util/diffofdiffs": r"PASS tests/\S+",
    "media-libs/libebur128": r"PASSED - .*\.wav: .+",
    "net-im/coturn": r"(?:RFC 5769 .+ result: success|oauth token \S+:OK)",
    "net-misc/stuntman": r"Result of CTest\w+: PASS",
    "sys-libs/zlib": r"\*\*\* zlib .* test OK \*\*\*",
}

# Require both a run marker and the corresponding completion. Parallel
# harnesses can interleave individual test lines. Count only whole suites.
_RUNS = {
    "sci-calculators/units": ("Checking units", "Units seems to work"),
    "app-admin/fetchlog": ("testing basic fetchlog:", "testing completed"),
    "app-misc/beanstalkd": ("ct/_ctcheck", "PASS"),
    "dev-scheme/owl-lisp": ("sh tests/run all ", "PASSED"),
    "games-emulation/advancescan": ("cmp checkd.lst ./test/testd.lst", "Success!"),
    "sys-apps/moreutils": ("./is_utf8/test.sh", "All tests are OK."),
    "sys-boot/makebootfat": ("cmp check.raw ./test/test.raw", "Success!"),
    "sys-devel/reflex": ("| diff scan.c -", 'Check successful, using COMPRESSION=""'),
    "sci-electronics/iverilog": ("vvp/vvp -M- -M./vpi ./check.vvp | grep ", "Hello, World"),
    "app-arch/ncompress sys-apps/nosig": ("./tests/runtests.sh", "+ : '### All passed!'"),
    "dev-util/indent": ("Testing ", "Regression test successfully completed."),
    "net-libs/liblockfile": ("./run-tests.sh", "tests OK"),
    "dev-embedded/srecord": ("PASSED", "Passed All Tests"),
    "sys-fs/snapraid": ("===== Regression test completed with SUCCESS!", "===== Everything OK"),
    "dev-libs/libjodycode": ("./test.sh", "OK"),
    "app-shells/quoter": ("sh ./testsuite", "All tests succeeded"),
    "app-text/teseq": ("INPUT: ", "Results: All runs look okay."),
    "dev-libs/concurrencykit": ("----[ Testing ", "---[ Unit tests have completed successfully."),
    "dev-scheme/ypsilon": ("Test R4RS correctness ", "Passed all tests"),
    "media-video/mpeg-tools": ("sh ./tst/diffscript.sh ", "SUCCESS."),
    "net-libs/libbloom": ("----- Running basic tests", "----- DONE Running basic tests -----"),
}
RUNS = {name: v for names, v in _RUNS.items() for name in names.split()}


def tail(path: Path) -> bytes:
    try:
        with path.open("rb") as f:
            f.seek(0, 2)
            f.seek(max(0, f.tell() - LIMIT))
            return f.read(LIMIT)
    except FileNotFoundError:
        return b""


def normalized(raw: bytes) -> bytes:
    return ANSI.sub(b"", raw).replace(b"\r\n", b"\n").replace(b"\r", b"\n")


def numeric(text: str, pattern: str, fields: str, unit: str = "tests") -> list[dict]:
    rows = []
    for m in re.finditer("^" + pattern + "$", text, re.M):
        if any(len(x) > 12 for x in m.groups()):
            continue
        row = dict(zip(fields.split(), map(int, m.groups()), strict=True))
        if "total" in row:
            total = row["total"]
            known = sum(row.get(x, 0) for x in ("pass", "fail", "skip", "error"))
            if known > total or ("pass" in row and "fail" in row and known != total):
                continue
            if "pass" in row and "fail" not in row:
                row["fail"] = total - known
        if row.get("pass") or row.get("fail") or row.get("error") or row.get("total", 0) > row.get("skip", 0):
            rows.append({"unit": unit, **row})
    return rows


def sqlite(text: str) -> list[dict]:
    # Progress output can repeat FAILED lines. Only accept names from a
    # complete final failure list immediately preceding a summary.
    result = []
    start = 0
    for m in re.finditer(r"^(\d{1,12}) errors out of (\d{1,12}) tests in [^\n]+$", text, re.M):
        errors, total = map(int, m.groups())
        if total:
            row = {"unit": "tests", "total": total, "error": errors}
            block = text[start:m.start()]
            _, header, listing = block.rpartition(f"\n{errors} failures:\n")
            if not header and block.startswith(f"{errors} failures:\n"):
                header, _, listing = block.partition("\n")
            if errors and header:
                names = re.findall(r"^FAILED: (.{1,256})$", listing, re.M)
                if len(names) == len(set(names)) == errors and errors <= 200:
                    row["failures"] = sorted(names)
            result.append(row)
        start = m.end()
    return result


_PYTEST_SUMMARY = re.compile(
    rb"^=+ +([0-9][a-z0-9 ,]{1,400}) in \d{1,8}(?:\.\d{1,9})?s(?: \([\d:]{4,16}\))? +=+$", re.M
)
_PYTEST_CODES = {
    b"passed": "pass", b"failed": "fail", b"skipped": "skip", b"xfailed": "xfail",
    b"xpassed": "xpass", b"error": "error", b"errors": "error", b"deselected": "deselected",
    b"warning": "warnings", b"warnings": "warnings", b"subtests passed": "subtests_passed",
    b"subtests failed": "subtests_failed", b"subtests skipped": "subtests_skipped",
}


def pytest_summaries(text: bytes) -> list[dict]:
    """Pytest distinguishes expected failures and non-strict XPASS from skips and passes in JUnit."""
    rows = []
    for m in _PYTEST_SUMMARY.finditer(text):
        row = {}
        for item in m[1].split(b", "):
            number, _, label = item.partition(b" ")
            code = _PYTEST_CODES.get(label)
            if not code or code in row or not re.fullmatch(rb"\d{1,9}", number):
                break
            row[code] = int(number)
        else:
            if any(row.get(k) for k in ("pass", "fail", "error", "xfail", "xpass")):
                # The warning count can depend on worker scheduling. It
                # does not describe the disposition of a test case.
                row.pop("warnings", None)
                rows.append(dict(unit="pytest results", **row))
    return rows


def unittest_summaries(package: str, text: bytes) -> list[dict]:
    """Python unittest counts skips and can report several errors per case."""
    pattern = (rb"^Ran ([1-9]\d{0,8}) tests? in \d{1,12}(?:\.\d{1,12})?(?:e[+-]?\d{1,3})?s\n\n(OK|FAILED)"
               rb"(?: \(([a-z =,\d]{1,200})\))?$")
    runs = list(re.finditer(pattern, text, re.M))
    # Cython runs independent shards. Other projects can mix nested
    # summaries with the final totals, so leave those units uncounted.
    if len(runs) > 1 and package != "dev-python/cython":
        return []
    codes = {b"errors": "error", b"failures": "fail", b"skipped": "skip",
             b"expected failures": "xfail", b"unexpected successes": "xpass"}
    rows = []
    for m in runs:
        result = {}
        for item in m[3].split(b", ") if m[3] else ():
            label, _, number = item.partition(b"=")
            if label not in codes or codes[label] in result or not re.fullmatch(rb"\d{1,9}", number):
                return []
            result[codes[label]] = int(number)
        failed = any(result.get(key) for key in ("error", "fail", "xpass"))
        if failed != (m[2] == b"FAILED"):
            return []
        if int(m[1]) > result.get("skip", 0) or failed:
            rows.append(dict(unit="unittest results", total=int(m[1]), **result))
    # Shard completion order is arbitrary. Never combine overlapping
    # counters into an inferred number of passes.
    return sorted(rows, key=lambda x: (x["total"], sorted(x.items())))


def octave(text: bytes) -> list[dict]:
    """The driver can die during a file without make failing.

    Octave repeats unsuccessful files in its Failure Summary. Count a
    completed summary once or recover only reconciled files before it.
    """
    text = text.partition(b"\nContents of test/fntests.log:")[0]
    progress, marker, final = text.partition(b"\nSummary:\n")
    if marker:
        counts = Counter()
        for m in re.finditer(rb"^ +(PASS|FAIL|REGRESSION|XFAIL|SKIP)(?: \([^\n)]+\))? +(\d{1,8})$", final, re.M):
            counts[m[1].decode().lower()] += int(m[2])
        if "pass" in counts and "fail" in counts and sum(counts.values()) > counts["skip"]:
            return [{"unit": "Octave tests", "total": sum(counts.values()), **counts}]
    progress = progress.partition(b"\nFailure Summary:\n")[0]
    # The denominator in the per-file progress output excludes skips.
    totals = Counter()
    seen = set()
    for m in re.finditer(rb"^  (\S+) [ .]* pass +(\d{1,8})/(\d{1,8})[^\n]*"
                         rb"((?:\n +(?:\([^\n)]+\) )?(?:FAIL|REGRESSION|XFAIL|SKIP) +\d{1,8})*)", progress, re.M):
        counts = Counter({"pass": int(m[2])})
        for label, n in re.findall(rb"(FAIL|REGRESSION|XFAIL|SKIP) +(\d{1,8})", m[4]):
            counts[label.decode().lower()] += int(n)
        if sum(counts.values()) - counts["skip"] != int(m[3]) or m[1] in seen:
            return []
        seen.add(m[1])
        totals.update(counts)
    if sum(totals.values()) > totals["skip"]:
        return [{"unit": "Octave tests", "total": sum(totals.values()), "partial": True,
                 "files": len(seen), **totals}]
    return []


def gnucobol(text: bytes) -> list[dict]:
    """Reconcile every numbered outcome with the Autotest summary."""
    items = re.findall(rb"^ *(\d{1,7}): [^\n]+? +(ok|FAILED|skipped|expected failure)(?: \([^\n]+\))?$", text, re.M)
    final = re.search(rb"^ERROR: (\d{1,7}) tests were run,\n(\d{1,7}) failed \((\d{1,7}) expected failures?\)\.\n"
                      rb"(\d{1,7}) tests were skipped\.$", text, re.M)
    if not items or not final or len(dict(items)) != len(items):
        return []
    ran, failed, expected, skipped = map(int, final.groups())
    counts = Counter(code for _, code in items)
    if not ran or (ran, failed, expected, skipped) != (len(items) - counts[b"skipped"],
            counts[b"FAILED"] + counts[b"expected failure"], counts[b"expected failure"], counts[b"skipped"]):
        return []
    result = {"unit": "Autotest cases", "total": len(items), "pass": counts[b"ok"],
              "xfail": expected, "fail": counts[b"FAILED"], "skip": skipped}
    if 0 < counts[b"FAILED"] <= 200:
        result["failures"] = sorted(n.decode() for n, code in items if code == b"FAILED")
    return [result]


# Some package recipes print the commands they run but no case
# outcomes. Keep those commands as execution evidence, without pass counts.
_INVOCATIONS = {
    "app-crypt/libscrypt": rb"LD_LIBRARY_PATH=\. \./reference",
    "mail-filter/maildrop": rb"diff -U 3 \./testsuite\.mailbot\.txt testsuite\.diff",
    "sys-block/mbuffer": rb"\./mbuffer \S[^\n]*",
    "dev-util/libtree": rb"(?:! )?(?:LD_LIBRARY_PATH=\S+ )?(?:! )?\.\./\.\./libtree \S.*",
    "app-text/bact": rb"\./bact_(?:learn|mkmodel|classify) \S.*",
    "app-misc/lockfile-progs": rb"bin/lockfile-(?:create|remove|check|touch) [^\n]*check/file\.lock",
    "app-shells/soapbox": rb'TEST \d+: cmd = LD_PRELOAD="\./libsoapbox.so" \S.*',
    "dev-ml/ocurl": rb"examples/test_(?:cb_exn|memory_leaks|lwt_unit)(?:\.opt)?",
    "dev-libs/libmateweather": rb"\./check-timezones\.sh \./Locations\.xml\.in",
    "dev-libs/libtimezonemap": rb"[ \t]*\./test-timezone \./data \|\| :",
}


def catch_report(text: bytes) -> list[dict]:
    """Keep the case verdicts separate from the assertions in one complete Catch footer."""
    if b"All tests passed (" in text:
        catch = re.findall(rb"^={24,} *\nAll tests passed \(([1-9]\d{0,11}) assertions? in "
                           rb"([1-9]\d{0,8}) test cases?\)$", text, re.M)
        if len(catch) == 1 and not re.search(rb"^(?:test cases|assertions) *:", text, re.M):
            assertions, cases = catch[0]
            return [{"unit": "Catch test cases", "pass": int(cases), "assertions": int(assertions)}]
        return []
    if b"test cases:" not in text or b"assertions:" not in text:
        return []
    if re.findall(rb"^(test cases|assertions) *:", text, re.M) != [b"test cases", b"assertions"]:
        return []
    counts = rb" +([1-9]\d{0,11}) +\| +(?:(\d{1,12}) passed +\| +)?([1-9]\d{0,11}) failed *"
    match = re.search(rb"^={24,} *\ntest cases:" + counts + rb"\nassertions:" + counts + rb"$", text, re.M)
    if not match:
        return []
    cases, passed, failed, checks, ok, bad = map(int, match.groups(b"0"))
    if cases != passed + failed or checks != ok + bad or failed > bad:
        return []
    return [{"unit": "Catch test cases", "pass": passed, "fail": failed, "assertions": checks,
             "failed_assertions": bad}]


def reports(package: str, text: bytes) -> list[dict]:
    """Parse normalized test logs. Keep each harness and its unit separate."""
    if found := suite_drivers.reports(package, text):
        return found
    if package == "net-misc/dropbear":
        return pytest_summaries(text)
    if found := suite_native.reports(package, text):
        return found
    if package == "app-shells/bash":
        # tests/run-all exits zero even after printing a diff. The number
        # of hunks is unstable. Compare scripts which printed differences.
        if b"Any output from any test, unless otherwise noted, indicates a possible anomaly" not in text:
            return []
        scripts = re.split(rb"^(run-[-\w.]+)$", text, flags=re.M)[1:]
        names = [name.decode() for name, part in zip(scripts[::2], scripts[1::2], strict=True)
                 if re.search(rb"^\d+(?:,\d+)?[acd]\d+(?:,\d+)?\n[<>] ", part, re.M)]
        return [{"unit": "Bash scripts", "total": len(scripts) // 2, "diff_scripts": len(names),
                 "scripts_with_diffs": names}] if scripts else []
    if package == "sys-apps/file":
        # The make target prints each classification. It does not emit
        # per-case verdicts. Require a matching output for every input.
        started = re.findall(rb"^Running test: ([^ \n]+/tests/[^ \n]+)$", text, re.M)
        replies = re.findall(rb"^([^ \n]+/tests/[^ \n]+)\.testfile: [^\n]+$", text, re.M)
        return [{"unit": "classifications", "total": len(started)}] if started and started == replies else []
    if package in {"net-misc/openrsync", "app-misc/mosquitto", "net-mail/cyrus-imapd"}:
        # Read each CUnit table separately. The functional checks also
        # emit intentional errors, ordinary diffs and file listings.
        out = []
        for m in re.finditer(rb"^Run Summary: +Type +Total +Ran +Passed +Failed +Inactive *\n"
                             rb" +suites +\d+ +\d+ +n/a +\d+ +\d+ *\n"
                             rb" +tests +(\d{1,8}) +(\d{1,8}) +(\d{1,8}) +(\d{1,8}) +(\d{1,8}) *$", text, re.M):
            total, ran, passed, failed, inactive = map(int, m.groups())
            if ran and ran == passed + failed and ran + inactive == total:
                out.append({"unit": "CUnit tests", "total": total, "pass": passed, "fail": failed, "skip": inactive})
        return out
    if package == "dev-embedded/libftdi":
        cases = re.findall(rb'^Running (\d{1,8}) test cases?\.\.\.$', text, re.M)
        left = re.findall(rb'^.*: Leaving test case "[^"\n]+"; testing time: .+$', text, re.M)
        if len(cases) == 1 and len(left) == int(cases[0]) > 0 and b"\n*** No errors detected\n" in text:
            return [{"unit": "tests", "pass": len(left)}]
        return []
    if package == "dev-util/ctags":
        # FIXED and known-bugs have their own counters. The error categories
        # can overlap. Don't add them to the number of cases that passed.
        pattern = (rb"^ +#passed: +(\d{1,8})\n +#FIXED: +(\d{1,8})\n"
                   rb" +#FAILED \(broken args\.ctags\?\): +(\d{1,8})\n"
                   rb" +#FAILED \(unexpected-exit-status\): +(\d{1,8})\n"
                   rb" +#FAILED \(unexpected-output\): +(\d{1,8})\n"
                   rb" +#TIMED-OUT \(\d+s\): +(\d{1,8})\n"
                   rb" +#skipped \(features\): +(\d{1,8})\n +#skipped \(languages\): +(\d{1,8})\n"
                   rb" +#known-bugs: +(\d{1,8})$")
        # Entries in each category are listed on tab-indented lines.
        summary = re.sub(rb"^\t[^\n]*\n", b"", text, flags=re.M)
        rows = []
        for m in re.finditer(pattern, summary, re.M):
            passed, fixed, args, status, output, timeout, feature, lang, known = map(int, m.groups())
            if passed + fixed + args + status + output + timeout:
                rows.append({"unit": "ctags results", "pass": passed, "fixed": fixed,
                             "fail": args + status + output, "timeout": timeout,
                             "skip": feature + lang, "known_bugs": known})
        return rows
    if package == "dev-ml/ocaml-sha":
        summary = re.sub(rb"^[\dT:+.-]+ [^ \n]+#00 I: ", b"", text, flags=re.M)
        return numeric(summary.decode(errors="replace"),
                       r"Cases: (\d+)\.\nTried: \1\.\nErrors: (\d+)\.\nFailures: (\d+)\.\n"
                       r"Skip: (\d+)\.\nTodo: (\d+)\.\nTimeout: (\d+)\.",
                       "total error fail skip todo timeout")
    if package in {"dev-ml/ocamlbuild", "media-libs/libxmp"}:
        # ocamlbuild prints a description immediately after a fixed-width
        # label. libxmp emits progress dots without per-case identities.
        if package == "dev-ml/ocamlbuild":
            items = re.findall(rb"^\[(PASSED|FAILED|SKIPPED)\] +\S[^\n]*$", text, re.M)
        else:
            items = re.findall(rb"^Testing \.{2,8192} (pass|fail)$", text, re.M)
        if not items:
            return []
        kinds = Counter(code.lower()[:4] for code in items)
        if not kinds[b"pass"] + kinds[b"fail"]:
            return []
        return [{"unit": "test results" if package == "dev-ml/ocamlbuild" else "test suites",
                 "pass": kinds[b"pass"], "fail": kinds[b"fail"], "skip": kinds[b"skip"]}]
    if package in {"dev-libs/bglibs", "dev-libs/libvterm"}:
        if b">>> Completed testing " + package.encode() + b"-" not in text:
            return []
        pattern = (rb"^Testing [-+./\w]+\.c$" if package == "dev-libs/bglibs"
                   else rb"^\*\* t/[-+.\w]+\.test \*\*$")
        n = len(re.findall(pattern, text, re.M))
        return [{"unit": "test files", "total": n}] if n else []
    if package in _INVOCATIONS:
        pattern = _INVOCATIONS[package]
        if b">>> Completed testing " + package.encode() + b"-" in text:
            count = len(re.findall(b"^" + pattern + b"$", text, re.M))
            if count:
                return [{"unit": "test program calls", "total": count}]
        return []
    if package == "sci-libs/spqr":
        runs = re.findall(rb"^\./(qr(?:simple|demo)c?) < \.\./Matrix/([-\w.]+\.mtx) \|\| exit 1$", text, re.M)
        if runs and b">>> Completed testing sci-libs/spqr-" in text:
            return [{"unit": "matrix runs", "total": len(runs), "programs": len({p for p, _ in runs}),
                     "matrices": len({f for _, f in runs})}]
        return []
    if package == "app-admin/sudo":
        blocks = re.findall(rb"^([-\w.]+): (\d{1,8}) tests run, (\d{1,8}) errors, \d{1,3}% success rate$", text, re.M)
        return [{"unit": "tests", "suite": label.decode(), "total": int(t), "error": int(e)}
                for label, t, e in sorted(blocks) if int(t)]
    if package == "dev-lang/nasm":
        # performtest.pl prints these messages after running nasm, including
        # when only one output lacks a golden file. Do not infer a verdict.
        missing = re.findall(rb"^Can't compare at ([-+./\w]+) file (\S+)$", text, re.M)
        if missing and b"performtest.pl --nasm=" in text:
            return [{"unit": "runs with missing comparisons", "total": len({n for n, _ in missing}),
                     "missing_comparisons": len(missing)}]
        return []
    if package == "sys-apps/haveged":
        pattern = rb"^(\d{1,8}) failed individual tests with THRESHOLD [.\d]+ on (\d{1,8}) individual tests$"
        return [{"unit": "individual tests", "total": int(t), "fail": int(f)}
                for f, t in re.findall(pattern, text, re.M) if 0 <= int(f) <= int(t) and int(t)]
    if package == "dev-libs/openpace":
        # Repeated labels can belong to distinct parameter sets.
        groups = re.findall(rb"^  .{1,150} +\.+ (ok|failed)$", text, re.M)
        if groups:
            return [{"unit": "test groups", "total": len(groups),
                     "pass": groups.count(b"ok"), "fail": groups.count(b"failed")}]
        return []
    if package == "app-admin/chrpath":
        results = re.findall(rb"^(success|failure): chrpath .+$", text, re.M)
        if results:
            return [{"unit": "checks", "total": len(results),
                     "pass": results.count(b"success"), "fail": results.count(b"failure")}]
        return []
    if package == "sci-mathematics/octave":
        return octave(text)
    if package == "dev-lang/gnucobol":
        return gnucobol(text)
    if package == "media-gfx/freecad":
        # Command line and GUI tests overlap. Keep the executable
        # names and their individual unittest summaries.
        parts = re.split(rb"^ \* /\S+/bin/(FreeCAD(?:Cmd)?) --run-test 0(?: |$)", text, flags=re.M)
        if len(set(parts[1::2])) != len(parts[1::2]):
            return []
        rows = []
        for name, block in zip(parts[1::2], parts[2::2], strict=True):
            for report in unittest_summaries(package, block):
                rows.append(dict(report, suite=name.decode("ascii")))
        return rows
    if package.startswith("dev-python/") and b" in " in text:
        return pytest_summaries(text) or unittest_summaries(package, text)
    if package == "dev-lang/ruby":
        data = text.decode(errors="replace")
        tests = numeric(data, r"(\d+) tests, (\d+) assertions, (\d+) failures, (\d+) errors, (\d+) skips",
                        "total assertions fail error skip", "Ruby tests")
        specs = numeric(data, r"(\d+) files, (\d+) examples, (\d+) expectations, (\d+) failures, (\d+) errors, (\d+) tagged",
                        "files total expectations fail error tagged", "Ruby examples")
        return tests + specs
    if not text:
        return []
    if package in {"dev-util/babeltrace", "sci-physics/rivet"}:
        # Automake combines script-level .trs results and individual TAP
        # assertions in this summary. Keep its unit distinct.
        matches = re.findall(rb"^# TOTAL: +(\d{1,8})\n# PASS: +(\d{1,8})\n# SKIP: +(\d{1,8})\n"
                             rb"# XFAIL: +(\d{1,8})\n# FAIL: +(\d{1,8})\n# XPASS: +(\d{1,8})\n"
                             rb"# ERROR: +(\d{1,8})$", text, re.M)
        return [{"unit": "Automake results", "total": t, "pass": p, "skip": s, "xfail": x,
                 "fail": f, "xpass": u, "error": e}
                for t, p, s, x, f, u, e in (map(int, m) for m in matches) if t > s and p + s + x + f + u + e == t]
    if package == "media-gfx/jp2a":
        matches = re.findall(rb"^Tests OK +: +(\d{1,8}) of (\d{1,8}) +\( *\d+%\)\n"
                             rb"Tests FAILED: +(\d{1,8}) of (\d{1,8}) +\( *\d+%\)$", text, re.M)
        return [{"unit": "tests", "pass": int(p), "fail": int(f), "total": int(t)}
                for p, t, f, u in matches if t == u and int(t) and int(p) + int(f) == int(t)]
    if package == "mail-client/s-nail":
        # The number before "tests" excludes the separately reported skips.
        matches = re.findall(rb"^(\d{1,8}) tests: (\d{1,8}) ok, (\d{1,8}) failure\(s\)\. +"
                             rb"(\d{1,8}) test\(s\) skipped$", text, re.M)
        return [{"unit": "tests", "pass": int(p), "fail": int(f), "skip": int(k)}
                for t, p, f, k in matches if int(t) and int(p) + int(f) == int(t)]
    if package == "dev-util/ftnchek":
        failures = re.findall(rb"^====> Differences found in ([-.\w]+) test <====$", text, re.M)
        if not failures and b"No differences found.  Check successful." in text:
            return [{"unit": "completed suites", "pass": 1}]
        if failures and b"There were differences.  Check failed." in text:
            return [{"unit": "comparisons", "fail": len(failures), "failures": sorted(f.decode() for f in failures)}]
        return []
    if package == "games-arcade/open-supaplex":
        # Each level set has its own report. Accept only the complete overall result.
        blocks = re.findall(rb"^ - Passed: +(\d{1,8})\n - Failed: +(\d{1,8})\n - Total: +(\d{1,8})$", text, re.M)
        numbers = [tuple(map(int, row)) for row in blocks]
        if len(numbers) > 1 and all(p + f == t for p, f, t in numbers):
            p, f, t = numbers[-1]
            if t and tuple(sum(col) for col in zip(*numbers[:-1])) == (p, f, t):
                return [{"unit": "tests", "pass": p, "fail": f, "total": t}]
        return []
    if package == "dev-libs/ffcall":
        # Each minitest runs the native and foreign calls. The make
        # recipe then checks for unmatched output. Count runs, not passes.
        checks = re.findall(rb"^\./(minitests(?:-c\+\+)?) > \1\.out\n"
                            rb"LC_ALL=C uniq -u < \1\.out > (\1\.output\.[-\w.]+)\n"
                            rb"test '!' -s \2$", text, re.M)
        return [{"unit": "minitest comparisons", "total": len(checks)}] if checks else []
    if package in {"app-admin/socklog", "sys-process/runit"}:
        # check-local lists each binary and announces the individual checks.
        m = re.search(rb"^\./check-local ([-a-z0-9 ]+)$", text, re.M)
        names = re.findall(rb"^Checking ([-a-z0-9]+)\.\.\.$", text, re.M)
        if names and m and names == m[1].split():
            return [{"unit": "check-local programs", "total": len(names)}]
        return []
    if package == "sys-apps/pick":
        scripts = re.findall(rb"^sh \S+/tests/pick-test\.sh -b \S+/tests/pick-test (\S+\.t)$", text, re.M)
        if scripts and len(set(scripts)) == len(scripts) and b">>> Completed testing sys-apps/pick-" in text:
            return [{"unit": "test scripts", "total": len(scripts)}]
        return []
    if package == "app-arch/mscompress":
        checks = [b"../mscompress test.txt", b"../msexpand < test.txt_ > test.new",
                  b"diff -q test.compressed test.txt_", b"diff -q test.new test.txt"]
        lines = set(text.splitlines())
        if all(c in lines for c in checks) and b">>> Completed testing app-arch/mscompress-" in text:
            return [{"unit": "file comparisons", "total": 2}]
        return []
    if package == "sys-process/xjobs":
        # The ebuild deliberately runs dummy jobs that return nonzero.
        # The worker tally is not a count of failed tests.
        m = re.search(rb"^summary: (\d{1,8}) failed, (\d{1,8}) succeeded, executed in [\d.]+s$", text, re.M)
        if m and b"./runtest1.sh" in text and b'The "failed" tally is from xjobs' in text:
            failed, ok = map(int, m.groups())
            if failed + ok:
                return [{"unit": "dummy jobs", "total": failed + ok, "nonzero_jobs": failed}]
        return []
    if package == "sci-libs/scotch":
        commands = re.findall(rb"^\./(test_[-\w]+)(?: .*)?$", text, re.M)
        if commands and b">>> Completed testing sci-libs/scotch-" in text:
            return [{"unit": "test program calls", "total": len(commands), "programs": len(set(commands))}]
        return []
    if package == "sci-libs/nlopt":
        # The test recipe loops over optimizers and objective functions.
        hits = re.findall(rb"^Found minimum f = \S+ after \d+ evaluations \(numevals = \d+\)\.$", text, re.M)
        return [{"unit": "optimization runs", "total": len(hits)}] if hits else []
    if package == "dev-lang/mlton":
        # Several executions may share the same label. The driver prints a
        # diff without necessarily failing make. Preserve the differences.
        tested = re.findall(rb"^testing ([-\w+.]+)$", text, re.M)
        failed = re.findall(rb"^([-\w+.]+): difference with .*$", text, re.M)
        if tested and not (Counter(failed) - Counter(tested)):
            result = {"unit": "regression runs", "total": len(tested), "fail": len(failed)}
            if 0 < len(failed) <= 200:
                result["failures"] = sorted(n.decode() for n in failed)
            return [result]
        return []
    if package == "media-libs/svt-av1":
        # These are dispatch completions. A duration does not establish a pass.
        return progress_total(text)
    if package == "dev-lang/ghc":
        # The driver runs some tests under several configurations. Only
        # test cases, not the smaller number of test names, reconcile.
        pattern = (rb"^ +(\d{1,8}) total tests, which gave rise to\n +(\d{1,8}) test cases, of which\n"
                   rb" +(\d{1,8}) were skipped\n +(\d{1,8}) had missing libraries\n+"
                   rb" +(\d{1,8}) expected passes\n +(\d{1,8}) expected failures\n+"
                   rb" +(\d{1,8}) caused framework failures\n +(\d{1,8}) caused framework warnings\n"
                   rb" +(\d{1,8}) unexpected passes\n +(\d{1,8}) unexpected failures\n"
                   rb" +(\d{1,8}) unexpected stat failures\n +(\d{1,8}) fragile tests$")
        rows = []
        for m in re.finditer(pattern, text, re.M):
            n, t, s, missing, p, x, e, warnings, u, f, stat, fragile = map(int, m.groups())
            if t > s and t == s + p + x + u + f + stat + fragile:
                rows.append(dict(unit="GHC test cases", tests=n, total=t, skip=s, missing_libraries=missing,
                                 xfail=x, error=e, warnings=warnings, xpass=u, fail=f + stat, fragile=fragile,
                                 **{"pass": p}))
        return rows
    if package == "dev-lang/ocaml":
        pattern = (rb"^Summary:\n +(\d{1,8}) tests passed\n +(\d{1,8}) tests skipped\n"
                   rb" +(\d{1,8}) tests failed\n +(\d{1,8}) tests not started [^\n]*\n"
                   rb" +(\d{1,8}) unexpected errors\n +(\d{1,8}) tests considered$")
        rows = []
        for m in re.finditer(pattern, text, re.M):
            passed, skipped, failed, waiting, errors, total = map(int, m.groups())
            if passed + failed and passed + skipped + failed + waiting == total:
                rows.append({"unit": "tests", "pass": passed, "skip": skipped, "fail": failed,
                             "not_started": waiting, "error": errors, "total": total})
        return rows
    if package == "dev-lang/perl" or package.startswith("dev-perl/"):
        # A phase can fail in teardown after a successful TAP run. The TAP
        # count can include skips. Preserve FAIL with zero tests only as a
        # diagnostic beside another run with real test activity.
        results = [{"unit": "TAP results", "files": int(m[1]), "total": int(m[2]), "result": m[3].decode()}
                   for m in re.finditer(rb"^Files=([1-9]\d{0,7}), Tests=(\d{1,10}), [^\n]*\nResult: (PASS|FAIL)$",
                                        text, re.M)
                   if int(m[2]) or m[3] == b"FAIL"]
        return results if any(r["total"] for r in results) else []
    if package == "app-text/pdfio":
        # One run exceeds the capture limit by several times. These figures
        # only count messages in the retained tail, never the whole suite.
        hits = Counter(re.findall(rb"^pdfio\w+\([^\n]{0,512}\): (PASS|FAIL)(?: .*)?$", text, re.M))
        return [{"unit": "log tail messages", "pass": hits[b"PASS"], "fail": hits[b"FAIL"]}] if hits else []
    if package in {"sys-devel/binutils", "dev-libs/libffi", "dev-libs/libffi-compat"}:
        return dejagnu(text)
    if package.startswith(("llvm-core/", "llvm-runtimes/")):
        return lit(text)
    if package not in SUMMARIES and package not in NAMED and package not in RUNS and package not in {
        "dev-db/sqlite", "dev-lang/c-intercal", "dev-build/gn", "dev-lang/python",
    } and not package.startswith(("dev-java/", "dev-libs/tree-sitter-")):
        if found := catch_report(text):
            return found
        # Gentoo also runs pytest for packages outside dev-python.
        # Require the eclass XML marker before accepting a summary
        # where Python need not be the primary test harness.
        if (b"/temp/pytest-xml/" in text
                and re.search(rb"^-+ generated xml file: /[^\n]+/temp/pytest-xml/[^/\n]+\.xml -+$", text, re.M)):
            return pytest_summaries(text)
        return []
    s = "\n".join(line.strip() for line in text.decode(errors="replace").splitlines())
    if package in RUNS:
        start, end = RUNS[package]
        begun = False
        count = 0
        for line in s.splitlines():
            if line.startswith(start):
                begun = True
            elif line == end and begun:
                count += 1
                begun = False
        return [{"unit": "completed suites", "pass": count}] if count else []
    if package == "dev-lang/python":
        # CPython's run count includes skips. Preserve these as run/skip.
        pattern = (r"^Total tests: run=(\d{1,3}(?:,\d{3})*) skipped=(\d{1,3}(?:,\d{3})*)\n"
                   r"Total test files: run=\d+/\d+[^\n]*\nResult: SUCCESS$")
        rows = []
        for m in re.finditer(pattern, s, re.M):
            if max(map(len, m.groups())) <= 15:
                run, skip = (int(value.replace(",", "")) for value in m.groups())
                if run > skip:
                    rows.append({"unit": "tests", "total": run, "skip": skip})
        return rows
    if package == "dev-db/sqlite":
        return sqlite(s)
    if package.startswith("dev-libs/tree-sitter-"):
        return numeric(s, r"Total parses: (\d+); successful parses: (\d+); failed parses: (\d+);.*",
                       "total pass fail", "parses")
    if package.startswith("dev-java/"):
        return numeric(s, r"OK \((\d+) tests?\)", "pass") + numeric(
            s, r"\[ +(\d+) tests successful +\]\n\[ +(\d+) tests failed +\]", "pass fail")
    if package == "dev-lang/c-intercal":
        failed = re.findall(r"^Regression test of (.{1,192}) FAILED\.$", s, re.M)
        passed = re.findall(r"^Regression test of .{1,192} succeeded\.$", s, re.M)
        if not (failed or passed):
            return []
        r = {"unit": "regression messages", "pass": len(passed), "fail": len(failed),
             "total": len(failed) + len(passed)}
        if 0 < len(failed) <= 200:
            r["failures"] = sorted(failed)
        return [r]
    if package == "dev-build/gn":
        progress = re.findall(r"^\[(\d{1,9})/(\d{1,9})\] \S+$", s, re.M)
        size = len(progress)
        if size and "\nPASSED\n" in s and all(int(i) == n and int(j) == size for n, (i, j) in enumerate(progress, 1)):
            return [{"unit": "tests", "pass": size}]
        return []
    if package in NAMED:
        hits = re.findall("^" + NAMED[package] + "$", s, re.M)
        return [{"unit": "pass messages", "pass": len(hits)}] if hits else []
    rows = numeric(s, *SUMMARIES[package])
    if package in ("dev-ml/ounit2", "dev-ml/ppx_bin_prot"):
        # Dune prints one anonymous result per completed process.
        # Compare the multiset, preserving even equal-sized suites.
        rows.sort(key=lambda r: r["pass"])
    if package == "sys-devel/sparse":
        for row in rows:
            if row["fail"] and f'{row["fail"]} of them are known to fail' in s:
                row["expected"] = row["fail"]
    return rows


def adverse(rows: list[dict]) -> int:
    # Pytest reports strict unexpected passes as failures. A non-strict
    # xpass is diagnostic only. DejaGNU and lit count XPASS as adverse.
    return sum(sum(r.get(k, 0) for k in ("fail", "error", "timeout", "unresolved", "kpass", "subtests_failed", "regression", "diff_scripts"))
               + (0 if r["unit"] == "pytest results" else r.get("xpass", 0))
               + int(r.get("result") == "FAIL") - r.get("expected", 0) for r in rows)


def extra_failures(ref: list[dict], bald: list[dict]) -> list[str]:
    """Compare like reports. A missing, extra or non-comparable run needs review."""
    if not ref or len(ref) != len(bald):
        return []
    diff = []
    for i, (a, b) in enumerate(zip(ref, bald)):
        if (a["unit"] != b["unit"] or a.get("suite") != b.get("suite")
                or a.get("total") != b.get("total")):
            continue
        if b.get("failures") and (a.get("failures") or not adverse([a])):
            added = Counter(b["failures"]) - Counter(a.get("failures", []))
            if added:
                diff.extend(f"report {i}: {n}" for n in sorted(added.elements()))
                continue
        if adverse([b]) > adverse([a]):
            diff.append(f"report {i}: more errors")
    return diff


def transitions(ref: dict[str, str], bald: dict[str, str]) -> dict[str, int]:
    """Record both directions, including changes to and from skip or absent."""
    changed = Counter()
    for name in ref.keys() | bald.keys():
        a = ref.get(name, "absent")
        b = bald.get(name, "absent")
        if a != b:
            changed[f"{a}_to_{b}"] += 1
    return dict(sorted(changed.items()))


def progress_total(text: bytes) -> list[dict]:
    matches = re.finditer(rb"^\[(\d{1,8})/(\d{1,8})\] ([^\n]{1,256})$", text, re.M)
    total = 0
    count = 0
    for m in matches:
        i, size = int(m[1]), int(m[2])
        if i == 0 and not total and m[3] == b"Running tests...":
            total = size
        elif total and i == count + 1 and total == size and re.fullmatch(rb".+ \(\d+ ms\)", m[3]):
            count += 1
        else:
            return []
    return [{"unit": "completed tests", "total": total}] if total and count == total else []


# Only accept unambiguous per-case statuses in these custom suites.
# If a name occurs twice, never let a later success hide an earlier failure.
_CASES = {
    "sys-apps/checkpolicy": (rb"==== ([-\w.]+\.conf) (success|failure)", False),
    "dev-libs/lzo": (rb"(Alignment|Checksum|Simple compression|miniLZO simple compression) test (passed|failed)\.", False),
    "media-radio/xastir": (rb" *(\d+: .{1,180}?) +(ok|FAILED|SKIP)(?: \(.+\))?", False),
    "net-libs/miniupnpc": (rb"(testreplyparse/[-.\w]+\.xml) : (passed|failed)", False),
    "sys-cluster/lmod": (rb"(passed|failed) +R +[\d.]+ +(rt/[-+./\w]+) *", True),
    "sys-libs/talloc": (rb"(success|failure): ([-+./ \w]{1,140}?)(?: \[)?", True),
    # Nim runs a source file once per requested compiler backend and
    # option set. Retain the flags and remove only the elapsed time.
    "dev-lang/nim": (rb"(PASS|SKIP|FAIL): ((?:tests|lib|tools)/.{1,4096}?)(?: \( *[\d.]+ sec\))?", True),
    "sci-mathematics/palp": (rb"Checking (.{1,190})\.\.\. (PASS|FAIL|SKIP)(?: \(.*\))?", False),
    "dev-scheme/mit-scheme": (rb'(PASSED|FAILED): "([-/.\w]+)"', True),
    "net-misc/chrony": (rb"Testing +([-\w]+) +(PASS|FAIL)(?: \(on line \d+\))?", False),
    "mail-client/neomutt": (rb"Test (.{1,140})\.\.\. +\[ (OK|FAILED) \] *", False),
    "net-misc/bird": (rb"(obj/[-./\w]+) +[\d.]+s +\[ (OK|FAILED) \] *", False),
    "app-text/diction": (rb"\./test/(test\d+): .{1,192}\.\.\. (passed|failed)", False),
    "dev-lang/bas": (rb"\./test/(test\d+): .{1,192}\.\.\. (passed|failed)", False),
    "sci-mathematics/cubicle": (rb"(examples/[-\w.]+\.cub) +(OK|FAIL)", False),
    "sci-geosciences/gpscorrelate": (rb"Test (test\d+) (PASSED|FAILED)", False),
    "app-misc/fslurp": (rb"(\w+Test) \.+(PASSED|FAILED)", False),
    "media-libs/libvorbis": (rb" +(vorbis_\S+\.ogg) : (ok|failed)", False),
    "sys-libs/tevent": (rb"(success|failure): ([-\w.]+)", True),
    "net-dns/unbound": (rb"(\./testdata/[-\w.]+\.rpl) +(OK|FAILED)", False),
}
for _binding in ("cdb", "gl", "kakasi", "mecab", "qdbm"):
    _CASES["dev-scheme/gauche-" + _binding] = (rb"Testing (.{1,140}) \.\.\. +(passed|failed)\.", False)


def simple_cases(package: str, text: bytes) -> dict[str, str]:
    pattern, reversed_fields = _CASES[package]
    result = {}
    for fields in re.findall(b"^" + pattern + b"$", text, re.M):
        name, code = fields[::-1] if reversed_fields else fields
        key = "case:" + name.decode(errors="replace")
        if code == b"SKIP":
            result.setdefault(key, "skip")
        elif result.get(key) != "fail":
            result[key] = "pass" if code.lower() in {b"pass", b"passed", b"ok", b"success"} else "fail"
    return result


def go_packages(text: bytes) -> dict[str, str]:
    """Go's distribution tests run a package repeatedly with different settings."""
    if b"##### Testing packages." not in text:
        return {}
    section = ""
    seen = Counter()
    results = {}
    for line in text.splitlines():
        if line.startswith(b"##### "):
            section = line[6:262].decode(errors="replace").strip()
        elif section and line.startswith((b"ok ", b"ok\t", b"FAIL\t")):
            match = re.fullmatch(rb"(ok|FAIL)[ \t]+([-\w./]+)[ \t]+[\d.]+s(?:[ \t]+.*)?", line)
            if match:
                key = f"go:{section}:{match[2].decode()}"
                seen[key] += 1
                status = "pass" if match[1] == b"ok" else "fail"
                if status == "pass" and b"[no tests to run]" in line:
                    status = "skip"
                results[f"{key}#{seen[key]}"] = status
    return results


def node_cases(text: bytes) -> dict[str, str]:
    """Node's TAP reporter has no hyphen and marks known flaky tests with TODO.

    A test can have multiple variants with the same name. Compare the multiset
    of outcomes for each name, independent of parallel completion order.
    """
    plans = re.findall(rb"^1\.\.([1-9]\d{0,7})$", text, re.M)
    if len(plans) != 1 or b"Bail out!" in text:
        return {}
    lines = re.findall(rb"^(not ok|ok) (\d{1,8}) ((?:message|parallel|sequential)/\S+)"
                       rb"(?: # (skip|TODO) .*)?$", text, re.M)
    if len(lines) != int(plans[0]):
        return {}
    cases = {}
    for i, (code, num, name, directive) in enumerate(lines, 1):
        if int(num) != i or (directive == b"skip" and code != b"ok"):
            return {}
        status = "skip" if directive == b"skip" else "pass" if code == b"ok" else "fail"
        cases.setdefault(name.decode(errors="replace"), []).append(status)
    results = {f"node:{name}#{i}": code for name, outcomes in cases.items()
               for i, code in enumerate(sorted(outcomes), 1)}
    # The ebuild runs the C++ tests before the JS driver. Check both the
    # run and completion lists to avoid counting the repeated failure list.
    started = re.findall(rb"^\[ RUN +\] (\S+)$", text, re.M)
    ended = re.findall(rb"^\[ +(OK|SKIPPED|FAILED) +\] (\S+) \(\d+ ms\)$", text, re.M)
    count = re.findall(rb"^\[==========\] (\d{1,8}) tests? from .* ran\.", text, re.M)
    if (started and len(count) == 1 and len(started) == len(set(started)) == int(count[0])
            and started == [name for _, name in ended]):
        codes = {b"OK": "pass", b"SKIPPED": "skip", b"FAILED": "fail"}
        results.update({"cctest:" + name.decode(errors="replace"): codes[code] for code, name in ended})
    return results


def qtest_cases(text: bytes, *, quoted: bool) -> dict[str, str]:
    """Accept only complete QTest blocks consistent with the final counts."""
    all_rows = {}
    codes = {b"PASS": "pass", b"SKIP": "skip", b"FAIL!": "fail", b"XPASS": "fail"}
    current = None
    for line in text.splitlines():
        # TeXstudio quotes each line. QLC+ streams the raw output.
        if quoted:
            if len(line) < 2 or not (line.startswith(b'"') and line.endswith(b'"')):
                continue
            line = line[1:-1]
        if start := re.fullmatch(rb"\*{9} Start testing of (\w+) \*{9}", line):
            current = start[1]
            counts = Counter()
            rows = {}
            totals = None
        elif current and line.startswith(b"Totals: "):
            match = re.fullmatch(rb"Totals: (\d{1,8}) passed, (\d{1,8}) failed, (\d{1,8}) skipped, "
                                 rb"0 blacklisted, [\d.]+ms", line)
            if match:
                totals = tuple(map(int, match.groups()))
        elif current and line == b"********* Finished testing of " + current + b" *********":
            if totals == (counts["pass"], counts["fail"], counts["skip"]):
                for label, outcomes in rows.items():
                    all_rows.setdefault(label, []).extend(outcomes)
            current = None
        elif current:
            match = re.fullmatch(rb"(PASS|SKIP|FAIL!|XPASS) +: (\w+::\w+\(.{0,1024}?\))(?: .*)?", line)
            if match and match[2].startswith(current + b"::"):
                status = codes[match[1]]
                counts[status] += 1
                rows.setdefault(match[2].decode(errors="replace"), []).append(status)
    # One parameter label can appear several times and a suite may repeat.
    return {f"qt:{label}#{i}": status for label, outcomes in all_rows.items()
            for i, status in enumerate(sorted(outcomes), 1)}


def script_results(package: str, text: bytes) -> dict[str, str]:
    if results := suite_drivers.named(package, text):
        return results
    if package == "net-dialup/freeradius":
        return suite_native.freeradius(text)[1]
    if package == "dev-tcltk/mysqltcl":
        return suite_native.mysqltcl(text)[1]
    if package == "media-sound/dcadec":
        return suite_native.dcadec(text)
    if package == "sys-apps/fix-gnustack":
        return suite_native.gnustack(text)
    if package == "net-libs/pjproject":
        return suite_native.pjproject(text)[1]
    if package == "sci-libs/openblas":
        return suite_native.openblas(text)[1]
    if package == "sys-process/numactl":
        return suite_native.numactl(text)
    if package == "media-gfx/jp2a":
        return suite_native.jp2a(text, reports(package, text))
    if package == "x11-misc/dunst":
        return suite_native.greatest(text)[1]
    if package == "app-text/discount":
        return suite_native.discount(text)
    if package == "dev-python/pysvn":
        return suite_native.pysvn(text)
    if package == "media-sound/sox":
        return suite_native.sox(text)
    if package == "dev-libs/boron":
        return suite_native.boron(text)
    if package == "net-misc/openrsync":
        # The same names recur in distinct suites with different locales.
        cases = {}
        suite = None
        for line in text.splitlines():
            if line.startswith(b"Suite: "):
                suite = re.fullmatch(rb"Suite: ([-./\w]+)", line)
            elif line.startswith(b"Run Summary:"):
                suite = None
            elif suite and (m := re.fullmatch(rb" *Test: ([-./\w]+) \.\.\.(passed|failed)", line)):
                key = "cunit:" + suite[1].decode() + ":" + m[1].decode()
                if key in cases:
                    return {}
                cases[key] = "pass" if m[2] == b"passed" else "fail"
        return cases
    if package == "dev-lua/lua-cjson":
        cases = re.findall(rb"^==> Test \[(\d{1,7})\] ([^\n]{1,256}): (PASS|FAIL)$", text, re.M)
        if not cases or not all(i == int(n) for i, (n, _, _) in enumerate(cases, 1)):
            return {}
        return {"lua:" + n.decode() + ":" + label.decode(errors="replace"): code.decode().lower()
                for n, label, code in cases}
    if package == "media-libs/game-music-emu":
        # GNU parallel prints its progress bar over the command output.
        if re.search(rb"^parallel --bar \./test\.sh \{\} ::: \.\./test\.nsf *$", text, re.M):
            if re.search(rb"(?<!\S)test\.nsf\.out differed$", text, re.M):
                return {"audio:test.nsf": "fail"}
            if re.search(rb"(?<!\S)All checks has been passed!$", text, re.M):
                return {"audio:test.nsf": "pass"}
        return {}
    if package in ("app-office/texstudio", "app-misc/qlcplus"):
        return qtest_cases(text, quoted=package == "app-office/texstudio")
    if package == "dev-util/splint":
        # The recipe checks each expected-output file, then echoes FAIL
        # after a difference. The loop can still return success at the end.
        if b"\nTests:\n" not in text or b">>> Completed testing dev-util/splint-" not in text:
            return {}
        checks = {}
        current = None
        for line in text.splitlines():
            match = re.fullmatch(rb"Checking ([-+.\w]+)\.\.\.", line)
            if match:
                current = "comparison:" + match[1].decode()
                if current in checks:
                    return {}
                checks[current] = "pass"
            elif line == b"*** FAIL ***":
                if current is None or checks[current] == "fail":
                    return {}
                checks[current] = "fail"
        return checks
    if package == "net-libs/gloox":
        # Several submakes print the same groups. Count each group once.
        groups = {}
        for m in re.finditer(rb"^([-\w:]+): (OK|[1-9]\d{0,7} test\(s\) failed)$", text, re.M):
            key = "group:" + m[1].decode()
            if groups.get(key) != "fail":
                groups[key] = "pass" if m[2] == b"OK" else "fail"
        return groups
    if package == "net-libs/nodejs":
        return node_cases(text)
    if package == "net-libs/loudmouth":
        # The program list is repeated in a second pass with logging.
        started = re.findall(rb"^TEST: (test-[-\w]+)\.\.\. \(pid=\d+\)$", text, re.M)
        ended = re.findall(rb"^(PASS|FAIL|SKIP): (test-[-\w]+)$", text, re.M)
        if not started or started != [name for _, name in ended]:
            return {}
        counts = Counter()
        cases = {}
        for code, name in ended:
            counts[name] += 1
            cases[f"program:{name.decode()}#{counts[name]}"] = code.decode().lower()
        return cases
    if package == "dev-libs/librdkafka":
        # run_local can abort before the final table. A test may report the
        # same failure more than once, including a parenthesized subtest.
        tests = {}
        for m in re.finditer(rb"^\[[^\n]{1,120}\] =+ Test (\d{4}_\w+) (PASSED|FAILED) =+$", text, re.M):
            key = "case:" + m[1].decode()
            if tests.get(key) != "fail":
                tests[key] = "pass" if m[2] == b"PASSED" else "fail"
        for name in re.findall(rb'^### Test "(\d{4}_\w+)(?: \([^"\n]*\))?" failed at ', text, re.M):
            tests["case:" + name.decode()] = "fail"
        return tests
    if package == "dev-lang/go":
        return go_packages(text)
    if package in _CASES:
        return simple_cases(package, text)
    if package != "net-irc/telepathy-idle":
        # Plain "go test" uses tab-separated package and elapsed time.
        # Ignore cached results, packages without files and build failures.
        result = {}
        for m in re.finditer(rb"^(ok  |FAIL)\t([-\w./+]+)\t\d+(?:\.\d+)?s(?: (\[no tests to run\]))?$", text, re.M):
            key = "go:" + m[2].decode()
            code = "fail" if m[1] == b"FAIL" else "skip" if m[3] else "pass"
            if code == "fail" or result.get(key, "skip") == "skip":
                result[key] = code
        return result
    started = re.findall(rb"^Testing ([-./\w]+\.py) \.\.\.$", text, re.M)
    ends = re.findall(rb"^(PASS|FAIL|SKIP): ([-./\w]+\.py)(?: \(\d+\))?$", text, re.M)
    if not started or started != [name for _, name in ends] or len(set(started)) != len(started):
        return {}
    if b"ModuleNotFoundError" in text and all(code == b"FAIL" for code, _ in ends):
        return {}
    return {"script:" + name.decode(): code.decode().lower() for code, name in ends}


def serial_automake(text: bytes) -> dict[str, str]:
    """Old Automake writes a verdict per script without creating .trs files."""
    if b"check-TESTS" not in text:
        return {}
    # Do not interpret arbitrary PASS lines outside a serial test harness.
    if not re.search(rb"^(?:All |\d+ of )?\d+ tests? (?:passed|failed)(?: out of \d+)?\.?$", text, re.M):
        return {}
    result = {}
    for code, name in re.findall(rb"^(PASS|FAIL|SKIP|XFAIL|XPASS): ([^\r\n]{1,512})$", text, re.M):
        key = "automake-serial:" + name.decode(errors="replace").strip()
        status = "pass" if code in {b"PASS", b"XFAIL"} else "skip" if code == b"SKIP" else "fail"
        if key in result:
            # One basename can occur in two test directories.
            if result[key] == "fail" or status == "skip":
                continue
        result[key] = status
    return result


# LastTest.log can say "Test Passed." for disabled or skipped tests.
# A complete CTest progress block plus its summary disambiguates them.
_CTEST_ROW = re.compile(
    rb"^[ \t]*(\d{1,9})[ \t]*/[ \t]*(\d{1,9})[ \t]+Test[ \t]+#[ \t]*(\d{1,9}):"
    rb"[ \t]*(.{1,4096}?)[ \t]*\.{2,}(?:[ \t]*|[^\n*]{0,45}\*{3})"
    rb"(Passed|Failed|Skipped|Not Run \(Disabled\)|Timeout|Not Run|Exception)(?=[ \t:]|$)", re.M,
)
_CTEST_TOTAL = re.compile(rb"^\d{1,3}% tests passed, (\d{1,9}) tests failed out of (\d{1,9})", re.M)


_CTEST_SPLIT_PASS = re.compile(
    rb"^[ \t]*\d{1,9}[ \t]*/[ \t]*(\d{1,9})[ \t]+Test[ \t]+#[ \t]*\d{1,9}:"
    rb"[ \t]*(.{1,4096}?)[ \t]+\.{2,}([^\s.*][^\n]{0,255}\n)"
    rb"[ \t]+Passed[ \t]+\d{1,8}(?:\.\d{1,8})? sec[ \t]*$", re.M,
)


def ctest_google_ids(results: Path, tests: dict[str, str]) -> None:
    """Prefer exact GoogleTest IDs over display names containing object bytes.

    CMake can print an object including pointers in a parameterized name.
    LastTest.log has the actual filter next to the name. Keep the display
    names if a filter is missing, ambiguous or would merge two cases.
    """
    prefix = "ctest:case:"
    raw = {name for name in tests if name.startswith(prefix) and "-byte object <" in name}
    if not raw:
        return
    ids = {}
    for path in results.rglob("LastTest.log"):
        if not path.is_file():
            continue
        lines = iter(path.read_text(errors="replace").splitlines())
        for line in lines:
            m = re.fullmatch(r"\d+/\d+ Testing: (([\w./]+)/\d+-byte object <[0-9A-Fa-f -]+>)", line)
            if not m or prefix + m[1] not in raw:
                continue
            if not re.fullmatch(r"\d+/\d+ Test: " + re.escape(m[1]), next(lines, "")):
                return
            command = next(lines, "")
            filters = re.findall(r'"--gtest_filter=([^"]*)"', command)
            if (not command.startswith("Command: ") or len(filters) != 1
                    or not re.fullmatch(re.escape(m[2]) + r"/\d+", filters[0])):
                return
            key = prefix + m[1]
            if ids.setdefault(key, prefix + filters[0]) != prefix + filters[0]:
                return
    if ids.keys() != raw:
        return
    updated = {ids.get(k, k): value for k, value in tests.items()}
    if len(updated) == len(tests):
        tests.clear()
        tests.update(updated)


def ctest(text: bytes, tests: dict[str, str]) -> dict | None:
    """Replace only a single, fully reconciled CTest schedule. Leave mixed suites intact."""
    if b"tests passed," not in text:
        return None
    summaries = list(_CTEST_TOTAL.finditer(text))
    if len(summaries) != 1:
        return None
    summary = summaries[0]
    rows = list(_CTEST_ROW.finditer(text))
    n = len(rows)
    if n + 1 == len(tests) and all(key.startswith("ctest:") for key in tests):
        # A concurrent write can split the padded row from its status.
        # Only join a single split pass corroborated by LastTest.log.
        splits = list(_CTEST_SPLIT_PASS.finditer(text, 0, summary.start()))
        if len(splits) == 1 and int(splits[0][1]) == len(tests):
            m = splits[0]
            name = m[2].decode(errors="replace").strip()
            matches = [v for k, v in tests.items() if k.split(":", 2)[-1].strip() == name]
            if matches == ["pass"] and not any(r[4].decode(errors="replace").strip() == name for r in rows):
                text = text[:m.start(3)] + text[m.end(3):]
                summary, = _CTEST_TOTAL.finditer(text)
                rows = list(_CTEST_ROW.finditer(text))
                n = len(rows)
    if not n or summary.start() < rows[-1].end():
        return None
    if (any(int(m[2]) != n for m in rows)
            or {int(m[1]) for m in rows} != set(range(1, n + 1))
            or len({int(m[3]) for m in rows}) != n):
        return None
    disabled = sum(m[5] == b"Not Run (Disabled)" for m in rows)
    skipped = sum(m[5] == b"Skipped" for m in rows)
    passed = sum(m[5] == b"Passed" for m in rows)
    failed, total = map(int, summary.groups())
    if total != n - disabled or total != passed + failed + skipped:
        return None
    standalone = len(tests) <= n and all(name.startswith("ctest:") for name in tests)
    if standalone:
        standalone = len({name.split(":", 2)[1] for name in tests}) <= 1
    if standalone and tests:
        # A complete schedule can coexist with a log for another project.
        # An equal number of cases does not establish that it covers them.
        names = {m[4].decode(errors="replace").strip() for m in rows}
        standalone = all(len(parts := key.split(":", 2)) == 3 and parts[2].strip() in names for key in tests)
    if standalone:
        tests.clear()
        # A generator can discover tests in a different order between
        # builds. Test numbers disambiguate repeated names only.
        frequency = Counter(m[4].decode(errors="replace").strip() for m in rows)
        for m in rows:
            name = m[4].decode(errors="replace").strip()
            code = m[5]
            key = f"ctest:case:{name}" if frequency[name] == 1 else f"ctest:#{int(m[3])}:{name}"
            tests[key] = "pass" if code == b"Passed" else "skip" if code in {b"Skipped", b"Not Run (Disabled)"} else "fail"
    # CTest includes missing executables in "failed". Preserve that count
    # and expose the subset that did not start separately.
    return dict(passed=passed, failed=failed, skipped=skipped, disabled=disabled,
                scheduled=n, standalone=standalone, not_run=sum(m[5] == b"Not Run" for m in rows))


_LIT_CODES = {
    b"Passed": "pass", b"Expectedly Failed": "xfail", b"Flaky Passed": "flaky_pass",
    b"Unsupported": "unsupported", b"Skipped": "skip", b"Failed": "fail",
    b"Timed Out": "timeout", b"Unexpectedly Passed": "xpass", b"Unresolved": "unresolved",
}
_LIT_ROW = re.compile(rb"[ \t]+([a-zA-Z ]{1,32}):[ \t]+(\d{1,9}) \([\d.]+%\)$")


_LIT_PROBLEM = re.compile(
    rb"(FAIL|XPASS|TIMEOUT|UNRESOLVED): ([-\w.]+ :: [-\w./+: ()]{1,512}) \(\d+ of \d+\)"
)
_LIT_GROUP = {b"FAIL": "fail", b"XPASS": "xpass", b"TIMEOUT": "timeout", b"UNRESOLVED": "unresolved"}


def lit(text: bytes) -> list[dict]:
    """Accept each complete LLVM lit summary, preserving distinct status codes."""
    rows = []
    remaining = 0
    pending = []
    for line in text.splitlines():
        if event := _LIT_PROBLEM.fullmatch(line):
            pending.append((_LIT_GROUP[event[1]], event[2].decode()))
        if line.startswith(b"Total Discovered Tests: "):
            problems, pending = pending, []
            n = line.removeprefix(b"Total Discovered Tests: ").strip()
            remaining = int(n) if n.isdigit() and len(n) <= 9 else 0
            counts = {"total": remaining}
        elif remaining:
            match = _LIT_ROW.fullmatch(line)
            key = _LIT_CODES.get(match[1].rstrip()) if match else None
            if key is None or key in counts or int(match[2]) > remaining:
                remaining = 0
                continue
            counts[key] = int(match[2])
            remaining -= counts[key]
            if not remaining and counts.get("unsupported", 0) + counts.get("skip", 0) < counts["total"]:
                # A truncated tail may retain the summary but omit failing labels.
                if problems and all(sum(code == k for code, _ in problems) == counts.get(k, 0)
                                    for k in _LIT_GROUP.values()):
                    counts["failures"] = sorted(name for _, name in problems)
                rows.append(dict(unit="lit tests", **counts))
    # Ninja may finish the sub-suites in a different order on a retry.
    return sorted(rows, key=lambda row: row["total"])


def tap(text: bytes) -> dict[str, str]:
    """Require one complete numbered TAP plan without nested suites or TODOs."""
    if b"1.." not in text or b"Bail out!" in text or b"# TODO" in text:
        return {}
    plans = re.findall(rb"^1\.\.([1-9]\d{0,7})[ \t]*$", text, re.M)
    if len(plans) != 1:
        return {}
    plan = int(plans[0])
    tests = {}
    for m in re.finditer(rb"^(not ok|ok) (\d{1,8}) - ([^\r\n]{1,1024})$", text, re.M):
        if int(m[2]) != len(tests) + 1:
            return {}
        name, skip, _ = m[3].partition(b" # SKIP")
        key = "tap:" + name.decode(errors="replace").strip()
        if key in tests or (skip and m[1] == b"not ok"):
            return {}
        tests[key] = "skip" if skip else "pass" if m[1] == b"ok" else "fail"
    return tests if len(tests) == plan else {}


def dejagnu(text: bytes) -> list[dict]:
    """Keep distinct harness summaries separate, including expected failures."""
    if b" Summary ===" not in text:
        return []
    reports = []
    for m in re.finditer(rb"^[ \t]*=== ([\w.+-]+) Summary ===[ \t]*\n+(?:# of [a-z ]+[ \t]+\d{1,9}\n)+", text, re.M):
        counts = {}
        for label, n in re.findall(rb"^# of ([a-z ]+?)[ \t]+(\d{1,9})$", m[0], re.M):
            key = suite_gnu.LABELS.get(label)
            if not key or key in counts:
                break
            counts[key] = int(n)
        else:
            if any(v for k, v in counts.items() if k not in {"untested", "unsupported"}):
                reports.append(dict(unit="DejaGNU results", suite=m[1].decode(), **counts))
    return reports
