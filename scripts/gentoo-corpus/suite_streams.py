"""Read the line-oriented Rust, Go and GoogleTest harnesses, preserving their counting units."""
from __future__ import annotations

from collections import Counter
import json
import re


def pytest_before_abort(text: bytes) -> dict[str, str]:
    """Keep explicit single-line outcomes when a fatal exit prevented a JUnit flush."""
    if b"Fatal Python error:" not in text or text.count(b" test session starts ") != 1:
        return {}
    cmd = re.findall(rb"^python3(?:\.\d+)? -m pytest -vv [^\n]+$", text, re.M)
    roots = re.findall(rb"^rootdir: /[^\n]+/work/([\w.+-]+)$", text, re.M)
    if (len(cmd) != 1 or len(roots) != 1 or b" --junit-xml=" not in cmd[0]
            or b" -o junit_family=xunit1" not in cmd[0] or b"junit_prefix" in cmd[0]):
        return {}
    body = text.split(b"Fatal Python error:", 1)[0]
    collection = re.findall(rb"^collecting \.\.\. collected (\d{1,8}) items?"
                            rb"(?: / (\d{1,8}) deselected / (\d{1,8}) selected)?$", body, re.M)
    if len(collection) != 1:
        return {}
    total, deselected, selected = collection[0]
    if int(total) != int(deselected or 0) + int(selected or total):
        return {}
    # Match the xunit1 classname only for simple module and class
    # paths. Omit parameters, interleaved stdout and unfinished tests.
    prefix = rb"^\.\./work/" + re.escape(roots[0]) + rb"/"
    regex = prefix + rb"((?:\w+/)*\w+)\.py((?:::\w+)*)::(\w+) (PASSED|FAILED|ERROR)$"
    results = {}
    for path, parents, test, outcome in re.findall(regex, body, re.M):
        name = path.replace(b"/", b".") + parents.replace(b"::", b".") + b"::" + test
        key = "junit:" + name.decode("ascii")
        if key in results:
            return {}
        results[key] = "pass" if outcome == b"PASSED" else "fail"
    return results if len(results) <= int(selected or total) else {}


def go(text: bytes) -> tuple[dict[str, str], list[dict]]:
    """Each parent test contributes one result. Also record module build failures."""
    if b"go test " not in text or not re.search(rb"^go test (?:[^\n]* )?-json(?: |$)", text, re.M):
        return {}, []
    cases, packages = {}, {}
    for line in text.splitlines():
        if not (line.startswith(b"{") and b'"Action":' in line and b'"Package":' in line):
            continue
        try:
            event = json.loads(line)
        except (ValueError, RecursionError):
            continue
        status = event.get("Action")
        name, pkg = event.get("Test"), event.get("Package")
        if (status not in ("pass", "fail", "skip") or not isinstance(pkg, str)
                or not re.fullmatch(r"[-.\w+/~]{1,512}", pkg)):
            continue
        if "Test" not in event:
            target, key = packages, pkg
        elif isinstance(name, str) and re.fullmatch(r"\w{1,512}", name):
            target, key = cases, f"go:{pkg}:{name}"
        else:
            continue
        if status == "fail" or target.get(key, "skip") == "skip":
            target[key] = status
    reports = []
    if packages and any(status != "skip" for status in cases.values()):
        # A failed build in a sibling package might have no test events.
        counts = Counter(packages.values())
        if counts["pass"] or counts["fail"]:
            reports.append({"unit": "Go packages", "total": len(packages),
                            "pass": counts["pass"], "fail": counts["fail"], "skip": counts["skip"],
                            "failures": sorted(name for name, result in packages.items() if result == "fail")})
    return cases, reports


_RUST_START = re.compile(rb"running (\d{1,8}) tests?")
_RUST_END = re.compile(
    rb"test result: (ok|FAILED)\. (\d{1,8}) passed; (\d{1,8}) failed; (\d{1,8}) ignored;"
    rb" (\d{1,8}) measured; (\d{1,8}) filtered out;(?: finished in [\d.]+s)?"
)
_RUST_CASE = re.compile(rb"test (.{1,4096}) \.\.\. (ok|FAILED|ignored)(?:, .*| <[\d.]+s>)?")
_RUST_STATUSES = {b"ok": "pass", b"FAILED": "fail", b"ignored": "skip"}
_GETCWD = rb"shell-init: error retrieving current directory: getcwd: cannot access parent directories:"
# These loggers can write to stderr between a libtest name and its result,
# or between a verdict and its trailing newline. Scope each format tightly.
_RUST_LOGGERS = {
    "app-shells/starship": re.compile(rb"\"\$schema\" = 'https://starship\.rs/config-schema\.json'$"),
    "sys-apps/pkgcraft-tools": re.compile(_GETCWD),
    "dev-util/pkgcruft": re.compile(_GETCWD + rb"|patching file [\w./+-]+\.ebuild$"),
    "dev-util/ruff": re.compile(rb"\d{4}-\d\d-\d\d \d\d:\d\d:\d\d\.\d{6,9} DEBUG "),
    "app-emulation/ruffle": re.compile(rb"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d\.\d{6,9}Z ERROR ruffle_core::"),
}


def rust(package: str, text: bytes) -> dict[str, str]:
    """Accept the extended syntax only if every block agrees with its summary."""
    if b"test result: " not in text or b"running " not in text:
        # Legacy, partial logs only support the simple, self-contained form.
        result = {}
        for m in re.finditer(rb"^test (\S+) \.\.\. (ok|FAILED|ignored)\b", text, re.M):
            key = "cargo:" + m[1].decode(errors="replace")
            status = _RUST_STATUSES[m[2]]
            if status == "fail" or result.get(key, "skip") == "skip":
                result[key] = status
        return result
    logger = _RUST_LOGGERS.get(package)
    completed = []
    cases = []
    size = pending = None
    for line in text.splitlines():
        if line.startswith(b"running ") and (start := _RUST_START.fullmatch(line)):
            if size is not None:
                return {}
            size = int(start[1])
            cases = []
        elif line.startswith(b"test result: "):
            end = _RUST_END.fullmatch(line)
            if not end or pending is not None or size is None or size != len(cases):
                return {}
            passed, failed, ignored, measured, _ = map(int, end.groups()[1:])
            counts = Counter(s for _, s in cases)
            if (measured or (end[1] == b"ok") != (failed == 0)
                    or (passed, failed, ignored) != (counts["pass"], counts["fail"], counts["skip"])):
                return {}
            completed.extend(cases)
            size = None
        elif size is not None:
            if pending is not None:
                verdict = line[:m.start()] if logger and (m := logger.search(line)) else line
                if verdict in _RUST_STATUSES:
                    cases.append((pending, _RUST_STATUSES[verdict]))
                    pending = None
                    continue
            if line.startswith(b"test "):
                if pending is not None:
                    return {}
                if match := _RUST_CASE.fullmatch(line):
                    cases.append((match[1].rstrip(), _RUST_STATUSES[match[2]]))
                elif logger and (m := logger.search(line)):
                    prefix = line[:m.start()]
                    if prefix.endswith(b" ... "):
                        pending = prefix[5:-5].rstrip()
                        if not 0 < len(pending) <= 4096:
                            return {}
                    elif match := _RUST_CASE.fullmatch(prefix):
                        cases.append((match[1].rstrip(), _RUST_STATUSES[match[2]]))
    if size is not None or not completed:
        return {}

    result = {}
    seen = Counter()
    for name, status in completed:
        # Ruffle pads the optional player version to a fixed column.
        label = (name.lstrip() if package == "app-emulation/ruffle" else name).decode(errors="replace")
        if not label:
            return {}
        seen[label] += 1
        prefix = "cargo" if seen[label] == 1 else f"cargo[{seen[label]}]"
        result[f"{prefix}:{label}"] = status
    return result


def covers_google_registration(listing: str, tests: dict[str, str]) -> bool:
    """Compare --gtest_list_tests, including disabled cases, to the XML inventory."""
    names = set()
    suite = ""
    for line in listing.splitlines():
        # Type and parameter metadata can contain arbitrary strings.
        label = line.partition("  #")[0].strip()
        if not label or " " in label:
            return False
        if not line.startswith("  "):
            if not label.endswith(".") or label == ".":
                return False
            suite = label[:-1]
            continue
        name = f"junit:{suite}::{label}"
        if not suite or name in names:
            return False
        names.add(name)
    return bool(names) and names == {k for k in tests if k.startswith("junit:")}


def google_shards(text: bytes, start: re.Pattern, end: re.Pattern, status: re.Pattern) -> dict[str, str]:
    """Reconcile interleaved GoogleTest shards from a single executable."""
    shards = re.findall(rb"^Note: This is test shard (\d{1,5}) of (\d{1,5})\.$", text, re.M)
    n = len(shards)
    if not n or sorted((int(i), int(count)) for i, count in shards) != [(i + 1, n) for i in range(n)]:
        return {}
    sizes = start.findall(text)
    if len(sizes) != n or Counter(sizes) != Counter(end.findall(text)):
        return {}
    # Each test emits a start and a timed verdict. Untimed failures and
    # skips in the final lists repeat those verdicts.
    events = re.compile(rb"^\[ +(RUN|OK|SKIPPED|FAILED) +\] ([\w./+-]+)( \(\d+ ms\))?$", re.M)
    seen = set()
    tests = {}
    verdict = {b"OK": "pass", b"PASSED": "pass", b"FAILED": "fail", b"SKIPPED": "skip"}
    for action, name, duration in events.findall(text):
        key = "gtest:" + name.decode()
        if action == b"RUN":
            if duration or key in seen:
                return {}
            seen.add(key)
        elif duration:
            if key not in seen or key in tests:
                return {}
            tests[key] = verdict[action]
    if tests.keys() != seen or len(tests) != sum(map(int, sizes)):
        return {}
    totals = Counter()
    reports = status.findall(text)
    if sum(state == b"PASSED" for state, _ in reports) != n:
        return {}
    for state, count in reports:
        totals[verdict[state]] += int(count)
    return tests if totals == Counter(tests.values()) else {}


def google(package: str, text: bytes, *, named: bool) -> tuple[dict[str, str], list[dict]]:
    """Check each GoogleTest start, end and outcome table.

    A verbose execution of the same suite on multiple products can produce
    hundreds of megabytes. Its bounded summary keeps test counts per run.
    In a complete log also check every individual name against those totals.
    """
    if b"[==========] Running " not in text:
        return {}, []
    counts = rb"(\d{1,9}) tests? from \d{1,9} test (?:cases?|suites?)"
    start = re.compile(rb"^\[==========\] Running " + counts + rb"\.$", re.M)
    end = re.compile(rb"^\[==========\] " + counts + rb" ran\.(?: \([^\n]*\))?$", re.M)
    status = re.compile(rb"^\[ +(PASSED|FAILED|SKIPPED) +\] (\d{1,9}) tests?(?:\.|, listed below:)$", re.M)
    single = re.compile(rb"^\[ +(OK|FAILED|SKIPPED) +\] (\S+)", re.M)
    if named and package == "media-libs/libvpx" and b"Note: This is test shard " in text:
        return google_shards(text, start, end, status), []
    parts = start.split(text)
    if end.search(parts[0]) or len(parts) == 1:
        return {}, []
    totals = Counter()
    verdict = {b"OK": "pass", b"PASSED": "pass", b"FAILED": "fail", b"SKIPPED": "skip"}
    tests = {}
    for expected, body in zip(parts[1::2], parts[2::2], strict=True):
        sections = end.split(body)
        if len(sections) != 3 or expected != sections[1]:
            return {}, []
        events, _, summary = sections
        values = {}
        for state, n in status.findall(summary):
            if verdict[state] in values:
                return {}, []
            values[verdict[state]] = int(n)
        if "pass" not in values or sum(values.values()) != int(expected):
            return {}, []
        totals.update(values)
        if named:
            cases = {}
            for state, raw in single.findall(events):
                key = "gtest:" + raw.decode(errors="replace").removesuffix(",")
                if key in cases or key in tests:
                    return {}, []
                cases[key] = verdict[state]
            if Counter(cases.values()) != Counter(values):
                return {}, []
            tests.update(cases)
    if package == "dev-libs/intel-compute-runtime":
        # The offline compiler uses a custom summary listener.
        detail = re.findall(rb"^Tests run: +(\d{1,9})\nTests passed: +(\d{1,9})\n"
                            rb"Tests skipped: +(\d{1,9})\nTests disabled: +(\d{1,9}) *$", text, re.M)
        if len(detail) != 1:
            return {}, []
        total, passed, skipped, _ = map(int, detail[0])
        if total < passed + skipped:
            return {}, []
        totals.update({"pass": passed, "skip": skipped, "fail": total - passed - skipped})
        tests.clear()
    if not totals["pass"] and not totals["fail"]:
        return {}, []
    if tests:
        return tests, []
    return {}, [{"unit": "GoogleTest", "total": sum(totals.values()),
                 "pass": totals["pass"], "fail": totals["fail"], "skip": totals["skip"]}]
