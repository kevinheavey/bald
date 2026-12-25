"""Read structured results from GNU build systems outside the test log tail."""
from __future__ import annotations

from collections import Counter
import hashlib
from pathlib import Path
import re


LABELS = {
    b"expected passes": "pass", b"unexpected failures": "fail", b"expected failures": "xfail",
    b"unexpected successes": "xpass", b"unresolved testcases": "unresolved", b"untested testcases": "untested",
    b"untested tests": "untested", b"unsupported tests": "unsupported",
    b"known failures": "kfail", b"unknown successes": "kpass",
}
STATUS = {v.upper().encode(): v for v in LABELS.values()}
WORKER = re.compile(r"(?:gcc|g\+\+|gfortran|normal|objc|obj-c\+\+|go|lib.*)\d+$")


def result(path: Path, suite: str, gcc: bool) -> dict | None:
    """Compare by board, name and outcome, retaining repeated tests.

    Sort fixed-size digests rather than every diagnostic and path. DejaGNU
    can merge its parallel workers in different orders on the two arms.
    """
    actual, declared = Counter(), Counter()
    board = b""
    events = []
    summary = False
    if path.stat().st_size > 128 << 20:
        return None
    with path.open("rb") as f:
        if not gcc and f.readline(128).strip() != b"=== glibc tests ===":
            return None
        for line in f:
            if gcc and line.startswith(b"Running target "):
                board = line[15:].strip()
                continue
            if gcc and b" Summary ===" in line:
                declared.clear()
                summary = True
                continue
            if gcc and summary and line.startswith(b"# of "):
                fields = line[5:].rsplit(None, 1)
                if len(fields) != 2 or not re.fullmatch(rb"\d{1,9}", fields[1]):
                    return None
                label = LABELS.get(fields[0].strip())
                if label is not None:
                    if label in declared:
                        return None
                    declared[label] = int(fields[1])
                elif fields[0].strip() not in {b"warnings", b"errors", b"paths in file"}:
                    return None
                continue
            code, sep, name = line.partition(b": ")
            if not sep or code not in STATUS:
                if not gcc and line.strip() and not line.startswith(b"Running "):
                    return None
                continue
            actual[STATUS[code]] += 1
            event = b"\0".join((board, code, b" ".join(name.split())))
            events.append(hashlib.sha256(event).digest())
    if not events or (gcc and (not summary or actual != declared)):
        return None
    if not any(n for k, n in actual.items() if k not in {"untested", "unsupported"}):
        return None
    h = hashlib.sha256()
    for event in sorted(events):
        h.update(event)
    return dict(unit="DejaGNU results" if gcc else "glibc tests", suite=suite,
                total=len(events), outcomes_sha256=h.hexdigest(), **actual)


def pcb_results(path: Path) -> dict | None:
    """Verify the board checks nested inside Automake's single run_tests.sh."""
    if path.stat().st_size >= 20 << 20:
        return None
    data = path.read_bytes()
    matches = re.findall(rb"^Passed (\d{1,8}), failed (\d{1,8}), skipped (\d{1,8}) out of (\d{1,8}) tests\.$", data, re.M)
    if len(matches) != 1:
        return None
    passed, failed, skipped, total = map(int, matches[0])
    parts = re.split(rb"^Test: +([-\w.]+) *$", data, flags=re.M)
    cases = {}
    for name, section in zip(parts[1::2], parts[2::2], strict=True):
        if name in cases:
            return None
        if b"had missing input files.  Skipping test" in section:
            cases[name] = b"skip"
        elif b"\nFAIL\n" in section or b"This is a failure." in section:
            cases[name] = b"fail"
        elif b"\nPASSED\n" in section:
            cases[name] = b"pass"
        else:
            return None
    counts = Counter(cases.values())
    if (total != len(cases) or not passed + failed
            or (counts[b"pass"], counts[b"fail"], counts[b"skip"]) != (passed, failed, skipped)):
        return None
    digest = hashlib.sha256(b"".join(k + b":" + v + b"\n" for k, v in sorted(cases.items())))
    return {"unit": "board tests", "total": total, "pass": passed, "fail": failed, "skip": skipped,
            "outcomes_sha256": digest.hexdigest()}


def reports(package: str, results: Path) -> list[dict]:
    if package == "sci-electronics/pcb":
        paths = [p for p in results.glob("work/*/tests/run_tests*.log")
                 if p.name in {"run_tests.sh.log", "run_tests.log"}]
        if not paths:
            paths = list(results.glob("work/*/tests/test-suite.log"))
        if len(paths) == 1:
            try:
                if row := pcb_results(paths[0]):
                    return [row]
            except OSError:
                pass
        return []
    if package == "sys-devel/gcc":
        base = results / "work/build"
        files = base.glob("**/testsuite/**/*.sum")
    elif package == "sys-libs/glibc":
        base = results / "work"
        files = base.glob("build-*/tests.sum")
    else:
        return []
    out = []
    for path in sorted(files):
        if WORKER.fullmatch(path.parent.name):
            continue
        try:
            row = result(path, path.relative_to(base).as_posix(), package == "sys-devel/gcc")
        except OSError:
            continue
        if row:
            out.append(row)
    return out
