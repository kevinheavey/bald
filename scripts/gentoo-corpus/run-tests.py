#!/usr/bin/env python3
"""Run package test suites built with the reference linker and with Bald.

Part 2 of the corpus plan (clanker-docs/gentoo-linker-corpus.md, "Package
test suites"). Choose a sample, an explicit list or all
eligible packages. For each, install the dependencies including test
dependencies as in run-builds.py, then create two job roots over the
same lower layers.

  ref   every link through the reference linker the full run used (LLD, or
        GNU ld where the package's LLD build failed)
  bald  every link through Bald under the same name (ld.lld or ld.bfd,
        hard links to --bald bind-mounted at /usr/lib/corpus/test-linker)

and runs test-one.sh in both at once: compile, then the test phase under a
time cap. Test results are read per test where a harness writes them
(Meson, CTest, Automake, JUnit XML, TAP, Cargo) and compared. Additional
package summaries can reveal errors even when the phase returned zero.
Retry reference-pass/Bald-fail tests, extra reported failures and phase
regressions on both sides before flagging a repeated difference.
Inspect differences before attributing them to the linker. Results go to
RESULTS/pkgs/<category>__<package>/result.json.

Do not point --layers at a store another run-builds.py or run-tests.py
process is using: a store is opened by one process at a time.

    systemd-run --user --scope -p MemoryMax=200G \\
        scripts/gentoo-corpus/run-tests.py --bald /path/to/bald --sample 250 --workers 12
"""

from __future__ import annotations

import argparse
import collections
import hashlib
import importlib.util
import json
import os
import random
import re
import shutil
import subprocess
import sys
import threading
import time
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
_spec = importlib.util.spec_from_file_location("run_builds", HERE / "run-builds.py")
rb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(rb)
import dep_layers  # noqa: E402
import suite_reports as sr  # noqa: E402
import suite_gnu  # noqa: E402
import suite_streams  # noqa: E402
from suite_selection import has_tests, read_upstream, selection  # noqa: E402

TEST_LINKER_DIR = "/usr/lib/corpus/test-linker"
BUILD_SYSTEMS = (
    ("cargo", ("cargo",)),
    ("meson", ("meson", "meson-multilib")),
    ("cmake", ("cmake", "cmake-multilib")),
    ("python", ("distutils-r1", "python-single-r1", "python-r1")),
    ("perl", ("perl-module",)),
    ("autotools", ("autotools", "libtool")),
)
STATUS = {
    # Meson
    "OK": "pass", "FAIL": "fail", "SKIP": "skip", "EXPECTEDFAIL": "pass", "UNEXPECTEDPASS": "fail",
    "TIMEOUT": "fail", "ERROR": "fail",
    # Automake .trs
    "PASS": "pass", "XFAIL": "pass", "XPASS": "fail",
    # cargo test
    "ok": "pass", "FAILED": "fail", "ignored": "skip",
}


def metadata(base: Path, cpv: str) -> dict[str, str]:
    path = base / "var/db/repos/gentoo/metadata/md5-cache" / cpv
    out = {}
    for line in path.read_text(errors="replace").splitlines():
        key, _, value = line.partition("=")
        out[key] = value
    return out


def build_system(meta: dict[str, str]) -> str:
    inherited = set(meta.get("INHERIT", "").split())
    for name, eclasses in BUILD_SYSTEMS:
        if inherited & set(eclasses):
            return name
    return "other"


def candidates(args: argparse.Namespace) -> list[dict]:
    """Packages the full run built, that ship linked ELF files and have tests."""
    base = args.root / rb.BASE_DIR
    upstream = read_upstream(getattr(args, "upstream", None), getattr(args, "include_make_targets", False),
                             getattr(args, "include_test_links", False))
    out = []
    packages = getattr(args, "packages", None)
    root = args.full / "pkgs"
    if packages:
        if len(set(packages)) != len(packages) or any(
            not re.fullmatch(r"[a-zA-Z0-9+_.-]+/[a-zA-Z0-9+_.-]+", cp) for cp in packages
        ):
            raise ValueError("expected unique category/package names")
        paths = (root / cp.replace("/", "__") / "done.json" for cp in packages)
    else:
        paths = root.glob("*/done.json")
    for done in sorted(paths):
        if not done.is_file():
            continue
        d = json.loads(done.read_text())
        mode = "lld" if d.get("lld_exit") == 0 else "bfd" if d.get("bfd_exit") == 0 else None
        if mode is None or not d.get(f"links_{mode}"):
            continue
        try:
            meta = metadata(base, d["cpv"])
            evidence = selection(meta, d["cpv"], upstream)
            if not evidence:
                continue
            installed = json.loads((done.parent / "records/installed.json").read_text())
        except (OSError, ValueError):
            continue
        if not installed.get("target_elf"):
            continue
        out.append({"cp": d["cp"], "cpv": d["cpv"], "keyword": d["keyword"], "mode": mode,
                    "links": d[f"links_{mode}"], "build_system": build_system(meta),
                    "iuse_test": "test" in {u.lstrip("+-") for u in meta.get("IUSE", "").split()},
                    "full_seconds": d.get("seconds"), "test_selection": evidence})
    return out


def stratified_sample(rows: list[dict], n: int, seed: int) -> list[dict]:
    """n rows spread evenly over (build system, link-count tercile) strata."""
    rng = random.Random(seed)
    links = sorted(r["links"] for r in rows)
    cuts = [links[len(links) // 3], links[2 * len(links) // 3]] if links else [0, 0]
    strata: dict[tuple, list[dict]] = collections.defaultdict(list)
    for r in rows:
        tercile = sum(r["links"] > c for c in cuts)
        r["stratum"] = f"{r['build_system']}/{tercile}"
        strata[(r["build_system"], tercile)].append(r)
    for members in strata.values():
        rng.shuffle(members)
    picked: list[dict] = []
    keys = sorted(strata)
    while len(picked) < min(n, len(rows)):
        for k in keys:
            if strata[k] and len(picked) < n:
                picked.append(strata[k].pop())
    return picked


def select_rows(args: argparse.Namespace, sample_path: Path | None) -> list[dict]:
    """Reuse a saved selection on resume and reject conflicting explicit requests."""
    previous = None
    if sample_path is not None and sample_path.exists():
        previous = [json.loads(line) for line in sample_path.read_text().splitlines()]
        if not previous:
            raise ValueError(f"{sample_path} is empty")
        if not (args.packages or args.all or args.sample or args.upstream):
            return previous
    pool = candidates(args)
    if args.packages:
        rows = {r["cp"]: r for r in pool}
        missing = sorted(set(args.packages) - rows.keys())
        if missing:
            raise ValueError(f"ineligible packages: {', '.join(missing)}")
        todo = [rows[p] for p in args.packages]
    elif args.all:
        todo = pool
    else:
        todo = stratified_sample(pool, args.sample or 250, args.seed)
        for row in todo:
            row.update(seed=args.seed, pool=len(pool))
    if not todo:
        raise ValueError("no eligible packages in this pool")
    for row in todo:
        row.setdefault("stratum", row["build_system"])
    if previous is not None:
        if [(r["cp"], r["cpv"]) for r in previous] != [(r["cp"], r["cpv"]) for r in todo]:
            raise ValueError("the existing results directory belongs to a different package list")
        return previous
    return todo


# ---------------------------------------------------------------- results


def worst(a: str | None, b: str) -> str:
    order = {"skip": 0, "pass": 1, "fail": 2}
    return b if a is None or order[b] > order[a] else a


# The SDK ships an example JUnit report containing an intentional failure
# and error. Verify its contents before excluding it, in case the driver
# writes fresh results to the same location.
ARCADE_EXAMPLE = "2650acf864d42d0f4b0d770e47fb170f073dc11940b1818a4148d8ca704f895a"


# Both Automake recipes wrap a single GoogleTest executable. Other recipes
# may run several programs in one directory and overwrite a shared XML file.
GTEST_WRAPPERS = {"dev-libs/c-capnproto": "capn-test", "media-libs/zimg": "test/unit_test"}


def complete_google_run(root: ET.Element) -> int:
    """Count distinct executed cases in a complete successful AllTests report."""
    if root.tag != "testsuites" or root.get("name") != "AllTests":
        return 0
    names = set()
    for node in (root, *root):
        if any(node.get(k) != "0" for k in ("failures", "errors", "disabled")) or node.get("skipped", "0") != "0":
            return 0
    for suite in root:
        if suite.tag != "testsuite" or suite.get("tests") != str(len(suite)):
            return 0
        for case in suite:
            if (case.tag != "testcase" or not case.get("name") or not case.get("classname")
                    or case.get("status") != "run" or case.get("result", "completed") != "completed"
                    or case.get("classname") != suite.get("name")):
                return 0
            names.add((case.get("classname"), case.get("name")))
    count = len(names)
    return count if root.get("tests") == str(count) and count == sum(map(len, root)) else 0


def parse_results(results: Path, package: str = "") -> dict[str, str]:
    """Test name -> pass/fail/skip from every harness result file found."""
    tests: dict[str, str] = {}
    google_runs = []

    def put(name: str, status: str | None) -> None:
        if status:
            tests[name] = worst(tests.get(name), status)

    if results.is_dir():
        for path in sorted(results.rglob("*")):
            if not path.is_file():
                continue
            rel = str(path.relative_to(results))
            # These projects test test runners. Shipped example reports
            # and nested CTest projects deliberately contain failures.
            parts = path.relative_to(results).parts
            if package == "dev-build/cmake" and "Tests" in parts:
                continue
            if package == "dev-util/cargo-nextest" and "fixtures" in parts:
                continue
            # The sharded AOM recipe enumerates the inventory before
            # running the shards. Its list is not a result file.
            if package == "media-libs/libaom" and path.name == "junit-expected.xml":
                continue
            if package == "dev-ml/ounit2" and rel.endswith("/test/log-html/junit.xml"):
                continue
            try:
                if path.name == "testlog.json":
                    for line in path.read_text(errors="replace").splitlines():
                        try:
                            t = json.loads(line)
                        except ValueError:
                            continue
                        put(f"meson:{rel}:{t.get('name')}", STATUS.get(t.get("result", "")))
                elif path.name.startswith("LastTest") and path.suffix == ".log":
                    name = None
                    for line in path.read_text(errors="replace").splitlines():
                        m = re.match(r"^\d+/\d+ Testing: (.+)$", line)
                        if m:
                            name = m.group(1).strip()
                        elif name and line.startswith("Test Passed."):
                            put(f"ctest:{rel}:{name}", "pass")
                            name = None
                        elif name and line.startswith("Test Failed."):
                            put(f"ctest:{rel}:{name}", "fail")
                            name = None
                elif path.suffix == ".trs":
                    for line in path.read_text(errors="replace").splitlines():
                        if line.startswith(":test-result:"):
                            # Automake also accepts "SKIP: reason" etc. in .trs files.
                            fields = line.split(maxsplit=2)
                            word = fields[1].removesuffix(":") if len(fields) > 1 else ""
                            put(f"automake:{rel[:-4]}", STATUS.get(word, "fail"))
                elif path.suffix == ".xml":
                    if (package == "dev-dotnet/dotnet-sdk" and rel.endswith("/src/arcade/tests/Junit/junit-results.xml")
                            and path.stat().st_size <= 4096 and hashlib.sha256(path.read_bytes()).hexdigest() == ARCADE_EXAMPLE):
                        continue
                    root = ET.parse(path).getroot()
                    if package in GTEST_WRAPPERS and path.name == "junit-gtest.xml":
                        target = path.relative_to(results).parent / GTEST_WRAPPERS[package]
                        google_runs.append((f"automake:{target}", complete_google_run(root)))
                    for case in root.iter("testcase"):
                        name = f"junit:{case.get('classname', '')}::{case.get('name', '')}"
                        if (case.find("failure") is not None or case.find("error") is not None
                                or case.get("status") in {"fail", "failed", "error"}):
                            put(name, "fail")
                        elif (case.find("skipped") is not None or case.get("status") in {"disabled", "notrun"}
                              or case.get("result") in {"suppressed", "skipped"}):
                            put(name, "skip")
                        else:
                            put(name, "pass")
            except (OSError, ET.ParseError, ValueError):
                continue
    if len(google_runs) == 1:
        wrapper, count = google_runs[0]
        if (count and tests.get(wrapper) == "pass" and len(tests) == count + 1
                and all(s == "pass" and (k == wrapper or k.startswith("junit:")) for k, s in tests.items())):
            del tests[wrapper]
    if package == "dev-debug/bpftrace" and results.name == "results":
        # The guest splits a single CTest target into two complementary
        # GoogleTest runs. LastTest.log describes just the second run.
        # Keep a failed wrapper, and keep it when XML coverage is uncertain.
        wrapper = [k for k in tests if k.startswith("ctest:") and k.endswith(":bpftrace_test")]
        listing = results.parent / "registered.txt"
        if len(wrapper) == 1 and tests[wrapper[0]] == "pass" and listing.is_file():
            try:
                if suite_streams.covers_google_registration(listing.read_text(), tests):
                    del tests[wrapper[0]]
            except (OSError, UnicodeError):
                pass
    return tests


def read_int(path: Path):
    try:
        return int(path.read_text().strip())
    except (OSError, ValueError):
        return None


def arm_summary(rec: Path, suffix: str = "", package: str = "") -> dict:
    log = rec / f"test.log{suffix}"
    case_log = rec / f"test.cases{suffix}"
    lines = case_log if case_log.is_file() else log
    tests = parse_results(rec / f"results{suffix}", package)
    raw = sr.tail(log)
    data = sr.normalized(raw)
    case_data = data if lines == log else sr.normalized(sr.tail(lines))
    tests.update(suite_streams.rust(package, case_data))
    stream_reports = []
    if not tests:
        tests, stream_reports = suite_streams.go(case_data)
    if not any(k.startswith("automake:") for k in tests):
        tests.update(sr.serial_automake(data))
    if not tests or (package == "dev-libs/libuv" and list(tests) == ["automake-serial:test/run-tests"]):
        tap = sr.tap(data)
        # Prefer the inner TAP results to one serial wrapper if they agree.
        if tap and (not tests or ("fail" in tap.values()) == ("fail" in tests.values())):
            tests = tap
    if not tests:
        tests = sr.script_results(package, data)
        if lines != log and (not tests or all(k.startswith("go:") for k in tests)):
            tests = sr.script_results(package, case_data) or tests
    ctest = sr.ctest(data, tests)
    if ctest and ctest["standalone"] and b"-byte object <" in data:
        sr.ctest_google_ids(rec / f"results{suffix}", tests)
    reports = suite_gnu.reports(package, rec / f"results{suffix}") or sr.reports(package, data)
    if lines != log and package.startswith(("llvm-core/", "llvm-runtimes/")):
        reports = sr.lit(case_data) or reports
    test_exit = read_int(rec / f"test.exit{suffix}")
    if not (tests or reports or stream_reports) and test_exit and len(raw) < sr.LIMIT:
        tests = suite_streams.pytest_before_abort(data)
    if not (tests or reports or stream_reports) and (lines != log or len(raw) < sr.LIMIT):
        tests, reports = suite_streams.google(package, case_data, named=lines == log)
    reports.extend(stream_reports)
    counts = collections.Counter(tests.values())
    return {"test_exit": test_exit, "tests": tests,
            "counts": dict(counts), "ctest": ctest, "reports": reports}


def bald_only(ref: dict, bald: dict) -> list[str]:
    """Differences that merit another test run using the same two build trees."""
    bad = [n for n, s in bald["tests"].items() if s == "fail" and ref["tests"].get(n) == "pass"]
    bad.extend(sr.extra_failures(ref.get("reports", []), bald.get("reports", [])))
    if not bad and ref["test_exit"] == 0 and bald["test_exit"] not in (0, None):
        return ["<phase>"]
    return sorted(bad)


def collection_error(rec: Path, mode: str, arm: dict, *, retry: bool = False) -> str | None:
    """An interrupted collector can leave a zero test exit but no usable result files."""
    if arm.get("nspawn_exit") != 0:
        return f"container exit {arm.get('nspawn_exit')}"
    if not retry:
        if arm.get("build_exit") is None:
            return "missing build status"
        if not (rec / "end").is_file() or not (rec / f"links-{mode}").is_dir():
            return "incomplete link collection"
        if arm["build_exit"] != 0:
            return None
    suffix = ".2" if retry else ""
    if (arm.get("test_exit") is None or not (rec / ("test.log" + suffix)).is_file()
            or not (rec / ("results" + suffix)).is_dir()):
        return "incomplete test collection"
    return None


def retest_status(suspects: list[str], ref: dict, bald: dict) -> tuple[str, list[str]]:
    """A missing case on a cached, skipped or interrupted retry cannot disprove a difference."""
    if any(arm["test_exit"] in (None, 124, 137) or arm.get("nspawn_exit", 0) != 0 for arm in (ref, bald)):
        return "inconclusive", []
    confirmed = sorted(set(suspects).intersection(bald_only(ref, bald)))
    if confirmed:
        return "bald-failures", confirmed
    for name in suspects:
        if name == "<phase>":
            continue
        if name.startswith("report "):
            i = int(name.split(":", 1)[0].split()[1])
            if any(len(arm.get("reports", [])) <= i for arm in (ref, bald)):
                return "inconclusive", []
            a, b = ref["reports"][i], bald["reports"][i]
            if any(a.get(k) != b.get(k) for k in ("unit", "suite", "total")):
                return "inconclusive", []
        elif any(arm["tests"].get(name) not in ("pass", "fail") for arm in (ref, bald)):
            return "inconclusive", []
    return "flaky", []


# ------------------------------------------------------------------- jobs


def nspawn_arm(args: argparse.Namespace, merged: Path, rec: Path, store: Path | None, argv: list[str],
               pool_bind: str) -> list[str]:
    # The reference arm captures into the corpus store (`store` None): its
    # links with USE=test (test programs) are corpus cases the full run
    # never built. The Bald arm's go to a scratch store deleted with the
    # job; only its records (hashes) are kept.
    cmd = rb.nspawn(args, merged, rec, argv, pool_bind)
    if store is not None:
        cmd = [f"--bind={store}:/corpus/store:idmap" if c.endswith(":/corpus/store:idmap") else c for c in cmd]
    # Give each test root its own loopback. Portage's nested network
    # sandbox cannot bring lo up inside the unprivileged user namespace.
    # Dependency staging is unchanged. The package source and test data
    # must already be in the local cache when starting either arm.
    cmd[cmd.index("--resolv-conf=copy-host")] = "--resolv-conf=off"
    i = cmd.index("--console=pipe")
    return cmd[:i] + ["--private-network", "--setenv=CORPUS_PRIVATE_LOOPBACK=1",
                      f"--bind-ro={args.test_linker}:{TEST_LINKER_DIR}:idmap"] + cmd[i:]


def run_package(args: argparse.Namespace, row: dict) -> dict:
    cp, cpv = row["cp"], row["cpv"]
    slug = cp.replace("/", "__")
    out = args.results / "pkgs" / slug
    if (out / "result.json").exists():
        return json.loads((out / "result.json").read_text())
    if out.exists():
        shutil.rmtree(out)
    rec = out / "deps"
    rec.mkdir(parents=True)
    rec.chmod(0o1777)
    job = args.root / "jobs" / f"test-{slug}"
    if job.exists():
        for arm in ("ref", "bald"):
            subprocess.run(["umount", "-l", str(job / arm / "merged")], capture_output=True)
        shutil.rmtree(job)
    (job / "merged").mkdir(parents=True)  # stage_dependencies mounts here
    started = time.time()
    rb.log(args.results, f"start {cpv} ({row['mode']}, {row['stratum']})")
    result = {**row, "status": None}
    extra_etc = {
        "package.use/corpus-test": f"={cpv} test\n" if row["iuse_test"] else "",
        "package.env/corpus-test": f"={cpv} corpus-test.conf\n",
        "env/corpus-test.conf": 'FEATURES="test"\n',
    }
    if cp in GTEST_WRAPPERS:
        extra_etc["env/corpus-test.conf"] += 'export GTEST_OUTPUT="xml:junit-gtest.xml"\n'
    chain: list[str] = []
    logf = open(out / "nspawn.log", "ab")
    # Every test job gets a private view of the binary package pool: the
    # dependencies it builds carry test USE, and a ~amd64 job's would break
    # stable jobs (see run-builds.binpkg_pool).
    pool_slug = f"test-{slug}"
    try:
        pool_bind = rb.binpkg_pool(args, pool_slug, "~amd64")
        lowers, chain, info = rb.stage_dependencies(args, row, rec, job, logf, extra_etc, keep_unplanned=True,
                                                    pool_bind=pool_bind)
        result["layers"] = info
        if lowers is None:
            result["status"] = "skipped"
            result["reason"] = f"dependencies: {info.get('fallback')}"
            return result
        modes = {"ref": row["mode"], "bald": f"test-{row['mode']}"}
        (job / "store").mkdir(mode=0o1777)
        (job / "store").chmod(0o1777)
        for arm in modes:
            for d in ("upper", "work", "merged"):
                (job / arm / d).mkdir(parents=True)
            (out / arm).mkdir()
            (out / arm).chmod(0o1777)

        def run_arm(arm: str, extra: list[str]) -> int:
            rb.mount_overlay(lowers, job / arm / "upper", job / arm / "work", job / arm / "merged")
            try:
                t0 = time.time()
                cmd = nspawn_arm(args, job / arm / "merged", out / arm, None if arm == "ref" else job / "store",
                                 ["/usr/lib/corpus/test-one.sh", cpv, modes[arm], str(args.test_seconds), *extra],
                                 pool_bind)
                with open(out / arm / "nspawn.log", "ab") as f:
                    proc = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, stdin=subprocess.DEVNULL)
                key = "retest_seconds" if extra else "seconds"
                result.setdefault(arm, {})[key] = round(time.time() - t0, 1)
                return proc.returncode
            finally:
                subprocess.run(["umount", str(job / arm / "merged")], capture_output=True)

        with ThreadPoolExecutor(2) as pool:
            codes = dict(zip(modes, pool.map(lambda a: run_arm(a, []), modes)))
        arms = {}
        for arm in modes:
            s = arm_summary(out / arm, package=cp)
            s["build_exit"] = read_int(out / arm / "build.exit")
            s["nspawn_exit"] = codes[arm]
            s["links"] = len(list((out / arm / f"links-{modes[arm]}").glob("*.json")))
            arms[arm] = s
            result.setdefault(arm, {}).update({k: v for k, v in s.items() if k != "tests"})
        ref, bald = arms["ref"], arms["bald"]
        result["test_transitions"] = sr.transitions(ref["tests"], bald["tests"])
        result["reports_differ"] = ref["reports"] != bald["reports"]
        for arm, mode in modes.items():
            error = collection_error(out / arm, mode, arms[arm])
            if error:
                result["status"] = "error"
                result["reason"] = f"{arm}: {error}"
                return result
        if ref["build_exit"] != 0:
            result["status"] = "skipped"
            result["reason"] = f"reference build exit {ref['build_exit']}"
            return result
        if bald["build_exit"] != 0:
            result["status"] = "bald-build-failed"
            return result
        if ref["test_exit"] in (124, 137) or bald["test_exit"] in (124, 137):
            result["status"] = "timed-out"
            return result
        suspects = bald_only(ref, bald)
        result["both_fail"] = sorted(n for n, s in bald["tests"].items()
                                     if s == "fail" and ref["tests"].get(n) == "fail")[:200]
        result["ref_only_fail"] = sorted(n for n, s in ref["tests"].items()
                                         if s == "fail" and bald["tests"].get(n) == "pass")[:200]
        if not suspects:
            result["status"] = "same"
            return result
        # Rerun the test phase in both roots: a Bald failure must repeat,
        # and the reference must pass again.
        with ThreadPoolExecutor(2) as pool:
            codes = dict(zip(modes, pool.map(lambda a: run_arm(a, ["retest"]), modes)))
        ref2 = arm_summary(out / "ref", ".2", cp)
        bald2 = arm_summary(out / "bald", ".2", cp)
        for arm, again in (("ref", ref2), ("bald", bald2)):
            again["nspawn_exit"] = codes[arm]
            error = collection_error(out / arm, modes[arm], again, retry=True)
            if error:
                result["reason"] = f"{arm} retest: {error}"
            result[arm]["retest_nspawn_exit"] = codes[arm]
            result[arm]["retest_exit"] = again["test_exit"]
            result[arm]["retest_reports"] = again["reports"]
            result[arm]["retest_counts"] = again["counts"]
        status, confirmed = ("inconclusive", []) if result.get("reason") else retest_status(suspects, ref2, bald2)
        result["suspects"] = suspects[:200]
        result["confirmed"] = confirmed[:200]
        result["status"] = status
        return result
    except Exception as e:  # record and move on
        result["status"] = "error"
        result["reason"] = repr(e)[:500]
        return result
    finally:
        logf.close()
        for arm in ("ref", "bald"):
            subprocess.run(["umount", "-l", str(job / arm / "merged")], capture_output=True)
        shutil.rmtree(job, ignore_errors=True)
        rb.release_binpkg_pool(args, pool_slug)
        if rb.STORE is not None:
            rb.STORE.release(chain)
        result["seconds"] = round(time.time() - started, 1)
        (out / "result.json").write_text(json.dumps(result, indent=1) + "\n")
        rb.log(args.results, f"done {cpv} {result['seconds']:.0f}s {result['status']}"
               f" {result.get('reason', '')}".rstrip())


def setup_test_linker(args: argparse.Namespace) -> None:
    """Bald under both linker names, by hard link (or copy across
    file systems), in a directory bind-mounted into the Bald roots."""
    d = args.results / "test-linker"
    shutil.rmtree(d, ignore_errors=True)
    d.mkdir(parents=True)
    for name in ("ld.lld", "ld.bfd"):
        try:
            os.link(args.bald, d / name)
        except OSError:
            shutil.copy2(args.bald, d / name)
    for name in ("ld.lld", "ld.bfd"):
        subprocess.run([str(d / name), "--version"], check=True, capture_output=True)
    args.test_linker = d


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", type=Path, default=Path("/root/gentoo-corpus"))
    ap.add_argument("--full", type=Path, default=Path("/root/gentoo-corpus/full"),
                    help="the full run's results (done.json, installed.json)")
    ap.add_argument("--results", type=Path, default=Path("/root/gentoo-corpus/tests"))
    ap.add_argument("--bald", type=Path, help="Bald binary under test (required unless --plan)")
    ap.add_argument("--plan", action="store_true", help="print the chosen rows as JSONL and exit without building")
    group = ap.add_mutually_exclusive_group()
    group.add_argument("--sample", type=int, help="stratified sample size (default 250)")
    group.add_argument("--all", action="store_true", help="run every eligible package in the chosen pool")
    ap.add_argument("--seed", type=int, default=20261216)
    ap.add_argument("--upstream", type=Path, help="optional JSONL index from discover-tests.py")
    ap.add_argument("--include-test-links", action="store_true",
                    help="also accept test-path links without a declaration in the upstream index")
    ap.add_argument("--include-make-targets", action="store_true",
                    help="also accept Make targets without an explicit suite declaration")
    group.add_argument("--packages", nargs="+", help="explicit category/package names instead of a sample")
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--jobs", type=int, default=8, help="make -j per arm")
    ap.add_argument("--load", type=int, default=os.cpu_count())
    ap.add_argument("--test-seconds", type=int, default=1800, help="test phase cap per arm")
    ap.add_argument("--timeout", type=int, default=7200, help="cap per nspawn run")
    ap.add_argument("--min-free-gb", type=int, default=60)
    ap.add_argument("--layers", type=Path, default=Path("/root/gentoo-corpus/test-layers"))
    ap.add_argument("--layers-budget-gb", type=int, default=80)
    args = ap.parse_args()
    if (args.include_make_targets or args.include_test_links) and not args.upstream:
        ap.error("the optional discovery tiers require --upstream")
    if not args.plan and not args.bald:
        ap.error("supply --bald or use --plan")
    if args.sample is not None and args.sample < 1:
        ap.error("sample size must be positive")
    sample_path = args.results / "sample.jsonl"
    try:
        # A plan never reads or modifies an earlier selection.
        todo = select_rows(args, None if args.plan else sample_path)
    except ValueError as exc:
        ap.error(str(exc))
    data = "".join(json.dumps(r) + "\n" for r in todo)
    if args.plan:
        sys.stdout.write(data)
        return 0
    args.bald = args.bald.resolve()
    (args.results / "pkgs").mkdir(parents=True, exist_ok=True)
    if not sample_path.exists():
        sample_path.write_text(data)
    setup_test_linker(args)
    rb.install_scripts(args.root / rb.BASE_DIR)
    # Layers hold files owned as in the root they were built on: layers from
    # another base (part 2's first run used one without the uid shift) look
    # unowned inside the container and break Portage.
    base = args.root / rb.BASE_DIR
    marker, ident = args.layers / "base", f"{base.resolve()} uid={base.stat().st_uid}\n"
    if args.layers.exists() and any(args.layers.iterdir()) and (not marker.exists() or marker.read_text() != ident):
        raise SystemExit(f"{args.layers}: layers from another base root; delete the directory")
    args.layers.mkdir(parents=True, exist_ok=True)
    marker.write_text(ident)
    rb.STORE = dep_layers.Store(args.layers, args.layers_budget_gb << 30)
    rb.BASE_KEYS = dep_layers.vdb_keys(args.root / rb.BASE_DIR, set())
    rb.log(args.results, f"run: {len(todo)} packages, {args.workers} workers, -j{args.jobs}")

    def guarded(row: dict) -> dict:
        while shutil.disk_usage(args.root).free < args.min_free_gb << 30:
            time.sleep(60)
        return run_package(args, row)

    counts: collections.Counter = collections.Counter()
    with ThreadPoolExecutor(args.workers) as pool:
        for fut in as_completed([pool.submit(guarded, r) for r in todo]):
            counts[fut.result()["status"]] += 1
    rb.log(args.results, f"finished: {dict(counts)}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
