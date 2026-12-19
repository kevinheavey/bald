#!/usr/bin/env python3
"""Run package test suites built with the reference linker and with Bald.

Part 2 of the corpus plan (clanker-docs/gentoo-linker-corpus.md, "Package
test suites"). For a seeded, stratified sample of packages the full run
built, each package gets its dependencies, test dependencies included,
installed on dependency layers as in run-builds.py, then two job roots
over the same lower layers:

  ref   every link through the reference linker the full run used (LLD, or
        GNU ld where the package's LLD build failed)
  bald  every link through Bald under the same name (ld.lld or ld.bfd,
        hard links to --bald bind-mounted at /usr/lib/corpus/test-linker)

and runs test-one.sh in both at once: compile, then the test phase under a
time cap. Test results are read per test where a harness writes them
(Meson, CTest, Automake, JUnit XML, `cargo test` lines) and compared. Tests
that fail only with Bald, or a test phase that fails only with Bald when
there are no per-test results, are run again in both roots; a Bald failure
is confirmed only if the reference passes both times and Bald fails both
times. Results go to RESULTS/pkgs/<category>__<package>/result.json.

Do not point --layers at a store another run-builds.py or run-tests.py
process is using: a store is opened by one process at a time.

    systemd-run --user --scope -p MemoryMax=200G \\
        scripts/gentoo-corpus/run-tests.py --bald /path/to/bald --sample 250 --workers 12
"""

from __future__ import annotations

import argparse
import collections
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


def has_tests(meta: dict[str, str]) -> bool:
    restrict = meta.get("RESTRICT", "")
    # "!test? ( test )" only restricts tests when USE=test is off.
    restrict = re.sub(r"!test\?\s*\(\s*test\s*\)", "", restrict)
    if re.search(r"(^|\s)test(\s|$)", restrict):
        return False
    iuse = {u.lstrip("+-") for u in meta.get("IUSE", "").split()}
    return "test" in iuse or "test" in meta.get("DEFINED_PHASES", "").split()


def candidates(args: argparse.Namespace) -> list[dict]:
    """Packages the full run built, that ship linked ELF files and have tests."""
    base = args.root / rb.BASE_DIR
    out = []
    for done in sorted((args.full / "pkgs").glob("*/done.json")):
        d = json.loads(done.read_text())
        mode = "lld" if d.get("lld_exit") == 0 else "bfd" if d.get("bfd_exit") == 0 else None
        if mode is None or not d.get(f"links_{mode}"):
            continue
        try:
            installed = json.loads((done.parent / "records/installed.json").read_text())
            meta = metadata(base, d["cpv"])
        except (OSError, ValueError):
            continue
        if not installed.get("target_elf") or not has_tests(meta):
            continue
        out.append({"cp": d["cp"], "cpv": d["cpv"], "keyword": d["keyword"], "mode": mode,
                    "links": d[f"links_{mode}"], "build_system": build_system(meta),
                    "iuse_test": "test" in {u.lstrip("+-") for u in meta.get("IUSE", "").split()},
                    "full_seconds": d.get("seconds")})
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


# ---------------------------------------------------------------- results


def worst(a: str | None, b: str) -> str:
    order = {"skip": 0, "pass": 1, "fail": 2}
    return b if a is None or order[b] > order[a] else a


def parse_results(results: Path, test_log: Path) -> dict[str, str]:
    """Test name -> pass/fail/skip from every harness result file found."""
    tests: dict[str, str] = {}

    def put(name: str, status: str | None) -> None:
        if status:
            tests[name] = worst(tests.get(name), status)

    if results.is_dir():
        for path in sorted(results.rglob("*")):
            if not path.is_file():
                continue
            rel = str(path.relative_to(results))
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
                            word = line.split()[1] if len(line.split()) > 1 else ""
                            put(f"automake:{rel[:-4]}", STATUS.get(word, "fail"))
                elif path.suffix == ".xml":
                    for case in ET.parse(path).getroot().iter("testcase"):
                        name = f"junit:{case.get('classname', '')}::{case.get('name', '')}"
                        if case.find("failure") is not None or case.find("error") is not None:
                            put(name, "fail")
                        elif case.find("skipped") is not None:
                            put(name, "skip")
                        else:
                            put(name, "pass")
            except (OSError, ET.ParseError, ValueError):
                continue
    if test_log.exists():
        for line in test_log.read_text(errors="replace").splitlines():
            m = re.match(r"^test (\S+) \.\.\. (ok|FAILED|ignored)\b", line)
            if m:
                put(f"cargo:{m.group(1)}", STATUS[m.group(2)])
    return tests


def read_int(path: Path):
    try:
        return int(path.read_text().strip())
    except (OSError, ValueError):
        return None


def arm_summary(rec: Path, suffix: str = "") -> dict:
    tests = parse_results(rec / f"results{suffix}", rec / f"test.log{suffix}")
    counts = collections.Counter(tests.values())
    return {"test_exit": read_int(rec / f"test.exit{suffix}"), "tests": tests,
            "counts": dict(counts)}


def bald_only(ref: dict, bald: dict) -> list[str]:
    """Tests failing with Bald that pass with the reference; ["<phase>"] when
    neither arm has per-test results and only Bald's test phase failed."""
    if ref["tests"] or bald["tests"]:
        return sorted(n for n, s in bald["tests"].items() if s == "fail" and ref["tests"].get(n) == "pass")
    if ref["test_exit"] == 0 and bald["test_exit"] not in (0, None):
        return ["<phase>"]
    return []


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
    i = cmd.index("--console=pipe")
    return cmd[:i] + [f"--bind-ro={args.test_linker}:{TEST_LINKER_DIR}:idmap"] + cmd[i:]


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
            s = arm_summary(out / arm)
            s["build_exit"] = read_int(out / arm / "build.exit")
            s["nspawn_exit"] = codes[arm]
            s["links"] = len(list((out / arm / f"links-{modes[arm]}").glob("*.json")))
            arms[arm] = s
            result.setdefault(arm, {}).update({k: v for k, v in s.items() if k != "tests"})
        ref, bald = arms["ref"], arms["bald"]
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
            list(pool.map(lambda a: run_arm(a, ["retest"]), modes))
        ref2, bald2 = arm_summary(out / "ref", ".2"), arm_summary(out / "bald", ".2")
        if ref["tests"] or bald["tests"]:
            confirmed = [n for n in suspects
                         if ref2["tests"].get(n) == "pass" and bald2["tests"].get(n) == "fail"]
        else:
            confirmed = suspects if ref2["test_exit"] == 0 and bald2["test_exit"] not in (0, None) else []
        result["suspects"] = suspects[:200]
        result["confirmed"] = confirmed[:200]
        result["status"] = "bald-failures" if confirmed else "flaky"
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
    ap.add_argument("--bald", type=Path, required=True, help="Bald binary under test")
    ap.add_argument("--sample", type=int, default=250)
    ap.add_argument("--seed", type=int, default=20261216)
    ap.add_argument("--packages", nargs="*", help="explicit category/package names instead of a sample")
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--jobs", type=int, default=8, help="make -j per arm")
    ap.add_argument("--load", type=int, default=os.cpu_count())
    ap.add_argument("--test-seconds", type=int, default=1800, help="test phase cap per arm")
    ap.add_argument("--timeout", type=int, default=7200, help="cap per nspawn run")
    ap.add_argument("--min-free-gb", type=int, default=60)
    ap.add_argument("--layers", type=Path, default=Path("/root/gentoo-corpus/test-layers"))
    ap.add_argument("--layers-budget-gb", type=int, default=80)
    args = ap.parse_args()
    args.bald = args.bald.resolve()
    (args.results / "pkgs").mkdir(parents=True, exist_ok=True)

    sample_path = args.results / "sample.jsonl"
    if args.packages:
        rows = {r["cp"]: r for r in candidates(args)}
        todo = [rows[p] for p in args.packages]
        for r in todo:
            r["stratum"] = r["build_system"]
    elif sample_path.exists():
        todo = [json.loads(line) for line in sample_path.read_text().splitlines()]
    else:
        pool = candidates(args)
        todo = stratified_sample(pool, args.sample, args.seed)
        sample_path.write_text("".join(json.dumps({**r, "seed": args.seed, "pool": len(pool)}) + "\n"
                                       for r in todo))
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
