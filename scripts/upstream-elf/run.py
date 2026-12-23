#!/usr/bin/env python3
"""Build pinned Linux programs with Bald and LLD and run upstream output checks."""

import argparse
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor, as_completed
import contextlib
import hashlib
import json
import multiprocessing
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import tempfile
import time
import wave
import xml.etree.ElementTree as ET

import validation

HERE = Path(__file__).resolve().parent
SOURCES = HERE / "sources.sha256"
PROGRAMS = json.loads((HERE / "programs.json").read_text())
NIGHTLY = {"libsndfile", "libjpeg-turbo", "coreutils", "toybox"}
# Measured nightly run durations (seconds) used for longest-first scheduling
# and balanced multi-runner sharding.
PACKAGE_WEIGHTS = {
    "libjpeg-turbo": 267,
    "coreutils": 200,
    "toybox": 157,
    "netpbm-free": 102,
    "libsndfile": 84,
    "nauty": 37,
    "tiff": 28,
    "cc65": 18,
    "brotli": 18,
    "cmark": 17,
    "lzip": 9,
    "quickjs": 7,
    "giflib": 5,
    "bzip2": 2,
}
BUILD_JOBS = 4
LOG_PREFIX = ""


def jflag():
    return f"-j{BUILD_JOBS}"


def shard_packages(selected, shard_index, shard_count):
    """Deterministically partition packages into shard_count weight-balanced shards."""
    ordered = sorted(selected, key=lambda name: (-PACKAGE_WEIGHTS.get(name, 10), name))
    loads = [0] * shard_count
    buckets = [[] for _ in range(shard_count)]
    for name in ordered:
        bucket = min(range(shard_count), key=lambda idx: (loads[idx], idx))
        loads[bucket] += PACKAGE_WEIGHTS.get(name, 10)
        buckets[bucket].append(name)
    chosen = set(buckets[shard_index - 1])
    return [name for name in selected if name in chosen]


def build_tools():
    checker = os.environ.get("UPSTREAM_CHECKER")
    if not checker or not Path(checker).is_file():
        raise SystemExit("Set UPSTREAM_CHECKER to LinkReferenceCompare, which scripts/build-link-checkers.sh builds")
    # Cargo can put the executable outside target/debug (e.g. CARGO_TARGET_DIR).
    output = subprocess.check_output(
        ["cargo", "build", "--locked", "-p", "bald-test-support-upstream", "--message-format=json-render-diagnostics"],
        cwd=HERE, text=True, env={**os.environ, "CARGO_PROFILE_DEV_DEBUG": "0"})
    driver, = (item["executable"] for item in map(json.loads, output.splitlines())
               if item["reason"] == "compiler-artifact" and item["target"]["name"] == "upstream-elf")
    return driver, str(Path(checker).resolve())


def check_digest(path, digest):
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"SHA-256 mismatch for {path}")


def fetch(archive, digest):
    package = archive.name.split("_")[0]
    prefix = package[:4] if package.startswith("lib") else package[0]
    url = f"https://deb.debian.org/debian/pool/main/{prefix}/{package}/{archive.name}"
    if package == "toybox":
        url = "https://codeload.github.com/landley/toybox/tar.gz/refs/tags/0.8.12"
    if archive.exists():
        check_digest(archive, digest)
        return
    # Publish only a complete, verified download, including under concurrent runs.
    with tempfile.TemporaryDirectory(dir=archive.parent) as tmp:
        downloaded = Path(tmp) / archive.name
        subprocess.run(["curl", "-fsSL", "--retry", "3", "--connect-timeout", "20",
                        "--max-time", "120", "-o", downloaded, url], check=True)
        check_digest(downloaded, digest)
        downloaded.replace(archive)


def run(*command, timeout=600):
    print(f"{LOG_PREFIX}+", *command, flush=True)
    timed_out = False
    with open("last-command.log", "w") as log:
        with subprocess.Popen(command, stdout=log, stderr=subprocess.STDOUT, start_new_session=True) as result:
            try:
                result.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                # A make or shell process can leave its test children running.
                timed_out = True
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(result.pid, signal.SIGKILL)
    output = Path("last-command.log").read_text(errors="replace")
    if timed_out or result.returncode:
        print(output[-12000:])
        reason = f"timed out after {timeout}s" if timed_out else f"failed ({result.returncode})"
        raise SystemExit(f"{command[0]} {reason} in {Path.cwd()}")
    return output


def link_flag():
    return "--ld-path=" + os.environ["UPSTREAM_DRIVER"]


def netpbm(full):
    Path("config.mk").write_text(Path("config.mk.in").read_text() + f"""
CC = clang -std=gnu11
LD = $(CC) {link_flag()}
CFLAGS_SHLIB = -fPIC
CFLAGS_CONFIG = -O0
BUILD_FIASCO = N
JASPERLIB = NONE
JBIGLIB = NONE
ZLIB = libz.so
""")
    run("make", jflag())
    order = Path("test/Test-Order")
    tests = [line for line in order.read_text().splitlines() if line.endswith(".test")]
    if not full:
        tests = [t for t in tests if (t.startswith("stdin-") or "-roundtrip" in t)
                 and not t.startswith(("ps-", "bmp-quant", "gif-quant"))]
        order.write_text("".join(t + "\n" for t in tests))
    output = run("make", "check-tree", f"RESULTDIR={Path.cwd()}/results")
    statuses = re.findall(r"^(\S+\.test): (.+)$", output, re.M)
    passed = {name for name, status in statuses if status == "SUCCESS"}
    if ([name for name, _ in statuses] != tests or len(passed) < (214 if full else 77)
            or any(status not in {"SUCCESS", "NOT TESTABLE"} for _, status in statuses)):
        raise SystemExit(f"Unexpected Netpbm results: {statuses}")
    print(f"Netpbm: {len(passed)} passed, unavailable: {sorted(set(tests) - passed)}")
    return statuses


def graph_tools():
    # Keep nauty's output comparator and final status logic. The numeric
    # cases require dreadtest variants, not the distributed graph programs.
    lines = Path("runalltests").read_text().splitlines(keepends=True)
    start = next(i for i, line in enumerate(lines) if line.startswith("for naut in "))
    del lines[start:lines.index("done\n", start) + 1]
    selected = re.compile(r"nautest(?:[b-kmo-qs]|[a-i][a-i])[123]?\.ans$")
    Path("fast-tests").write_text("".join(
        line for line in lines if not line.startswith(("runonetest ", "runonetestQ ")) or selected.search(line)
    ))
    run("make", jflag(), f"CC={HERE}/cc", "CFLAGS=-O0", "-f", "makefile.basic", "gtoolsbits", "naucompare")
    output = run("sh", "./fast-tests")
    if output.count(" OK\n") != 26 or "PASSED ALL TESTS" not in output:
        raise SystemExit(f"Expected 26 nauty answer comparisons: {output[-1000:]}")


def coreutils():
    # Reuse feature probes between the two clean builds. Both configure runs
    # have the same flags and host, only the wrapper's linker changes.
    run("./configure", "CC=clang", "CFLAGS=-O0 -g0", f"LDFLAGS={link_flag()}",
        "--disable-nls", "--cache-file=../config.cache",
        "FORCE_UNSAFE_CONFIGURE=1")
    run("make", jflag())
    tests = ["tests/" + path for path in (HERE / "coreutils.tests").read_text().split()]
    output = run("make", jflag(), "check", "SUBDIRS=.", "TESTS=" + " ".join(tests))
    passed = re.findall(r"^PASS: (tests/\S+)$", output, re.M)
    if len(set(tests)) != 67 or sorted(passed) != sorted(tests):
        raise SystemExit(f"Missing Coreutils passes: {sorted(set(tests) - set(passed))}")
    print(f"Coreutils: {len(passed)} checks passed")
    return sorted(passed)


TOYS = [Path(path).name for path in PROGRAMS["toybox"]]


def toybox():
    # test.sh clears generated/testdir on every build. In a batch the earlier
    # standalone executables disappear and their tests silently skip.
    passed = {}
    for tool in TOYS:
        output = run("env", "CC=clang", "OPTIMIZE=-O0", "NOSTRIP=1", "UNSTRIPPED=unstripped",
                     "LC_ALL=C", "TZ=UTC", f"LDFLAGS={link_flag()}", "scripts/test.sh", tool)
        binary = Path("generated/testdir") / tool
        linked = Path("unstripped") / tool
        if not binary.is_file() or binary.read_bytes() != linked.read_bytes():
            raise SystemExit(f"Missing standalone Toybox executable: {tool}")
        passed[tool] = sorted(re.findall(r"^PASS: (.*)$", output, re.M))
        # Upstream unconditionally skips a performance test in sed.test.
        allowed = ["sed megabyte s/x/y/g (20 sec timeout)"] if tool == "sed" else []
        if not passed[tool] or re.findall(r"^SKIP: (.*)$", output, re.M) != allowed:
            raise SystemExit(f"Unexpected results for {tool}: {output[-1500:]}")
    count = sum(map(len, passed.values()))
    if count != 774:
        raise SystemExit(f"Expected 774 Toybox passes, got {count}")
    print(f"Toybox: {count} checks passed across {len(passed)} commands")
    return passed


def make_project(package):
    cc = f"CC={HERE}/cc"
    if package == "coreutils":
        return coreutils()
    if package == "toybox":
        return toybox()
    if package == "nauty":
        graph_tools()
    elif package == "giflib":
        # Skip doc generation. Upstream uses several uninstalled utilities too.
        tools = "gif2rgb gifbuild gifclrmp giffix giftext giftool gifbg gifcolor gifecho giffilter gifhisto gifinto gifsponge gifwedge"
        run("make", jflag(), cc, "OFLAGS=-O0", "libgif.so", "libutil.so", *tools.split())
        # The shell loops in tests/makefile can mask an earlier cmp failure.
        output = run("make", "-C", "tests", ".SHELLFLAGS=-ec")
        if "No output is good news" not in output:
            raise SystemExit("GIFLIB regression checks did not finish")
    elif package == "cc65":
        run("make", jflag(), cc, "USER_CFLAGS=-O0", "bin")
        run("make", jflag(), "none")
        for suite, comparisons in (("asm", 13), ("dasm", 1)):
            output = run("make", "-C", f"test/{suite}", "all")
            if output.count(f"\n../../testwrk/{suite}/bdiff ") != comparisons:
                raise SystemExit(f"Missing cc65 {suite} byte comparisons")
    elif package == "quickjs":
        flags = [cc, "CONFIG_CLANG=y", "CFLAGS_OPT=$(CFLAGS) -O0"]
        run("make", jflag(), *flags, "qjs", "tests/bjson.so", "examples/point.so")
        if run("make", *flags, "test").count("./qjs ") != 10:
            raise SystemExit("Expected ten QuickJS script tests")
    elif package == "lzip":
        run("./configure", "CXX=clang++", "CXXFLAGS=-O0", f"LDFLAGS={link_flag()}")
        run("make", jflag())
        if "tests completed successfully." not in run("make", "check"):
            raise SystemExit("lzip checks did not finish")
    elif package == "bzip2":
        run("make", jflag(), cc, "CFLAGS=-O0", "bzip2", "bzip2recover")
        if run("make", "check").count("\ncmp ") != 6:
            raise SystemExit("Expected six bzip2 byte comparisons")
    else:
        raise ValueError(package)


CTEST_COUNTS = {"cmark": 9, "tiff": 143, "brotli": 14, "libsndfile": 143, "libjpeg-turbo": 662}


def ctest_results(report, expected):
    suite = ET.parse(report).getroot()
    tests = suite.findall("testcase")
    names = [case.get("name") for case in tests]
    failed = [case.get("name") for case in tests
              if case.get("status") != "run" or any(case.find(tag) is not None for tag in ("failure", "error", "skipped"))]
    if (suite.tag != "testsuite" or suite.get("tests") != str(expected)
            or any(suite.get(key, "0") != "0" for key in ("failures", "errors", "skipped", "disabled"))
            or len(names) != expected or len(set(names)) != expected or not all(names) or failed):
        raise SystemExit(f"Expected {expected} distinct CTest passes, found {len(set(names))} names, "
                         f"failed or skipped: {failed}")
    return sorted(names)


def check_audio():
    # Upstream's CTest suite mostly exercises the library. Also drive the
    # installed converters and compare the decoded samples independently.
    samples = bytes(range(256)) * 16
    with wave.open("source.wav", "wb") as stream:
        stream.setparams((1, 2, 16000, 0, "NONE", ""))
        stream.writeframes(samples)
    run("build/sndfile-convert", "source.wav", "copy.aiff")
    run("build/sndfile-cmp", "source.wav", "copy.aiff")
    run("build/sndfile-convert", "copy.aiff", "result.wav")
    with wave.open("result.wav", "rb") as stream:
        if ((stream.getnchannels(), stream.getsampwidth(), stream.getframerate()) != (1, 2, 16000)
                or stream.readframes(stream.getnframes()) != samples):
            raise SystemExit("libsndfile PCM round trip failed")


def check_jpeg():
    with open("comment.jpg", "wb") as out:
        subprocess.run(["build/wrjpgcom", "-comment", "ELF check", "testimages/testimgint.jpg"],
                       stdout=out, check=True, timeout=120)
    if "ELF check" not in run("build/rdjpgcom", "comment.jpg").splitlines():
        raise SystemExit("JPEG comment round trip failed")


def cmake_project(package):
    flags = []
    if package == "tiff":
        flags = [f"-D{codec}=OFF" for codec in ("jpeg", "webp", "jbig", "lerc", "libdeflate", "lzma")]
    elif package == "libsndfile":
        flags = ["-DENABLE_EXTERNAL_LIBS=OFF", "-DENABLE_MPEG=OFF"]
    elif package == "libjpeg-turbo":
        flags = ["-DWITH_SIMD=OFF"]
    run("cmake", "-S", ".", "-B", "build", "-G", "Ninja", "-DCMAKE_POLICY_VERSION_MINIMUM=3.5",
        "-DCMAKE_C_COMPILER=clang", "-DCMAKE_CXX_COMPILER=clang++",
        f"-DCMAKE_EXE_LINKER_FLAGS={link_flag()}",
        f"-DCMAKE_SHARED_LINKER_FLAGS={link_flag()}", *flags)
    run("cmake", "--build", "build", jflag())
    report = Path.cwd() / "ctest.xml"
    run("ctest", "--test-dir", "build", jflag(), "--timeout", "120", "--no-tests=error",
        "--output-on-failure", "--output-junit", report)
    tests = ctest_results(report, CTEST_COUNTS[package])
    if package == "libsndfile":
        check_audio()
    elif package == "libjpeg-turbo":
        check_jpeg()
    return tests


def without_reasons(result):
    # They can name temporary objects, which differ in each run of Clang.
    if isinstance(result, dict):
        return {key: without_reasons(value) for key, value in result.items() if key != "reason"}
    return result


def verify_programs(directory, log, expected, linker):
    # Configure probes and test helpers are also linked. Only the pinned paths
    # count, and the last link of each must still match the file after testing.
    recorded = {}
    for line in log.read_text().splitlines():
        name, digest, result = json.loads(line)
        path = Path(name).relative_to(directory).as_posix()
        if path in expected and path in recorded and without_reasons(recorded[path][1]) != without_reasons(result):
            raise SystemExit(f"Inconsistent validation results after relinking {path}")
        recorded[path] = (digest, result)
    missing = set(expected) - recorded.keys()
    if missing:
        raise SystemExit(f"{linker} did not link: {sorted(missing)}")
    for name in expected:
        path = directory / name
        if not path.is_file() or path.resolve() != path or not os.access(path, os.X_OK):
            raise SystemExit(f"Missing or invalid executable from {linker}: {path}")
        check_digest(path, recorded[name][0])
    return recorded


def build(package, archive, directory, linker, full, validator=None):
    directory.mkdir()
    subprocess.run(["tar", "xf", archive, "--strip-components=1", "-C", directory], check=True)
    log = directory.with_suffix(".jsonl")
    log.touch(exist_ok=False)
    os.environ.update(UPSTREAM_LINKER=str(linker), UPSTREAM_LINKS=str(log),
                      BALD_CACHE="0", BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL="0")
    if validator:
        os.environ.update(validation.environment(validator, directory, PROGRAMS[package]))
    else:
        os.environ.pop("UPSTREAM_VALIDATOR", None)
        os.environ.pop("UPSTREAM_TARGETS", None)
    with contextlib.chdir(directory):
        if package == "netpbm-free":
            results = netpbm(full)
        elif package in CTEST_COUNTS:
            results = cmake_project(package)
        else:
            results = make_project(package)
    records = verify_programs(directory, log, PROGRAMS[package], linker)
    return results, validation.check_records(records, PROGRAMS[package]) if validator else None


def run_package_side(package, side, filename, archive, linker, driver, validator, full, build_jobs, prefix=""):
    global BUILD_JOBS, LOG_PREFIX
    BUILD_JOBS = build_jobs
    LOG_PREFIX = prefix
    print(f"{LOG_PREFIX}Testing {filename} ({side})", flush=True)
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as work:
        root = Path(work).resolve()
        # CMake parses Clang's verbose output for an ld command to find
        # the system library directories. Keep that basename on the driver.
        (root / "ld").symlink_to(driver)
        os.environ["UPSTREAM_DRIVER"] = str(root / "ld")
        results, programs = build(package, archive, root / side, linker, full, validator)
    return package, side, filename, results, programs, time.monotonic() - start


def run_package(package, filename, archive, bald, reference, driver, validator, full, build_jobs, prefix=""):
    global BUILD_JOBS, LOG_PREFIX
    BUILD_JOBS = build_jobs
    LOG_PREFIX = prefix
    print(f"{LOG_PREFIX}Testing {filename}", flush=True)
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as work:
        root = Path(work).resolve()
        # CMake parses Clang's verbose output for an ld command to find
        # the system library directories. Keep that basename on the driver.
        (root / "ld").symlink_to(driver)
        os.environ["UPSTREAM_DRIVER"] = str(root / "ld")
        actual, programs = build(package, archive, root / "bald", bald, full, validator)
        expected, _ = build(package, archive, root / "lld", reference, full)
    if actual != expected:
        raise SystemExit(f"{filename}: test outcomes differ from LLD")
    return package, filename, programs, time.monotonic() - start


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bald", type=Path)
    parser.add_argument("--project", action="append", choices=sorted(PROGRAMS))
    parser.add_argument("--extended", action="store_true", help="Include the nightly projects")
    parser.add_argument("--require-verified", action="store_true",
                        help="Fail after reporting if any selected Bald program is unsupported")
    parser.add_argument("--full", action="store_true", help="Run the full Netpbm suite")
    parser.add_argument("--jobs", type=int, default=1,
                        help="Number of upstream packages to build and test concurrently")
    parser.add_argument("--shard", help="Run shard K/N (1-based) of the selected packages")
    parser.add_argument("--archives", type=Path, default=Path("target/upstream-sources"))
    parser.add_argument("--report", type=Path, default=Path("target/upstream-validation/packages.json"))
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    shard = None
    if args.shard is not None:
        parts = args.shard.split("/")
        if len(parts) != 2 or not all(p.isdigit() for p in parts):
            parser.error("--shard must have the form K/N")
        shard = (int(parts[0]), int(parts[1]))
        if shard[1] < 1 or not 1 <= shard[0] <= shard[1]:
            parser.error("--shard must satisfy 1 <= K <= N")
    # Preserve the ld.lld driver name even when it is a symlink to lld.
    bald = args.bald.absolute()
    reference = shutil.which("ld.lld")
    if not reference:
        parser.error("ld.lld is required")
    reference = Path(reference).absolute()
    if not bald.is_file() or not os.access(bald, os.X_OK):
        parser.error(f"missing or non-executable Bald linker: {bald}")
    if bald.samefile(reference):
        parser.error("Bald and reference linker must be different executables")
    cache = args.archives.absolute()
    cache.mkdir(parents=True, exist_ok=True)
    sources = {filename.split("_")[0]: (digest, filename)
               for digest, filename in (line.split() for line in SOURCES.read_text().splitlines())}
    if sources.keys() != PROGRAMS.keys():
        parser.error("source and program manifests disagree")
    for package, paths in PROGRAMS.items():
        if not paths or len(paths) != len(set(paths)):
            parser.error(f"empty or duplicate {package} program list")
    defaults = [p for p in sources if args.extended or p not in NIGHTLY]
    selected = list(dict.fromkeys(args.project or defaults))
    if shard is not None:
        selected = shard_packages(selected, shard[0], shard[1])
        if not selected:
            parser.error(f"no packages assigned to shard {args.shard}")

    # Overlap parallel source archive downloads and checksum verification with
    # building the Rust driver.
    archives = {}
    with ThreadPoolExecutor(max_workers=min(8, max(1, len(selected)))) as fetch_pool:
        fetch_futures = {}
        for package in selected:
            digest, filename = sources[package]
            archive = cache / filename
            archives[package] = (filename, archive)
            fetch_futures[package] = fetch_pool.submit(fetch, archive, digest)
        driver, validator = build_tools()
        for package in selected:
            fetch_futures[package].result()

    report = validation.Report(args.report, require_verified=args.require_verified)
    total = 0

    def record(package, filename, programs, elapsed):
        nonlocal total
        report.add(package, programs)
        count = len(PROGRAMS[package])
        total += count
        print(f"{filename}: {count} programs linked, upstream checks passed with both linkers in {elapsed:.1f}s",
              flush=True)

    workers = min(args.jobs, len(selected) * 2)
    if workers <= 1:
        for package in selected:
            filename, archive = archives[package]
            record(*run_package(package, filename, archive, bald, reference, driver, validator, args.full, 4))
    else:
        build_jobs = max(1, (os.cpu_count() or 4) // workers)
        ordered = sorted(selected, key=lambda name: (-PACKAGE_WEIGHTS.get(name, 10), name))
        sides = {}
        completed = {}
        next_index = 0
        ctx = multiprocessing.get_context("spawn")
        with ProcessPoolExecutor(max_workers=workers, mp_context=ctx) as pool:
            futures = {}
            for package in ordered:
                filename, archive = archives[package]
                futures[pool.submit(
                    run_package_side, package, "bald", filename, archive,
                    bald, driver, validator, args.full, build_jobs, f"[{package}/bald] ",
                )] = (package, "bald")
                futures[pool.submit(
                    run_package_side, package, "lld", filename, archive,
                    reference, driver, None, args.full, build_jobs, f"[{package}/lld] ",
                )] = (package, "lld")
            try:
                for future in as_completed(futures):
                    package, side, filename, results, programs, elapsed = future.result()
                    pkg_sides = sides.setdefault(package, {})
                    pkg_sides[side] = (filename, results, programs, elapsed)
                    if "bald" in pkg_sides and "lld" in pkg_sides:
                        fn, actual, bald_programs, bald_elapsed = pkg_sides["bald"]
                        _, expected, _, lld_elapsed = pkg_sides["lld"]
                        if actual != expected:
                            raise SystemExit(f"{fn}: test outcomes differ from LLD")
                        completed[package] = (fn, bald_programs, max(bald_elapsed, lld_elapsed))
                        while next_index < len(selected) and selected[next_index] in completed:
                            ready = selected[next_index]
                            record(ready, *completed.pop(ready))
                            next_index += 1
            finally:
                for ready in selected[next_index:]:
                    if ready in completed:
                        record(ready, *completed.pop(ready))
    print(f"Linked {total} programs per linker. All selected upstream checks passed.")
    report.finish()


if __name__ == "__main__":
    main()
