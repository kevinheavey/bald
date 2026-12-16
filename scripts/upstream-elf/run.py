#!/usr/bin/env python3
"""Build pinned Linux programs with Bald and LLD and run upstream output checks."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
import wave

HERE = Path(__file__).resolve().parent
SOURCES = HERE / "sources.sha256"


def fetch(archive, digest):
    package = archive.name.split("_")[0]
    prefix = package[:4] if package.startswith("lib") else package[0]
    url = f"https://deb.debian.org/debian/pool/main/{prefix}/{package}/{archive.name}"
    if package == "toybox":
        url = "https://codeload.github.com/landley/toybox/tar.gz/refs/tags/0.8.12"
    if not archive.exists():
        with tempfile.NamedTemporaryFile(dir=archive.parent) as tmp:
            subprocess.run(["curl", "-fsSL", "--retry", "3", "-o", tmp.name, url], check=True)
            shutil.copyfile(tmp.name, archive)
    if hashlib.sha256(archive.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"SHA-256 mismatch for {archive}. Remove it and retry.")


def run(*command):
    print("+", *command, flush=True)
    with open("last-command.log", "w") as log:
        result = subprocess.run(command, stdout=log, stderr=subprocess.STDOUT)
    output = Path("last-command.log").read_text(errors="replace")
    if result.returncode:
        print(output[-12000:])
        raise SystemExit(f"{command[0]} failed ({result.returncode}) in {Path.cwd()}")
    return output


def netpbm(full):
    Path("config.mk").write_text(Path("config.mk.in").read_text() + f"""
CC = clang -std=gnu11
LD = $(CC) --ld-path={HERE}/ld
CFLAGS_SHLIB = -fPIC
CFLAGS_CONFIG = -O0
BUILD_FIASCO = N
JASPERLIB = NONE
JBIGLIB = NONE
ZLIB = libz.so
""")
    run("make", "-j4")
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
    run("make", "-j4", f"CC={HERE}/cc", "CFLAGS=-O0", "-f", "makefile.basic", "gtoolsbits", "naucompare")
    output = run("sh", "./fast-tests")
    if output.count(" OK\n") != 26 or "PASSED ALL TESTS" not in output:
        raise SystemExit(f"Expected 26 nauty answer comparisons: {output[-1000:]}")


def coreutils():
    # Reuse feature probes between the two clean builds. Both configure runs
    # have the same flags and host, only the wrapper's linker changes.
    run("./configure", "CC=clang", "CFLAGS=-O0 -g0", f"LDFLAGS=--ld-path={HERE}/ld",
        "--disable-nls", "--cache-file=../config.cache",
        "FORCE_UNSAFE_CONFIGURE=1")
    run("make", "-j4")
    tests = ["tests/" + path for path in (HERE / "coreutils.tests").read_text().split()]
    output = run("make", "-j4", "check", "SUBDIRS=.", "TESTS=" + " ".join(tests))
    passed = re.findall(r"^PASS: (tests/\S+)$", output, re.M)
    if len(set(tests)) != 67 or sorted(passed) != sorted(tests):
        raise SystemExit(f"Missing Coreutils passes: {sorted(set(tests) - set(passed))}")
    print(f"Coreutils: {len(passed)} checks passed")
    return sorted(passed)


TOYS = (HERE / "toybox.tests").read_text().split()


def toybox():
    # test.sh clears generated/testdir on every build. In a batch the earlier
    # standalone executables disappear and their tests silently skip.
    passed = {}
    for tool in TOYS:
        output = run("env", "CC=clang", "OPTIMIZE=-O0", "NOSTRIP=1", "UNSTRIPPED=unstripped",
                     "LC_ALL=C", "TZ=UTC", f"LDFLAGS=--ld-path={HERE}/ld", "scripts/test.sh", tool)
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
        run("make", "-j4", cc, "OFLAGS=-O0", "libgif.so", "libutil.so", *tools.split())
        # The shell loops in tests/makefile can mask an earlier cmp failure.
        output = run("make", "-C", "tests", ".SHELLFLAGS=-ec")
        if "No output is good news" not in output:
            raise SystemExit("GIFLIB regression checks did not finish")
    elif package == "cc65":
        run("make", "-j4", cc, "USER_CFLAGS=-O0", "bin")
        run("make", "-j4", "none")
        for suite, comparisons in (("asm", 13), ("dasm", 1)):
            output = run("make", "-C", f"test/{suite}", "all")
            if output.count(f"\n../../testwrk/{suite}/bdiff ") != comparisons:
                raise SystemExit(f"Missing cc65 {suite} byte comparisons")
    elif package == "quickjs":
        flags = [cc, "CONFIG_CLANG=y", "CFLAGS_OPT=$(CFLAGS) -O0"]
        run("make", "-j4", *flags, "qjs", "tests/bjson.so", "examples/point.so")
        if run("make", *flags, "test").count("./qjs ") != 10:
            raise SystemExit("Expected ten QuickJS script tests")
    elif package == "lzip":
        run("./configure", "CXX=clang++", "CXXFLAGS=-O0", f"LDFLAGS=--ld-path={HERE}/ld")
        run("make", "-j4")
        if "tests completed successfully." not in run("make", "check"):
            raise SystemExit("lzip checks did not finish")
    elif package == "bzip2":
        run("make", "-j4", cc, "CFLAGS=-O0", "bzip2", "bzip2recover")
        if run("make", "check").count("\ncmp ") != 6:
            raise SystemExit("Expected six bzip2 byte comparisons")
    else:
        raise ValueError(package)


CTEST_COUNTS = {"cmark": 9, "tiff": 143, "brotli": 14, "libsndfile": 143, "libjpeg-turbo": 662}
MEDIA_TOOLS = {
    "libsndfile": {"sndfile-info", "sndfile-play", "sndfile-convert", "sndfile-cmp",
                   "sndfile-metadata-set", "sndfile-metadata-get", "sndfile-interleave",
                   "sndfile-deinterleave", "sndfile-concat", "sndfile-salvage"},
    "libjpeg-turbo": {"cjpeg", "djpeg", "jpegtran", "tjbench", "wrjpgcom", "rdjpgcom"},
}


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
                       stdout=out, check=True)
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
        f"-DCMAKE_EXE_LINKER_FLAGS=--ld-path={HERE}/ld",
        f"-DCMAKE_SHARED_LINKER_FLAGS=--ld-path={HERE}/ld", *flags)
    run("cmake", "--build", "build", "-j4")
    output = run("ctest", "--test-dir", "build", "-j4", "--timeout", "120", "--no-tests=error", "--output-on-failure")
    tests = sorted(re.findall(r"Test\s+#\d+: (\S+)\s+\.+\s+Passed", output))
    if len(tests) != CTEST_COUNTS[package]:
        raise SystemExit(f"Unexpected {package} test coverage: {output[-1200:]}")
    if package == "libsndfile":
        check_audio()
    elif package == "libjpeg-turbo":
        check_jpeg()
    return tests


COUNTS = {"netpbm-free": 322, "nauty": 54, "giflib": 14, "cc65": 12, "tiff": 20,
          "quickjs": 2, "bzip2": 2, "lzip": 1, "cmark": 1, "brotli": 1,
          "coreutils": 106, "toybox": 37,
          **{name: len(tools) for name, tools in MEDIA_TOOLS.items()}}


def is_program(package, path):
    if package == "coreutils":
        return path.parent == Path("src") and path.name not in {"libstdbuf.so", "getlimits", "make-prime-list"}
    if package == "toybox":
        return path.parent == Path("unstripped") and path.name in TOYS
    if package in MEDIA_TOOLS:
        return path.name in MEDIA_TOOLS[package]
    if package == "netpbm-free":
        return path.parts[0] in {"analyzer", "converter", "editor", "generator", "other"}
    if package == "tiff":
        return path.parent == Path("build/tools")
    if package in {"cmark", "brotli"}:
        return path.name == package
    return ".so" not in path.name and path.name != "naucompare"


def build(package, archive, directory, linker, full):
    directory.mkdir()
    subprocess.run(["tar", "xf", archive, "--strip-components=1", "-C", directory], check=True)
    os.chdir(directory)
    log = directory / "links.log"
    os.environ.update(UPSTREAM_LINKER=str(linker), UPSTREAM_LINKS=str(log),
                      BALD_CACHE="0", BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL="0")
    if package == "netpbm-free":
        results = netpbm(full)
    elif package in CTEST_COUNTS:
        results = cmake_project(package)
    else:
        results = make_project(package)
    programs = set()
    for line in log.read_text().splitlines():
        path = Path(line)
        if path == Path(os.devnull):  # Toybox checks which libraries can be linked.
            continue
        if is_program(package, path.relative_to(directory)):
            with path.open("rb") as binary:
                if binary.read(4) != b"\x7fELF":
                    raise SystemExit(f"Missing ELF signature: {path}")
            programs.add(path.name)
    if len(programs) != COUNTS[package]:
        raise SystemExit(f"Expected {COUNTS[package]} {package} programs from {linker}, got {len(programs)}")
    return programs, results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bald", type=Path)
    parser.add_argument("--project", action="append", choices=sorted(COUNTS))
    parser.add_argument("--extended", action="store_true", help="Include the nightly projects")
    parser.add_argument("--full", action="store_true", help="Run the full Netpbm suite")
    parser.add_argument("--archives", type=Path, default=Path("target/upstream-sources"))
    args = parser.parse_args()
    # Preserve the ld.lld driver name even when it is a symlink to lld.
    bald = args.bald.absolute()
    reference = shutil.which("ld.lld")
    if not reference:
        parser.error("ld.lld is required")
    cache = args.archives.absolute()
    cache.mkdir(parents=True, exist_ok=True)
    sources = {filename.split("_")[0]: (digest, filename)
               for digest, filename in (line.split() for line in SOURCES.read_text().splitlines())}
    if sources.keys() != COUNTS.keys():
        parser.error("source manifest and project counts disagree")
    total = 0
    nightly = {*MEDIA_TOOLS, "coreutils", "toybox"}
    defaults = [p for p in sources if args.extended or p not in nightly]
    for package in dict.fromkeys(args.project or defaults):
        digest, filename = sources[package]
        archive = cache / filename
        fetch(archive, digest)
        print(f"Testing {filename}", flush=True)
        start = time.monotonic()
        with tempfile.TemporaryDirectory() as work:
            try:
                actual = build(package, archive, Path(work) / "bald", bald, args.full)
                expected = build(package, archive, Path(work) / "lld", reference, args.full)
            finally:
                os.chdir(HERE)
        if actual != expected:
            raise SystemExit(f"{filename}: program names or test outcomes differ from LLD")
        total += len(actual[0])
        print(f"{filename}: {len(actual[0])} programs linked, upstream checks passed with both linkers in {time.monotonic()-start:.1f}s")
    print(f"Linked {total} programs per linker. All selected upstream checks passed.")


if __name__ == "__main__":
    main()
