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

HERE = Path(__file__).resolve().parent
SOURCES = HERE / "sources.sha256"


def fetch(archive, digest):
    package = archive.name.split("_")[0]
    prefix = package[:4] if package.startswith("lib") else package[0]
    url = f"https://deb.debian.org/debian/pool/main/{prefix}/{package}/{archive.name}"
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


def build(archive, directory, linker, full):
    directory.mkdir()
    subprocess.run(["tar", "xf", archive, "--strip-components=1", "-C", directory], check=True)
    os.chdir(directory)
    log = directory / "links.log"
    os.environ.update(UPSTREAM_LINKER=str(linker), UPSTREAM_LINKS=str(log),
                      BALD_CACHE="0", BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL="0")
    results = netpbm(full)
    programs = set()
    for line in log.read_text().splitlines():
        path = Path(line)
        if path.relative_to(directory).parts[0] in {"analyzer", "converter", "editor", "generator", "other"}:
            with path.open("rb") as binary:
                if binary.read(4) != b"\x7fELF":
                    raise SystemExit(f"Missing ELF signature: {path}")
            programs.add(path.name)
    if len(programs) != 322:
        raise SystemExit(f"Expected 322 Netpbm utilities from {linker}, got {len(programs)}")
    return programs, results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bald", type=Path)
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
    digest, filename = SOURCES.read_text().split()
    archive = cache / filename
    fetch(archive, digest)
    start = time.monotonic()
    with tempfile.TemporaryDirectory() as work:
        try:
            actual = build(archive, Path(work) / "bald", bald, args.full)
            expected = build(archive, Path(work) / "lld", reference, args.full)
        finally:
            os.chdir(HERE)
    if actual != expected:
        raise SystemExit(f"{filename}: program names or test outcomes differ from LLD")
    print(f"{filename}: {len(actual[0])} programs, upstream checks matched LLD in {time.monotonic()-start:.1f}s")


if __name__ == "__main__":
    main()
