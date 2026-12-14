"""Pinned compiler workloads shared by the smoke and expanded suites."""

import os
import subprocess
import tempfile

from script_support import sha256_file

PINS = {
    "gcc": ("gcc-mirror/gcc", "3d8f71962fdc3a880594045bcdc213a78086f1e1", "gcc/testsuite"),
    "llvm": ("llvm/llvm-test-suite", "d2ab372c302d400d6eb6ba9b03f57861a4f82180", "MultiSource"),
}
ARCHIVES = {
    "gcc": "eb8e11d9a526bb8e6d0ab174a5e1c5c75a3cf5997f06e3198c609d6bf4bf1226",
    "llvm": "34fe83d2946dad3f00535b8a6e862da2347f513d073d04448c8081e5cac238f3",
}


def prepare(work, suite, offline):
    repo, revision, _ = PINS[suite]
    cache = work.parent / "cache"
    cache.mkdir(exist_ok=True)
    archive = cache / f"{suite}-{revision}.tar.gz"
    if not archive.exists():
        if offline:
            raise SystemExit(f"missing offline archive: {archive}")
        url = f"https://codeload.github.com/{repo}/tar.gz/{revision}"
        with tempfile.NamedTemporaryFile(dir=cache) as tmp:
            subprocess.run(["curl", "-fsSL", "--retry", "2", "--max-time", "900",
                            url, "-o", tmp.name], check=True)
            if sha256_file(tmp.name) != ARCHIVES[suite]:
                raise SystemExit(f"unexpected {suite} archive digest from {url}")
            os.link(tmp.name, archive)
    elif sha256_file(archive) != ARCHIVES[suite]:
        raise SystemExit(f"bad checksum for {archive}, remove the file to fetch again")
    dest = work / "sources" / suite
    dest.mkdir(parents=True)
    command = ["tar", "-xzf", archive, "-C", dest, "--strip-components=1"]
    if suite == "gcc":
        command += [f"gcc-{revision}/gcc/testsuite/{name}" for name in
                    ("gcc.c-torture", "gcc.dg", "g++.dg", "c-c++-common", "lib")]
    subprocess.run(command, check=True)
    return dest / "gcc/testsuite" if suite == "gcc" else dest
