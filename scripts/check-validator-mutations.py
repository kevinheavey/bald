#!/usr/bin/env python3
"""Run focused validator test mutations in an isolated offline Cargo workspace."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
# File relative to crates/bald-validate-, test crate / suite, and a single substitution.
CASES = (
    ("archive/src/lib.rs", "archive/selection", "s.offset().0 == offset &&", "s.offset().0 <= offset &&"),
    ("build-id/src/lib.rs", "build-id/notes", "descriptor == &hash.finalize()[..]",
     "descriptor[..16] == hash.finalize()[..16]"),
    ("got/src/lib.rs", "got/table", "if observed != target {", "if observed != target && observed == 0 {"),
    ("history/src/forward.rs", "history/entries", "if before == after", "if std::mem::size_of_val(before) == std::mem::size_of_val(after)"),
    ("history/src/unwind.rs", "history/unwind", "raw.get(range) == Some(bytes)",
     "raw.get(range).is_some_and(|old| old.len() == bytes.len())"),
    ("history/src/tls.rs", "history/tls", 'outside(load, tls).ok_or("invalid moved TLS mapping")?',
     'outside(load, tls).ok_or("invalid moved TLS mapping")?.into_iter().take(1)'),
    ("history/src/data.rs", "placement/retirement", "old.get(range) == Some(gap)", "old.get(range).is_some()"),
    ("placement/src/lib.rs", "placement/retirement", "if cursor > start {", "if cursor > start + 1 {"),
    ("icf/src/relation.rs", "icf/partitions", "i128::from(value) + i128::from(r.addend)", "i128::from(value) + 0"),
    ("report/src/lib.rs", "report/lib", '"unwind" => c.checks.unwind', '"unwind" => true'),
)


def run(work, suite, *, mutant):
    package, target = suite.split("/")
    tests = ["--lib"] if target == "lib" else ["--test", target]
    result = subprocess.run(["cargo", "test", "--offline", "-p", "bald-validate-" + package, *tests],
                            cwd=work, capture_output=True, text=True, timeout=180,
                            env=dict(os.environ, CARGO_TARGET_DIR=str(work / "target"), CARGO_PROFILE_DEV_DEBUG="0",
                                     CARGO_INCREMENTAL="0"))
    if result.returncode == 0 and "test result: ok." in result.stdout and "running 0 tests" not in result.stdout:
        return []
    # A build error, process crash or unavailable tool is never a caught mutation.
    failed = [line.removeprefix("test ").split(" ... ")[0] for line in result.stdout.splitlines() if line.endswith(" ... FAILED")]
    if mutant and failed and "test result: FAILED." in result.stdout:
        return failed
    raise RuntimeError(f"{suite} could not run\n{result.stdout}\n{result.stderr[-3000:]}")


def check(work):
    for file in ("Cargo.toml", "Cargo.lock", "rust-toolchain.toml"):
        shutil.copyfile(ROOT / file, work / file)
    (work / "third-party").symlink_to(ROOT / "third-party", target_is_directory=True)
    for package in ROOT.glob("crates/bald-validate*"):
        shutil.copytree(package, work / "crates" / package.name)
    for suite in sorted({case[1] for case in CASES}):
        run(work, suite, mutant=False)
    survivors = []
    for file, suite, before, after in CASES:
        path = work / "crates" / ("bald-validate-" + file)
        text = path.read_text()
        if text.count(before) != 1:
            raise ValueError(f"stale or ambiguous mutation in {file}: {before}")
        path.write_text(text.replace(before, after))
        try:
            failed = run(work, suite, mutant=True)
        finally:
            path.write_text(text)
        print(file, ", ".join(failed) if failed else "survived", flush=True)
        if not failed:
            survivors.append(file)
    if survivors:
        raise RuntimeError(f"validator mutations survived: {survivors}")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="validator-mutations-") as directory:
        check(Path(directory))
