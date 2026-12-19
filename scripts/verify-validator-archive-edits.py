#!/usr/bin/env python3
"""Replay a Linux x86-64 compiler history with duplicate-name archive providers.

Requires a filesystem supporting in-place patches in TMPDIR. The link line
and client stay fixed throughout. Only the regular archive's members change.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from script_support import load_script, sha256_file
from static_elf_verification import require

checks = load_script("verify-validator-minigzip.py")
ROOT = Path(__file__).resolve().parents[1]
BASE = "base/result.o"
ALT = "alt/result.o"
NESTED = "nested/result.o"
HELPER = "adjust.o"

# All three providers are strong definitions of the same symbol in
# members named result.o. Only their archive occurrences distinguish them.
HISTORY = [
    ("cold", [BASE], 11, "startup"),
    ("restart", [BASE], 11, "null-link"),
    ("insert", [ALT, BASE], 22, "startup"),
    ("after-insert", [ALT, BASE], 22, "null-link"),
    ("swap", [BASE, ALT], 11, "patch-link"),
    ("after-swap", [BASE, ALT], 11, "null-link"),
    ("swap-back", [ALT, BASE], 22, "patch-link"),
    ("remove", [BASE], 11, "startup"),
    ("backward-pull", [HELPER, NESTED, BASE], 33, "startup"),
    ("after-pull", [HELPER, NESTED, BASE], 33, "null-link"),
    ("restore", [BASE], 11, "startup"),
    ("final-restart", [BASE], 11, "null-link"),
]


def prepare(work, cc, env):
    source = (ROOT / "perf/floors/input-read-floor.c").read_text()
    require(source.count("return 0;") == 1, "unexpected input-read-floor main")
    client = "extern int result(unsigned long);\n" + source.replace("return 0;", "return result(sink);")
    for obj, code in [
        ("client.o", client),
        (BASE, "int result(unsigned long x) { return x + 11; }"),
        (ALT, "int result(unsigned long x) { return x + 22; }"),
        (NESTED, "extern int adjust(unsigned long); int result(unsigned long x) { return adjust(x) + 3; }"),
        (HELPER, "int adjust(unsigned long x) { return x + 30; }"),
    ]:
        path = work / Path(obj).with_suffix(".c")
        path.parent.mkdir(exist_ok=True)
        path.write_text(code)
        subprocess.run([cc, "-O2", "-pthread", "-c", path, "-o", obj], cwd=work, env=env, check=True, timeout=30)

    # The worker sums one byte per cache line in each of four passes.
    data = bytes(range(1, 129))
    (work / "data").write_bytes(data)
    return 4 * sum(data[::64])


def history(args, cc, work):
    driver = work / "ld.bfd"
    driver.symlink_to(args.linker)
    shim = work / "shim"
    shim.mkdir()
    wrapper = shim / driver.name
    wrapper.write_text('#!/bin/sh\nexec "$SNAPSHOT" run "$DEST" "$DRIVER" "$@" >"$DEST.pin"\n')
    wrapper.chmod(0o700)
    env = dict(checks.environment(), BALD_CACHE=str(work / "cache"), BALD_INTERNAL_REPLACE_SPACING="0",
               DRIVER=str(driver), SNAPSHOT=str(args.snapshot))
    total = prepare(work, cc, env)
    command = [cc, "-B./shim/", "-fuse-ld=bfd", "-pthread", "-Wl,--no-fork,--incremental,--stats",
               "-o", "app", "client.o", "lib.a"]
    previous = None
    after = []
    for label, members, increment, route in HISTORY:
        dest = work / label
        archive = work / "lib.a"
        if route != "null-link":
            archive.unlink(missing_ok=True)
            subprocess.run(["ar", "rcsD", "lib.a", *members], cwd=work, env=env, check=True, timeout=30)
        run = subprocess.run(command, cwd=work, env=dict(env, DEST=str(dest)), capture_output=True, text=True, timeout=60)
        observed = re.findall(r"^bald:\s+(startup|null-link|patch-link|replace-link):", run.stderr, re.M)
        require(run.returncode == 0 and observed == [route], f"{cc} {label}: expected {route}\n{run.stderr}")
        if route == "startup":
            after.clear()
            if previous:
                require("changed inputs are not safely patchable" in run.stderr, run.stderr)

        record = json.loads((dest / "manifest.json").read_bytes())
        image = dest / record["output_sha256"]
        sealed = {Path(f["path"]): f["sha256"] for f in record["files"]}
        for path in (archive, work / "client.o"):
            require(sealed[path] == sha256_file(path), f"{label}: wrong sealed input {path}")
        # Ubuntu drivers request RELRO and sometimes eager binding. Replay
        # checks both against the image after validating the capture below.
        unexpected = set(record["unchecked"]) - {"-z relro", "-z now"}
        require(not unexpected, f"{label}: unexpected options {sorted(unexpected)}")
        require(image.name == sha256_file(work / "app"), f"{label}: incomplete capture")
        print(cc, label, route, checks.validate(args.validator, dest, after), flush=True)

        app = subprocess.run(["./app", "1"], cwd=work, env=env, input="data\n", capture_output=True, text=True, timeout=10)
        require(app.returncode == (total + increment) % 256 and "threads= 1" in app.stdout and "1 files" in app.stdout,
                f"{label}: wrong client result {app}")
        if route == "null-link":
            require(previous.name == image.name, f"{label}: restart changed the image")
        elif previous:
            reason = checks.reject_stale(args.validator, dest, previous, after)
            # Selecting the other same-sized provider must fail on the
            # actual instruction byte, even though the symbol table agrees.
            expected = 'extent for ".text"' if label in ("backward-pull", "restore") else "unrelocated byte"
            require(expected in reason, f"{label}: {reason}")
        after.append(dest)
        previous = image


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("linker", "snapshot", "validator"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    args = parser.parse_args()
    args.linker = args.linker.resolve(strict=True)
    args.snapshot = args.snapshot.resolve(strict=True)
    args.validator = args.validator.resolve(strict=True)
    from concurrent.futures import ThreadPoolExecutor

    def run_cc(cc):
        with tempfile.TemporaryDirectory() as tmp:
            history(args, cc, Path(tmp))

    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(run_cc, ("gcc", "clang")))


if __name__ == "__main__":
    main()
