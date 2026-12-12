#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Run every Kani harness in the workspace.

A crate is checked when a Rust file under its src/ or tests/ contains a
`#[kani::proof]`, so new harnesses are picked up without editing CI.
Stubbing is enabled because some harnesses replace production lookups.
With --parallel, Kani runs harnesses on its worker pool with terse output
and shares an invocation across selected small suites in the same shard.
--shard INDEX COUNT distributes crates across CI jobs by estimated verification time.

Install the pinned verifier first:
    cargo install --locked kani-verifier --version 0.68.0 && cargo kani setup

Usage: scripts/kani.py [--list] [--parallel] [--shard INDEX COUNT] [CRATE...]
"""

import argparse
import os
import re
import subprocess
import sys
import time
from pathlib import Path

from static_elf_verification import kani_environment, verify_loader_string_harnesses, verify_output_conflict_harnesses

KANI_VERSION = "0.68.0"
ROOT = Path(__file__).resolve().parent.parent


# The slow tail of the 70-crate hosted profile (Actions run 48615358272).
# An ordinary crate takes roughly half a minute. New crates use that estimate.
LONG_CRATE_SECONDS = {
    "bald-args-parse-a": 264,
    "bald-elf-replace-eh": 246,
    "bald-elf-replace-moves": 210,
    "bald-elf-replace-spans": 199,
    "bald-elf-replace-unwind": 185,
    "bald-args-diagnostics": 127,
    "bald-args-pe-options": 126,
    "bald-args-values": 122,
    "bald-elf-incr-loader": 122,
}


def shard_crates(crates: list[str], index: int, count: int) -> list[str]:
    if count == 1:
        return crates
    if index > len(crates):
        return []
    loads = [0] * min(count, len(crates))
    shards: list[list[str]] = [[] for _ in loads]

    def seconds(crate: str) -> int:
        return LONG_CRATE_SECONDS.get(crate, 35)

    for crate in sorted(crates, key=seconds, reverse=True):
        lightest = min(range(len(loads)), key=loads.__getitem__)
        shards[lightest].append(crate)
        loads[lightest] += seconds(crate)
    return shards[index - 1]


# These short suites leave most of Kani's workers idle on their own.
# Keep heavy suites and crates with custom verifier flags isolated.
SHARED_RUN = {
    "bald-bucket-sort",
    "bald-macho-chain-encoding",
    "bald-parallel-write",
    "bald-pe-image-relocations",
    "bald-riscv-encoding",
    "bald-wasm-replace-check",
}


def verification_groups(selected: list[str], parallel: bool) -> list[list[str]]:
    shared = [crate for crate in selected if crate in SHARED_RUN]
    if not parallel or len(shared) < 2 or len(shared) != len(set(shared)):
        return [[crate] for crate in selected]
    groups = []
    for crate in selected:
        if crate == shared[0]:
            groups.append(shared)
        elif crate not in SHARED_RUN:
            groups.append([crate])
    return groups


def crates_with_proofs() -> list[str]:
    found = []
    for manifest in sorted((ROOT / "crates").glob("*/Cargo.toml")):
        crate = manifest.parent
        sources = [path for sub in ("src", "tests") for path in (crate / sub).rglob("*.rs")]
        if any("kani::proof" in path.read_text(errors="replace") for path in sources):
            found.append(crate.name)
    return found


def installed_version() -> str | None:
    try:
        out = subprocess.run(["cargo", "kani", "--version"], capture_output=True, text=True, cwd=ROOT)
    except FileNotFoundError:
        return None
    for line in out.stdout.splitlines():
        if line.startswith("Kani Rust Verifier"):
            return line.split()[3]
    return None


def verify_with_loop_bounds(command: list[str], env: dict[str, str], *, cbmc_args=()) -> int:
    # Discover the loop IDs for this compiler build. Unwinding assertions remain enabled.
    backend = ["-Z", "unstable-options"]
    listing = subprocess.run([*command, *backend, "--output-format", "old", "--cbmc-args", "--show-loops"],
                             cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if listing.returncode:
        print(listing.stdout, file=sys.stderr)
        return listing.returncode
    parts = re.split(r"^Checking harness (.+?)\.\.\.$", listing.stdout, flags=re.MULTILINE)
    summary = re.search(r"Complete - (\d+) successfully verified harnesses, 0 failures, (\d+) total", listing.stdout)
    count = len(parts[1::2])
    if not count or not summary or (count, count) != tuple(map(int, summary.groups())):
        return subprocess.run(command, cwd=ROOT, env=env).returncode

    for harness, report in zip(parts[1::2], parts[2::2], strict=True):
        args = [*command, "--exact", "--harness", harness]
        bounds = []
        for loop, function in re.findall(r"^Loop (\S+):\n  [^\n]+ function ([^\n]+)$", report, re.MULTILINE):
            if harness == "input_admission_controls_the_stack_header_and_warning_origin":
                # Three files, with one section each.
                if function == "bald_elf_stack_policy::gnu" or "closure@bald_elf_stack_policy::gnu::" in function:
                    bounds.append(f"{loop}:4")
                elif "closure@bald_elf_stack_policy::contributes::" in function:
                    bounds.append(f"{loop}:2")
            elif harness.startswith("coff_address_requests_") or harness == "address_key_split_matches_the_standard_library":
                # Only bytewise operations on the option literals need a larger bound.
                byte_loops = ("memcmp", "core::slice::memchr::memchr_naive",
                              "core::slice::ascii::<impl [u8]>::eq_ignore_ascii_case_simple",
                              "core::num::<impl u64>::from_ascii_bytes_radix_impl", "bald_args_spelling::auto_radix_digits")
                if function in byte_loops or "::to_ascii_lowercase::" in function:
                    bounds.append(f"{loop}:24")
        if bounds:
            args.extend([*backend, "--cbmc-args", *cbmc_args, "--unwindset", ",".join(bounds)])
        result = subprocess.run(args, cwd=ROOT, env=env)
        if result.returncode:
            return result.returncode
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--list", action="store_true", help="print the crates with harnesses and exit")
    parser.add_argument("--parallel", action="store_true", help="verify harnesses in parallel and group small suites")
    parser.add_argument("--shard", nargs=2, type=int, metavar=("INDEX", "COUNT"), default=(1, 1),
                        help="select one of COUNT shards, numbered from 1")
    parser.add_argument("crates", nargs="*", help="check only these crates")
    args = parser.parse_args()

    crates = crates_with_proofs()
    unknown = sorted(set(args.crates) - set(crates))
    if unknown:
        print(f"kani: no harnesses in {', '.join(unknown)}", file=sys.stderr)
        return 2
    selected = args.crates or crates
    if not selected and not args.list:
        print("kani: no crate contains a #[kani::proof]", file=sys.stderr)
        return 1

    index, count = args.shard
    if not 1 <= index <= count:
        parser.error("--shard requires 1 <= INDEX <= COUNT")
    selected = shard_crates(selected, index, count)
    if args.list:
        for crate in selected:
            print(crate)
        return 0
    if not selected:
        print(f"kani: no crates assigned to shard {index} of {count}")
        return 0

    version = installed_version()
    if version != KANI_VERSION:
        print(f"kani: need Kani {KANI_VERSION}, found {version or 'none'}", file=sys.stderr)
        print(f"kani: cargo install --locked kani-verifier --version {KANI_VERSION} && cargo kani setup",
              file=sys.stderr)
        return 2

    github = "GITHUB_ACTIONS" in os.environ
    env = kani_environment()
    bounded_checks = {
        "bald-args-native": verify_output_conflict_harnesses,
        "bald-layout-dyn-strings": verify_loader_string_harnesses,
    }
    flags = ["--jobs", "--output-format=terse"] if args.parallel else []
    results = []
    for group in verification_groups(selected, args.parallel):
        label = ", ".join(group)
        print(f"::group::kani {label}" if github else f"== kani {label}", flush=True)
        start = time.monotonic()
        # The loop-bound runs choose their own output format, which --jobs cannot share.
        command = ["cargo", "kani", "--tests", "-Z", "stubbing"]
        for package in group:
            command.extend(["-p", package])
        crate = group[0] if len(group) == 1 else None
        if crate == "bald-args-pe-options":
            rc = verify_with_loop_bounds([*command, "-Z", "restrict-vtable", "--solver", "minisat"],
                                         dict(env, CARGO_BUILD_JOBS="1"), cbmc_args=("--object-bits", "12", "--arrays-uf-never"))
        elif crate == "bald-elf-stack-policy":
            rc = verify_with_loop_bounds(command, env)
        elif crate in bounded_checks:
            try:
                bounded_checks[crate](env)
                rc = 0
            except (ValueError, subprocess.CalledProcessError) as error:
                print(error, file=sys.stderr)
                rc = 1
        else:
            rc = subprocess.run([*command, *flags], cwd=ROOT, env=env).returncode
        results.append((label, rc, time.monotonic() - start))
        if github:
            print("::endgroup::", flush=True)

    print()
    for label, rc, seconds in results:
        print(f"{'ok  ' if rc == 0 else 'FAIL'} {label} ({seconds:.0f} s)")
    failed = [label for label, rc, _ in results if rc != 0]
    if failed:
        print(f"kani: {len(failed)} of {len(results)} verification runs failed", file=sys.stderr)
        return 1
    print(f"kani: all {len(selected)} crates verified")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
