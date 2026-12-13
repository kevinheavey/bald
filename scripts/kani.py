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


# Hosted Actions runs 48637741967 and 48781625870. Adjust the five
# refactored suites using local measurements and move the worker-count
# cost from args-spelling to args-threads. The two serial suites lack
# individual times. Reserve roughly half of each shard's unexplained
# time for them, pending a new profile. PE gap, ordered state and Mach-O
# estimates use local Kani 0.68.0 timings. The new COFF, Wasm, SFrame
# and CFI suites use rounded local estimates pending hosted timings.
LONG_CRATE_SECONDS = {
    "bald-layout-dyn-strings": 1100,
    # The response harnesses run serially. Estimate the whole suite.
    "bald-response": 1200,
    # Local suite time with two concurrent cache decoder checks.
    "bald-layout-bin-merge-scan": 140,
    "bald-output-record-copy": 120,
    "bald-input-format": 70,
    # Nine serial harnesses including table serialization and both lookups.
    # Allow for loop discovery and per-harness compilation.
    "bald-layout-dyn-gnu-order": 630,
    # Follow-ups measured with Kani 0.68 on a shared four-core host.
    # Account for the whole serial run of the MSF and GC suites.
    "bald-pdb-msf": 300,
    "bald-gc-mark": 450,
    "bald-dynamic": 150,
    "bald-pauth-relr": 150,
    "bald-elf-replace-relr": 140,
    "bald-output-dyn-relocs": 120,
    "bald-layout-settle": 80,
    "bald-elf-replace-imports-kept": 65,
    "bald-layout-veneer": 55,
    # Rounded local timings for the slowest harness in each enlarged
    # suite. In parallel mode the other harnesses can run alongside it.
    "bald-pdb-type-index": 440,
    "bald-resolve-extract-onepass": 280,
    "bald-elf-incr-endbr": 380,
    "bald-aarch64-memtag": 220,
    "bald-version-script-lex": 210,
    "bald-call-graph-sort": 205,
    "bald-veneer-bins": 200,
    "bald-layout-merge-types": 170,
    "bald-bucket-sort": 150,
    "bald-llvm-lto-policy": 140,
    "bald-script-expr": 130,
    "bald-parallel-write": 130,
    "bald-resolve-shards": 130,
    "bald-eh-frame": 120,
    "bald-layout-placement": 120,
    "bald-pe-icf-candidates": 120,
    "bald-wasm-tables": 120,
    "bald-wasm-segments": 80,
    "bald-elf-replace-symtab": 110,
    "bald-layout-bin-merge-grouped": 110,
    "bald-resolve-comdat": 110,
    "bald-pdb-index": 110,
    # Local estimates for the repair, installation and page-boundary suites.
    "bald-output-patch-validate": 350,
    "bald-output-patch": 220,
    "bald-input-relocations": 245,
    "bald-elf-incr-endbr-scalar": 165,
    "bald-pdb-msf-write": 90,
    "bald-elf-relr": 205,
    "bald-pe-write-reloc": 95,
    "bald-output-build": 50,
    "bald-args-parse-a": 275,
    "bald-args-parse-macho": 262,
    "bald-args-parse-b": 257,
    "bald-coff-tail-merge": 250,
    "bald-elf-replace-eh": 240,
    "bald-args-threads": 180,
    "bald-args-native": 175,
    "bald-wasm-options": 152,
    "bald-wasm-replace-image": 147,
    "bald-elf-replace-population": 145,
    "bald-eh-frame-rewrite": 143,
    "bald-sframe": 141,
    "bald-pe-write-headers": 140,
    "bald-args-pe-options": 127,
    "bald-pe-incr-gaps": 127,
    "bald-args-diagnostics": 126,
    "bald-macho-incr-image": 121,
    "bald-args-values": 116,
    "bald-input-selection": 116,
    "bald-args-pe-defaults": 110,
    "bald-elf-replace-spans": 110,
    "bald-wasm-replace-check": 110,
    "bald-wasm-compress": 106,
    "bald-elf-incr-loader": 100,
    "bald-macho-incr-slots-state": 100,
    "bald-elf-replace-unwind": 100,
    "bald-args-state": 97,
    "bald-pe-incr-ordered-state": 87,
    "bald-output-prepare-ranges": 85,
    "bald-args-script-command": 76,
    "bald-macho-incr-exports": 76,
    "bald-args-spelling": 75,
    "bald-response-bytes": 74,
    "bald-macho-driver-ld64": 72,
    "bald-args-parser": 71,
    "bald-macho-dyld": 67,
    "bald-macho-incr-next": 50,
    "bald-macho-incr-state": 48,
}

# Avoid assigning half a minute to each of the shortest suites.
SHORT_CRATES = {
    "bald-aarch64-encoding",
    "bald-args-brackets",
    "bald-elf-error-policy",
    "bald-elf-incr-route",
    "bald-elf-replace-budget",
    "bald-elf-replace-copies",
    "bald-elf-replace-first",
    "bald-elf-replace-reloc-aarch64",
    "bald-elf-replace-reloc-riscv64",
    "bald-gc-edges",
    "bald-icf-partition",
    "bald-incremental-slots",
    "bald-input-cache-check",
    "bald-input-cache-format",
    "bald-input-facts",
    "bald-layout-bin-chunks",
    "bald-macho-incr-imports",
    "bald-macho-incr-live",
    "bald-macho-incr-slots",
    "bald-macho-incr-tables",
    "bald-macho-thunks",
    "bald-macho-unwind-write",
    "bald-output-apply-util",
    "bald-pe-directory-merge",
    "bald-pe-incr-place",
    "bald-pe-incr-weak-frontier",
    "bald-pe-range-thunks",
    "bald-pe-write-types",
    "bald-performance-policy",
    "bald-resolve-binding",
    "bald-wasm-memory-layout",
    "bald-wasm-select",
    "bald-x86-got-relax",
}


def shard_crates(crates: list[str], index: int, count: int) -> list[str]:
    if count == 1:
        return crates
    if index > len(crates):
        return []
    loads = [0] * min(count, len(crates))
    shards: list[list[str]] = [[] for _ in loads]

    def seconds(crate: str) -> int:
        if crate in SHARED_RUN or crate in SHORT_CRATES:
            return 8
        return LONG_CRATE_SECONDS.get(crate, 35)

    for crate in sorted(crates, key=seconds, reverse=True):
        lightest = min(range(len(loads)), key=loads.__getitem__)
        shards[lightest].append(crate)
        loads[lightest] += seconds(crate)
    return shards[index - 1]


# These short suites leave most of Kani's workers idle on their own.
# Keep heavy suites and crates with custom verifier flags isolated.
SHARED_RUN = {
    "bald-macho-chain-encoding",
    "bald-pe-image-relocations",
    "bald-riscv-encoding",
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
        lookup = harness in ("lookup::reordered_exports_resolve_to_original_definitions",
                             "lookup::colliding_exports_resolve_to_original_definitions")
        covers = 3 if lookup else 0
        if harness == "proofs::directory_recovers_each_byte":
            covers = 2
        if covers:
            # Automatic assertion reachability traces exceed 5 GiB on both
            # the eight-row lookup and the 4 KiB MSF image. Require every
            # explicit witness after the end-to-end checks.
            args.append("--no-assertion-reach-checks")
        bounds = []
        for loop, function in re.findall(r"^Loop (\S+):\n  [^\n]+ function ([^\n]+)$", report, re.MULTILINE):
            if harness == "input_admission_controls_the_stack_header_and_warning_origin":
                # Three files, with one section each.
                if function == "bald_elf_stack_policy::gnu" or "closure@bald_elf_stack_policy::gnu::" in function:
                    bounds.append(f"{loop}:4")
                elif "closure@bald_elf_stack_policy::contributes::" in function:
                    bounds.append(f"{loop}:2")
            elif harness in ("closure::grouped_and_conditional_drain_matches_transitive_closure",
                             "closure::one_group_scan_preserves_order_and_pending_frontier",
                             "closure::ordinary_drain_consumes_every_reachable_seed"):
                # One seed, at most one ordinary successor per section, two
                # conditional edges. Each drain visits at most three batches.
                if function == "expand_pre" or function.startswith("drain_pre::{closure"):
                    bounds.append(f"{loop}:2")
                elif function.startswith("drain_pre::go"):
                    # Batch iteration, splitting (>64), then the outer walk.
                    limit = {"0": 2, "1": 1, "2": 4}[loop.rsplit(".", 1)[1]]
                    bounds.append(f"{loop}:{limit}")
                elif function.startswith("bald_gc_unwind::expand_live_dependents") or "bald_gc_unwind::Fde" in function:
                    bounds.append(f"{loop}:3")
                elif function == "fde_fixpoint":
                    bounds.append(f"{loop}:4")
            elif lookup:
                # The string table needs up to 17 byte visits, but only the
                # null symbol precedes the buckets. Compare one byte per
                # name. At most four matches and five entries in a chain.
                if "closure@bald_dso_gnu_hash::Lookup<'_>::new::" in function or function == "memcmp":
                    bounds.append(f"{loop}:2")
                elif function.endswith("::find_hashed"):
                    bounds.append(f"{loop}:5")
                elif "GnuHash::<'_>::candidates::" in function or "GnuHash<'_>::candidates::" in function:
                    bounds.append(f"{loop}:6")
            elif harness.startswith("coff_address_requests_") or harness == "address_key_split_matches_the_standard_library":
                # Only bytewise operations on the option literals need a larger bound.
                byte_loops = ("memcmp", "core::slice::memchr::memchr_naive",
                              "core::slice::ascii::<impl [u8]>::eq_ignore_ascii_case_simple",
                              "core::num::<impl u64>::from_ascii_bytes_radix_impl", "bald_args_spelling::auto_radix_digits")
                if function in byte_loops or "::to_ascii_lowercase::" in function:
                    bounds.append(f"{loop}:24")
        if bounds:
            args.extend([*backend, "--cbmc-args", *cbmc_args, "--unwindset", ",".join(bounds)])
        if covers:
            result = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(result.stdout, end="", flush=True)
            if (f"{covers} of {covers} cover properties satisfied" not in result.stdout
                    or "Complete - 1 successfully verified harnesses, 0 failures, 1 total." not in result.stdout
                    or "out of memory" in result.stdout.lower()):
                print(f"kani: incomplete verification of {harness}", file=sys.stderr)
                return 1
        else:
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
        if crate == "bald-args-parse-macho":
            # Compiling dylib_versions alone needs more than 7 GiB.
            # Serialize test binaries before checking their harnesses in pairs.
            jobs = ["--jobs", "2", "--output-format=terse"] if args.parallel else []
            rc = subprocess.run([*command, *jobs], cwd=ROOT, env=dict(env, CARGO_BUILD_JOBS="1")).returncode
        elif crate == "bald-output-patch":
            # Use explicit arrays for the 202-byte field preview. Avoid
            # variable elimination over the possible overlapping reads.
            rc = subprocess.run([*command, *flags, "--solver", "minisat", "-Z", "unstable-options",
                                 "--cbmc-args", "--no-sat-preprocessor", "--arrays-uf-never"],
                                cwd=ROOT, env=env).returncode
        elif crate == "bald-pe-incr-suffix-order":
            # CBMC 6.11's array field splitting loses the moved span when
            # Vec::retain removes the first of two owners. Model whole arrays.
            rc = subprocess.run([*command, *flags, "-Z", "unstable-options", "--cbmc-args",
                                 "--no-array-field-sensitivity"], cwd=ROOT, env=env).returncode
        elif crate == "bald-args-pe-options":
            rc = verify_with_loop_bounds([*command, "-Z", "restrict-vtable", "--solver", "minisat"],
                                         dict(env, CARGO_BUILD_JOBS="1"), cbmc_args=("--object-bits", "12", "--arrays-uf-never"))
        elif crate == "bald-layout-dyn-gnu-order":
            rc = verify_with_loop_bounds([*command, "--solver", "minisat"], env, cbmc_args=("--arrays-uf-never",))
        elif crate == "bald-gc-mark":
            # Variable elimination dominates solving the activation scan.
            rc = verify_with_loop_bounds([*command, "--solver", "minisat"], env,
                                         cbmc_args=("--arrays-uf-never", "--no-sat-preprocessor"))
        elif crate in {"bald-elf-stack-policy", "bald-pdb-msf"}:
            rc = verify_with_loop_bounds(command, env)
        elif crate in bounded_checks:
            try:
                bounded_checks[crate](env)
                rc = 0
            except (ValueError, subprocess.CalledProcessError) as error:
                print(error, file=sys.stderr)
                rc = 1
        elif args.parallel and crate in {"bald-response", "bald-layout-bin-merge-scan", "bald-output-record-copy"}:
            # The response frame and tokenizer each use several GiB.
            # Merge decoder checks peak near 2.2 GiB and the record
            # queue harness alone needs more than 4 GiB.
            jobs = "1" if crate == "bald-response" else "2"
            rc = subprocess.run([*command, "--jobs", jobs, "--output-format=terse"], cwd=ROOT, env=env).returncode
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
        if github:
            for label in failed:
                print(f"::error::Kani verification failed for {label}")
        print(f"kani: {len(failed)} of {len(results)} verification runs failed", file=sys.stderr)
        return 1
    print(f"kani: all {len(selected)} crates verified")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
