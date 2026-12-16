#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Run every Kani harness in the workspace.

A crate is checked when a Rust file under its src/ or tests/ contains a
`#[kani::proof]`, so new harnesses are picked up without editing CI.
Stubbing is enabled because some harnesses replace production lookups.
With --parallel, Kani runs harnesses on its worker pool with terse output
and shares an invocation across selected small suites in the same shard.
Both modes enforce witness counts from kani-compositions.tsv and kani-covers.toml.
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
import tomllib
from pathlib import Path

from kani_coverage import COMPLETE, INCOMPLETE, REQUIRED, check_names, verify
from static_elf_verification import kani_environment, verify_loader_string_harnesses, verify_output_conflict_harnesses

KANI_VERSION = "0.68.0"
# The CodeView reader compares all eight bytes of ".debug$S". Keep
# the longer bound local to that comparison in both proofs and replays.
PE_PADDING_BOUNDS = ("-Z", "unstable-options", "--cbmc-args", "--unwindset", "memcmp.0:9")
# Variable elimination over overlapping reads and paired branch targets
# can exhaust memory. Use the same solver for proofs and fault replays.
MINISAT = ("--solver", "minisat", "-Z", "unstable-options", "--cbmc-args", "--no-sat-preprocessor")
EXPLICIT_ARRAYS = (*MINISAT, "--arrays-uf-never")
# Use the same MiniSat settings in both full proofs and fault replays.
MINISAT_CRATES = {
    "bald-aarch64-memtag", "bald-args-diagnostics", "bald-args-parse-a", "bald-args-parse-b", "bald-args-values",
    "bald-elf-incr-endbr", "bald-layout-merge-types", "bald-layout-veneer", "bald-pdb-type-index",
    "bald-resolve-extract-onepass", "bald-response", "bald-veneer-bins", "bald-wasm-tables", "bald-wasm-types",
}
ARRAY_CRATES = {"bald-output-patch", "bald-pe-range-thunks", "bald-relink-lazy-layout"}
ROOT = Path(__file__).resolve().parent.parent


# These estimates affect load balancing only. The planner checks that every
# requested suite and mutation is assigned exactly once, regardless of cost.
CRATE_SECONDS = tomllib.loads((ROOT / "scripts/kani-timings.toml").read_text())
MUTATION_SECONDS = CRATE_SECONDS.pop("mutations", {})
if not isinstance(MUTATION_SECONDS, dict) or not all(
    type(seconds) is int and seconds > 0
    for estimates in (CRATE_SECONDS, MUTATION_SECONDS) for seconds in estimates.values()
):
    raise ValueError("Kani timing estimates must be positive integer seconds")


def balanced_shards(groups, count):
    """Pack indivisible groups longest first. Return the longest load and each shard's names."""
    loads = [0] * min(count, len(groups))
    shards = [[] for _ in loads]
    for seconds, names in sorted(groups, key=lambda item: item[0], reverse=True):
        lightest = min(range(len(loads)), key=loads.__getitem__)
        shards[lightest].extend(names)
        loads[lightest] += seconds
    return max(loads, default=0), shards


def mutation_groups(cases):
    # One clean baseline plus one run per mutation of this harness.
    groups = {}
    for case in cases:
        groups.setdefault((case.proof, case.harness), []).append(case.name)
    return [(MUTATION_SECONDS.get(harness, 35) * (1 + len(names)), names)
            for (_, harness), names in groups.items()]


# These short suites leave most of Kani's workers idle on their own.
# Keep heavy suites and crates with custom verifier flags isolated.
SHARED_RUN = {
    "bald-aarch64-auth-relr", "bald-aarch64-encoding", "bald-aarch64-got-relax", "bald-args-brackets",
    "bald-args-output-mode", "bald-arm-a8", "bald-binary-write", "bald-bumpalloc-classes",
    "bald-codeview-reindex", "bald-elf-arm-pc", "bald-elf-error-policy", "bald-elf-incr-route",
    "bald-elf-loongarch", "bald-elf-replace-budget", "bald-elf-replace-first", "bald-elf-replace-reloc-aarch64",
    "bald-elf-replace-reloc-riscv64", "bald-gc-edges", "bald-icf-partition", "bald-icf-prefilter",
    "bald-incremental-slots", "bald-input-cache-check", "bald-input-cache-format",
    "bald-input-cache-merge-scan", "bald-input-dedup", "bald-input-facts", "bald-input-file-name",
    "bald-input-patch-compare", "bald-input-patch-relocs", "bald-input-rank", "bald-layout-bin-chunks",
    "bald-layout-relax-drift", "bald-lld-lto-options", "bald-llvm-lto-types", "bald-macho-chain-encoding",
    "bald-macho-incr-imports", "bald-macho-incr-live", "bald-macho-incr-slots", "bald-macho-stubs",
    "bald-macho-unwind-write", "bald-memory-advice", "bald-output-apply-util", "bald-pe-directory-merge",
    "bald-pe-gnu-reach", "bald-pe-incr-reserve", "bald-pe-incr-weak-frontier", "bald-pe-lto-support",
    "bald-pe-write-types", "bald-performance-policy", "bald-pool-topology", "bald-range-index",
    "bald-reloc-scan", "bald-resolve-binding", "bald-riscv-encoding", "bald-validate-bindings",
    "bald-validate-dispatch", "bald-validate-merge", "bald-validate-pool", "bald-validate-provider",
    "bald-validate-replacement", "bald-validate-slots", "bald-validate-startup", "bald-validate-tls-slots",
    "bald-veneer-ranges", "bald-wasm-data-order", "bald-wasm-select", "bald-x86-retpoline",
}


def minisat_options(crate):
    # Compare all 25 bytes of __indirect_function_table without
    # increasing the unwind limit of every table layout loop.
    if crate == "bald-wasm-types":
        return (*MINISAT, "--unwindset", "memcmp.0:26")
    return MINISAT


def crate_groups(crates):
    return [(CRATE_SECONDS.get(crate, 20), [crate]) for crate in crates]


def shard_crates(crates: list[str], index: int, count: int) -> list[str]:
    if count == 1:
        return crates
    _, shards = balanced_shards(crate_groups(crates), count)
    return shards[index - 1] if index <= len(shards) else []


def verification_groups(selected: list[str], parallel: bool) -> list[list[str]]:
    shared = [crate for crate in selected if crate in SHARED_RUN and crate not in REQUIRED]
    if not parallel or len(shared) < 2 or len(shared) != len(set(shared)):
        return [[crate] for crate in selected]
    groups = []
    batch = []
    for crate in selected:
        if crate not in shared:
            groups.append([crate])
            continue
        # Keep batches small even when a partial review assigns most of
        # the short suites to a single runner.
        if not batch or len(batch) == 4:
            batch = []
            groups.append(batch)
        batch.append(crate)
    return groups


def crates_with_proofs() -> list[str]:
    found = []
    for manifest in sorted((ROOT / "crates").glob("*/Cargo.toml")):
        crate = manifest.parent
        sources = [path for sub in ("src", "tests") for path in (crate / sub).rglob("*.rs")]
        if any("kani::proof" in path.read_text(errors="replace") for path in sources):
            found.append(crate.name)
    missing = REQUIRED.keys() - set(found)
    if missing:
        raise ValueError("no Kani proofs found in " + ", ".join(sorted(missing)))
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


LOOPS = re.compile(r"^Loop (\S+):\n  [^\n]+ function ([^\n]+)$", re.MULTILINE)


def harness_options(harness, report, cbmc_args):
    """Use the same compiler-specific loop bounds on clean and mutated code."""
    backend = ["-Z", "unstable-options"]
    if harness == "proofs::long::long_name_placement":
        return list(EXPLICIT_ARRAYS), 0
    # The placement and name proofs share the default array encoding
    # used in their mutation replays. Keep whole arrays for span edits.
    if cbmc_args == ("--no-array-field-sensitivity",) and harness not in {
        "final_placement::final_grown_placement_preserves_both_markers",
        "proofs::replacement_respects_whole_name_order",
        "proofs::short_name_recovers_every_suffix_byte",
    }:
        return [*backend, "--cbmc-args", *cbmc_args], 0
    args = []
    lookup = harness in ("lookup::reordered_exports_resolve_to_original_definitions",
                         "lookup::colliding_exports_resolve_to_original_definitions")
    covers = 0
    if lookup:
        covers = REQUIRED["bald-layout-dyn-gnu-order"][harness]
    elif harness == "proofs::directory_recovers_each_byte":
        covers = REQUIRED["bald-pdb-msf"]["directory_recovers_each_byte"]
    if covers:
        # Automatic assertion reachability traces exceed 5 GiB on both
        # the eight-row lookup and the 4 KiB MSF image. Require every
        # explicit witness after the end-to-end checks.
        args.append("--no-assertion-reach-checks")
    bounds = []
    for loop, function in LOOPS.findall(report):
        if harness == "input_admission_controls_the_stack_header_and_warning_origin":
            # Three files, with one section each.
            if function == "bald_elf_stack_policy::gnu" or "closure@bald_elf_stack_policy::gnu::" in function:
                bounds.append(f"{loop}:4")
            elif "closure@bald_elf_stack_policy::contributes::" in function:
                bounds.append(f"{loop}:2")
        elif harness in ("closure::grouped_and_conditional_drain_matches_transitive_closure",
                         "closure::one_group_scan_preserves_order_and_pending_frontier",
                         "closure::ordinary_drain_consumes_every_reachable_seed",
                         "closure::two_group_activation_matches_the_new_frontier",
                         "closure::two_groups_reach_the_same_least_closed_set"):
            # Up to four seeds, at most one ordinary successor per section,
            # two conditional edges. Each drain visits at most three batches.
            if function == "expand_pre" or function.startswith("drain_pre::{closure"):
                bounds.append(f"{loop}:2")
            elif function.startswith("drain_pre::go"):
                # Batch iteration, splitting (>64), then the outer walk.
                limit = {"0": 5, "1": 1, "2": 4}[loop.rsplit(".", 1)[1]]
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
    if bounds:
        args.extend([*backend, "--cbmc-args", *cbmc_args, "--unwindset", ",".join(bounds)])
    return args, covers


def harness_groups(reports, cbmc_args, parallel, expected):
    groups = {}
    for harness, report in reports:
        options, _ = harness_options(harness, report, cbmc_args)
        if not parallel:
            yield [harness], options
            continue
        # harness_options puts the compiler-specific loop list last.
        bounds = options.pop().split(",") if "--unwindset" in options else []
        # Only group exact witness checks with other exact witness checks.
        groups.setdefault((tuple(options), harness in expected), []).append((harness, report, bounds))

    for (options, _), group in groups.items():
        # Kani shares one CBMC argument list across the group. Two binaries
        # can have different IDs for the same loop. A shared list must give
        # every binary exactly its original bounds, including defaults.
        combined = {bound for _, _, bounds in group for bound in bounds}
        if combined and not all(same_bounds(report, bounds, combined) for _, report, bounds in group):
            for harness, _, bounds in group:
                yield [harness], [*options, ",".join(bounds)]
            continue
        args = [*options, ",".join(sorted(combined))] if combined else options
        yield [name for name, _, _ in group], args


def same_bounds(report, bounds, combined):
    loops = set(re.findall(r"^Loop (\S+):", report, re.MULTILINE))
    return {bound for bound in combined if bound.rsplit(":", 1)[0] in loops} == set(bounds)


def discover_loops(command, env, expected):
    # Discover the loop IDs for this compiler build. Unwinding assertions remain enabled.
    backend = ["-Z", "unstable-options"]
    listing = subprocess.run([*command, *backend, "--output-format", "old", "--cbmc-args", "--show-loops"],
                             cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if listing.returncode:
        print(listing.stdout, file=sys.stderr)
        return None
    parts = re.split(r"^Checking harness (.+?)\.\.\.$", listing.stdout, flags=re.MULTILINE)
    try:
        expected = check_names(parts[1::2], expected, COMPLETE.findall(listing.stdout))
        if failure := INCOMPLETE.search(listing.stdout):
            raise ValueError(f"incomplete loop discovery: {failure[0]}")
    except ValueError as error:
        print(listing.stdout, file=sys.stderr)
        print(f"kani: cannot determine loop bounds: {error}", file=sys.stderr)
        return None
    return dict(zip(parts[1::2], parts[2::2], strict=True)), expected


def verify_pe_options(command, env, expected, parallel):
    # Only the standard-library splitter needs a short outer loop and a
    # longer byte search. Discover its compiler-specific loop ID alone.
    splitter = "address_key_split_matches_the_standard_library"
    found = discover_loops([*command, "--exact", "--harness", splitter], env, {})
    if not found:
        return 1
    reports, _ = found
    if reports.keys() != {splitter}:
        print(f"kani: expected only {splitter} in loop discovery, saw {list(reports)}", file=sys.stderr)
        return 1
    # memcmp is shared across binaries. Use the largest harness bound
    # (MinGW versions) so no comparison loses iterations in the shared run.
    bounds = ["memcmp.0:32"]
    for loop, function in LOOPS.findall(reports[splitter]):
        if function == "core::slice::memchr::memchr_naive":
            bounds.append(f"{loop}:24")
    jobs = ["--jobs", "4", "--output-format=terse"] if parallel else []
    return verify([*command, *jobs, "-Z", "unstable-options", "--cbmc-args", "--object-bits", "12",
                   "--arrays-uf-never", "--unwindset", ",".join(bounds)], ROOT, env, expected)


def verify_with_loop_bounds(command: list[str], env: dict[str, str], *, expected, cbmc_args=(), parallel=False,
                            workers=2) -> int:
    found = discover_loops(command, env, expected)
    if not found:
        return 1
    reports, expected = found
    for harnesses, options in harness_groups(reports.items(), cbmc_args, parallel, expected):
        required = {name: expected[name] for name in harnesses if name in expected}
        args = [*command, "--exact"]
        if parallel and (not required or len(harnesses) > 1):
            args.extend(["--jobs", str(workers), "--output-format=terse"])
        for harness in harnesses:
            args.extend(["--harness", harness])
        args.extend(options)
        if parallel and not required:
            result = subprocess.run(args, cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(result.stdout, end="", flush=True)
            count = str(len(harnesses))
            if COMPLETE.findall(result.stdout) != [(count, count)] or INCOMPLETE.search(result.stdout):
                print(f"kani: incomplete verification of {', '.join(harnesses)}", file=sys.stderr)
                return 1
            status = result.returncode
        else:
            status = verify(args, ROOT, env, required)
        if status:
            return status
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
        # Loop discovery needs the old output format, which --jobs cannot share.
        command = ["cargo", "kani", "--tests", "-Z", "stubbing"]
        for package in group:
            command.extend(["-p", package])
        crate = group[0] if len(group) == 1 else None
        if crate in {"bald-elf-relr", "bald-elf-replace-relr", "bald-output-dyn-relocs"}:
            command.extend(["-Z", "loop-contracts"])
        expected = REQUIRED.get(crate, {})
        if crate == "bald-args-parse-macho":
            # Without backtrace symbolization the parser tests fit in two
            # compiler processes, followed by three verifier workers.
            jobs = ["--jobs", "3", "--output-format=terse"] if args.parallel else []
            build_env = dict(env, CARGO_BUILD_JOBS="2" if args.parallel else "1")
            rc = verify([*command, *jobs], ROOT, build_env, expected)
        elif crate in {"bald-elf-replace-relr", "bald-output-dyn-relocs"}:
            # The loop contract's shadow memory scales with the number
            # of object identifiers. CBMC checks exhaustion separately.
            # Bound both suites even on hosts with more than four CPUs.
            jobs = ["--jobs", "4", "--output-format=terse"] if args.parallel else []
            rc = verify([*command, *jobs, "-Z", "unstable-options", "--cbmc-args",
                         "--object-bits", "11"], ROOT, env, expected)
        elif crate in MINISAT_CRATES:
            # Keep the response frame proofs at two workers. Each can
            # use several GiB and response mutations still run alone.
            workers = {
                "bald-args-diagnostics": "4", "bald-args-parse-a": "4",
                "bald-args-parse-b": "3", "bald-pdb-type-index": "3",
            }.get(crate, "2")
            jobs = ["--jobs", workers, "--output-format=terse"] if args.parallel else []
            rc = verify([*command, *jobs, *minisat_options(crate)], ROOT, env, expected)
        elif crate in ARRAY_CRATES:
            rc = verify([*command, *flags, *EXPLICIT_ARRAYS], ROOT, env, expected)
        elif crate == "bald-pe-driver-lld-options":
            rc = verify([*command, *flags, *PE_PADDING_BOUNDS], ROOT, env, expected)
        elif crate == "bald-pe-incr-suffix-order":
            # CBMC 6.11 loses the moved span when Vec::retain removes
            # the first of two owners with array field splitting.
            rc = verify_with_loop_bounds(command, env, expected=expected, parallel=args.parallel,
                                         workers=3, cbmc_args=("--no-array-field-sensitivity",))
        elif crate == "bald-args-pe-options":
            rc = verify_pe_options([*command, "-Z", "restrict-vtable", "--solver", "minisat"],
                                   dict(env, CARGO_BUILD_JOBS="4" if args.parallel else "1"), expected, args.parallel)
        elif crate == "bald-layout-dyn-gnu-order":
            # The two lookup proofs spend more time eliminating variables
            # than solving. The remaining seven use the default encoding.
            rc = verify_with_loop_bounds([*command, "--solver", "minisat"], env, expected=expected, parallel=args.parallel,
                                         workers=4, cbmc_args=("--arrays-uf-never", "--no-sat-preprocessor"))
        elif crate == "bald-gc-mark":
            # Variable elimination dominates solving the activation scan.
            # Four concurrent proofs peaked above 11 GiB locally.
            rc = verify_with_loop_bounds([*command, "--solver", "minisat"], env, expected=expected, parallel=args.parallel,
                                         workers=3, cbmc_args=("--arrays-uf-never", "--no-sat-preprocessor"))
        elif crate == "bald-pdb-msf":
            rc = verify_with_loop_bounds(command, env, expected=expected, parallel=args.parallel)
        elif crate == "bald-elf-stack-policy":
            rc = verify_with_loop_bounds(command, env, expected=expected)
        elif crate in bounded_checks:
            try:
                if expected:
                    raise ValueError(f"{crate} has its own named-witness checks in static_elf_verification.py")
                bounded_checks[crate](env, parallel=args.parallel)
                rc = 0
            except (ValueError, subprocess.CalledProcessError) as error:
                print(error, file=sys.stderr)
                rc = 1
        elif args.parallel and crate in {
            "bald-layout-bin-merge-scan", "bald-output-record-copy", "bald-validate-history",
        }:
            # Merge decoder checks peak near 2.2 GiB and the record
            # queue harness alone needs more than 4 GiB. Keep the eight
            # history checks in pairs to bound concurrent solver memory.
            rc = verify([*command, "--jobs", "2", "--output-format=terse"], ROOT, env, expected)
        else:
            rc = verify([*command, *flags], ROOT, env, expected)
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
