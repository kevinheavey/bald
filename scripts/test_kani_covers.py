"""Regression tests for the pinned Kani report formats. No Rust toolchain needed."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import kani
from kani_coverage import REQUIRED, check_report, verify
from static_elf_verification import check_named_covers


def complete(n):
    return f"Complete - {n} successfully verified harnesses, 0 failures, {n} total.\n"


def start(name):
    return f"Checking harness {name}...\n"


def result(n):
    covers = f" ** {n} of {n} cover properties satisfied\n" if n else ""
    return f"\nVERIFICATION RESULT:\n ** 0 of 150 failed (6 unreachable)\n\n{covers}\nVERIFICATION:- SUCCESSFUL\n"


class RequiredCovers(unittest.TestCase):
    def test_parallel_export_requires_each_named_witness_and_complete_results(self):
        summary = dict(status="completed", total_harnesses=2, executed=2, successful=2, failed=0)
        results = [dict(harness_id=name, status="Success", checks=[
            dict(category="cover", status="Satisfied", description=f"cover condition: {name}")
        ]) for name in ("left", "right")]
        report = {"verification_results": {"summary": summary, "results": results}}
        covers = ("left", "right")
        check_named_covers(report, 2, covers)
        for change in ({"status": "Unsatisfiable"}, {"category": "assertion"}, {"description": "left"}):
            with self.subTest(change=change), patch.dict(results[1]["checks"][0], change), \
                    self.assertRaisesRegex(ValueError, "right"):
                check_named_covers(report, 2, covers)
        for target, change in ((summary, {"executed": 1}), (results[1], {"harness_id": "left"}),
                               (results[1], {"status": "Failure"}), (results[1], {"checks": []})):
            with patch.dict(target, change), self.assertRaisesRegex(ValueError, "incomplete"):
                check_named_covers(report, 2, covers)

    def test_suffix_placement_shares_default_array_flags_with_names(self):
        placement = "final_placement::final_grown_placement_preserves_both_markers"
        long_name = "proofs::long::long_name_placement"
        removal = "proofs::after_removal_fits_agrees_with_every_retained_contribution"
        flags = ("--no-array-field-sensitivity",)
        for parallel in (False, True):
            shared = [placement, "proofs::replacement_respects_whole_name_order",
                      "proofs::short_name_recovers_every_suffix_byte"]
            reports = [(name, "") for name in [*shared, removal, long_name]]
            expected = dict(zip([*shared, long_name], [6, 5, 4, 3], strict=True))
            groups = list(kani.harness_groups(reports, flags, parallel, expected))
            self.assertEqual(len(groups), 3 if parallel else 5)
            by_name = {tuple(names): list(args) for names, args in groups}
            for group in [tuple(shared)] if parallel else [(name,) for name in shared]:
                self.assertEqual(by_name[group], [])
            self.assertEqual(by_name[(long_name,)], list(kani.EXPLICIT_ARRAYS))
            self.assertEqual(by_name[(removal,)], ["-Z", "unstable-options", "--cbmc-args", *flags])

    def test_loop_groups_keep_default_bounds_and_witness_checks_separate(self):
        first, second = list(REQUIRED["bald-layout-dyn-gnu-order"])
        reports = [(first, "Loop a.0:\n  file lib.rs function memcmp\nLoop b.0:\n  file lib.rs function other\n"),
                   (second, "Loop b.0:\n  file lib.rs function memcmp\n")]
        groups = list(kani.harness_groups(reports, (), True, {first: 3, second: 3}))
        self.assertEqual([(names, args[-1]) for names, args in groups], [([first], "a.0:2"), ([second], "b.0:2")])
        groups = list(kani.harness_groups([("a", ""), ("b", ""), ("c", "")], (), True, {"a": 1, "c": 2}))
        self.assertEqual([names for names, _ in groups], [["a", "c"], ["b"]])

    def test_parallel_loop_checks_keep_each_qualified_witness_count(self):
        expected = {"one_group_scan_preserves_order_and_pending_frontier": 2,
                    "grouped_and_conditional_drain_matches_transitive_closure": 6,
                    "ordinary_drain_consumes_every_reachable_seed": 3}
        qualified = {"closure::" + name: count for name, count in expected.items()}
        listing = "".join(start(name) + f"Loop batch.{i}:\n  file lib.rs function drain_pre::go\n"
                          for i, name in enumerate(qualified)) + complete(3)
        with patch("subprocess.run", return_value=SimpleNamespace(returncode=0, stdout=listing)), \
                patch("kani.verify", return_value=1) as checked:
            status = kani.verify_with_loop_bounds(["cargo", "kani"], {}, expected=expected, parallel=True, workers=3)
        self.assertNotEqual(status, 0)
        checked.assert_called_once()
        args, _, _, required = checked.call_args.args
        self.assertEqual(required, qualified)
        self.assertIn("--exact", args)
        self.assertEqual(args[args.index("--jobs") + 1], "3")
        self.assertEqual([args[i + 1] for i, flag in enumerate(args) if flag == "--harness"], list(qualified))
        self.assertEqual(args[-1], "batch.0:5,batch.1:1,batch.2:4")

    def test_parallel_flag_reaches_loop_discovery_suites(self):
        workers = {"bald-gc-mark": 3, "bald-layout-dyn-gnu-order": 4,
                   "bald-pdb-msf": 2, "bald-pe-incr-suffix-order": 3}
        crates = list(workers)
        for flags in ([], ["--parallel"]):
            with patch.object(sys, "argv", ["kani.py", *flags, *crates]), \
                    patch.object(kani, "crates_with_proofs", return_value=crates), \
                    patch.object(kani, "installed_version", return_value=kani.KANI_VERSION), \
                    patch("kani.verify_with_loop_bounds", return_value=0) as verify_loops, redirect_stdout(StringIO()):
                self.assertEqual(kani.main(), 0)
            self.assertEqual(verify_loops.call_count, len(crates))
            for crate, call in zip(crates, verify_loops.call_args_list, strict=True):
                self.assertIn(crate, call.args[0])
                self.assertEqual(call.kwargs.get("parallel", False), bool(flags))
                self.assertEqual(call.kwargs.get("workers", 2), workers[crate])
                if crate == "bald-layout-dyn-gnu-order":
                    self.assertEqual(call.kwargs["cbmc_args"], ("--arrays-uf-never", "--no-sat-preprocessor"))

    def test_relocation_workers_keep_loop_contracts_and_object_limits(self):
        for crate in ("bald-output-dyn-relocs", "bald-elf-replace-relr"):
            for flags in ([], ["--parallel"]):
                with patch.object(sys, "argv", ["kani.py", *flags, crate]), \
                        patch.object(kani, "crates_with_proofs", return_value=[crate]), \
                        patch.object(kani, "installed_version", return_value=kani.KANI_VERSION), \
                        patch.object(kani, "verify", return_value=0) as proof, redirect_stdout(StringIO()):
                    self.assertEqual(kani.main(), 0)
                command, _, _, expected = proof.call_args.args
                self.assertIn("loop-contracts", command)
                self.assertEqual(command[-2:], ["--object-bits", "11"])
                self.assertEqual(expected, REQUIRED[crate])
                if flags:
                    self.assertEqual(command[command.index("--jobs") + 1], "4")
                else:
                    self.assertNotIn("--jobs", command)

    def test_pe_discovers_only_the_splitter_then_verifies_the_entire_suite(self):
        crate = "bald-args-pe-options"
        splitter = "address_key_split_matches_the_standard_library"
        report = start(splitter) + "Loop byte.0:\n  file lib.rs function core::slice::memchr::memchr_naive\n" + complete(1)
        for flags in ([], ["--parallel"]):
            with patch.object(sys, "argv", ["kani.py", *flags, crate]), \
                    patch.object(kani, "crates_with_proofs", return_value=[crate]), \
                    patch.object(kani, "installed_version", return_value=kani.KANI_VERSION), \
                    patch("subprocess.run", return_value=SimpleNamespace(returncode=0, stdout=report)) as listing, \
                    patch.object(kani, "verify", return_value=0) as proof, redirect_stdout(StringIO()):
                self.assertEqual(kani.main(), 0)
            listing.assert_called_once()
            probe = listing.call_args.args[0]
            self.assertIn("--exact", probe)
            self.assertEqual(probe[probe.index("--harness") + 1], splitter)
            proof.assert_called_once()
            command, _, env, expected = proof.call_args.args
            self.assertNotIn("--harness", command)
            self.assertNotIn("--exact", command)
            self.assertEqual(command[-2:], ["--unwindset", "memcmp.0:32,byte.0:24"])
            self.assertEqual(sum(expected.values()), 5)
            self.assertEqual(env["CARGO_BUILD_JOBS"], "4" if flags else "1")
            if flags:
                self.assertEqual(command[command.index("--jobs") + 1], "4")
            else:
                self.assertNotIn("--jobs", command)

    def test_pe_incomplete_splitter_listing_stops_verification(self):
        name = "address_key_split_matches_the_standard_library"
        for report in (start("other") + complete(1), start(name), start(name) + "out of memory\n" + complete(1)):
            with patch("subprocess.run", return_value=SimpleNamespace(returncode=0, stdout=report)), \
                    patch.object(kani, "verify") as proof, redirect_stderr(StringIO()):
                self.assertNotEqual(kani.verify_pe_options(["cargo", "kani"], {}, {}, True), 0)
                proof.assert_not_called()

    def test_macho_parser_caps_compilation_and_verification_separately(self):
        crate = "bald-args-parse-macho"
        for flags in ([], ["--parallel"]):
            with patch.object(sys, "argv", ["kani.py", *flags, crate]), \
                    patch.object(kani, "crates_with_proofs", return_value=[crate]), \
                    patch.object(kani, "installed_version", return_value=kani.KANI_VERSION), \
                    patch.object(kani, "verify", return_value=0) as proof, redirect_stdout(StringIO()):
                self.assertEqual(kani.main(), 0)
            command, _, env, _ = proof.call_args.args
            self.assertEqual(env["CARGO_BUILD_JOBS"], "2" if flags else "1")
            if flags:
                self.assertEqual(command[command.index("--jobs") + 1], "3")
            else:
                self.assertNotIn("--jobs", command)

    def test_named_elf_checks_bound_compiler_and_verifier_workers(self):
        for parallel in (False, True):
            for suite in (kani.verify_loader_string_harnesses, kani.verify_output_conflict_harnesses):
                env = {"CARGO_BUILD_JOBS": "8"}
                with patch("static_elf_verification.verify_policy_harnesses") as verify_policy:
                    suite(env, parallel=parallel)
                options = verify_policy.call_args.kwargs
                self.assertEqual(options["env"]["CARGO_BUILD_JOBS"], "2" if parallel else "1")
                self.assertEqual(options["jobs"], 4 if parallel else None)
                self.assertEqual(env["CARGO_BUILD_JOBS"], "8")

    def test_diagnostics_keep_minisat_in_both_modes(self):
        crate = "bald-args-diagnostics"
        for flags in ([], ["--parallel"]):
            with patch.object(sys, "argv", ["kani.py", *flags, crate]), \
                    patch.object(kani, "crates_with_proofs", return_value=[crate]), \
                    patch.object(kani, "installed_version", return_value=kani.KANI_VERSION), \
                    patch.object(kani, "verify", return_value=0) as proof, redirect_stdout(StringIO()):
                self.assertEqual(kani.main(), 0)
            command = proof.call_args.args[0]
            self.assertEqual(command[command.index("--solver"):], list(kani.MINISAT))
            if flags:
                self.assertEqual(command[command.index("--jobs") + 1], "4")
            else:
                self.assertNotIn("--jobs", command)

    def test_memory_heavy_proofs_and_mutations_use_the_same_solver(self):
        replay = runpy.run_path(str(Path(__file__).with_name("kani-mutations.py")))
        cases = replay["catalog"](kani.ROOT)
        for name in ("X121", "X196", "X213", "DRV3", "ELF5", "PUB2.publish", "X19", "RES5.plan", "WAS2",
                     "INIT14.compact", "INIT27", "MEM5"):
            case = cases[name]
            crate = case.proof.parts[1]
            with patch.object(sys, "argv", ["kani.py", "--parallel", crate]), \
                    patch.object(kani, "crates_with_proofs", return_value=[crate]), \
                    patch.object(kani, "installed_version", return_value=kani.KANI_VERSION), \
                    patch.object(kani, "verify", return_value=0) as proof, redirect_stdout(StringIO()):
                self.assertEqual(kani.main(), 0)
            with patch("subprocess.run") as mutation:
                replay["verify"](kani.ROOT, {}, ["cargo", "kani"], case)
            options = list(kani.MINISAT)
            if name == "X196":
                options.extend(["--unwindset", "memcmp.0:26"])
            for command in (proof.call_args.args[0], mutation.call_args.args[0]):
                self.assertEqual(command[command.index("--solver"):], options)
            command = proof.call_args.args[0]
            workers = {"X121": "4", "X213": "3", "MEM5": "3"}
            self.assertEqual(command[command.index("--jobs") + 1], workers.get(name, "2"))

    def test_every_composition_uses_its_mutation_baseline(self):
        mutations = runpy.run_path(str(Path(__file__).with_name("kani-mutations.py")))
        for case in mutations["catalog"](kani.ROOT).values():
            if case.name.startswith("X"):
                with self.subTest(case=case.name):
                    self.assertEqual(REQUIRED[case.proof.parts[1]][case.harness], case.covers)

    def test_catalog_names_must_resolve_uniquely(self):
        first = start("a::case") + result(1)
        check_report((first + complete(1)).splitlines(), {"case": 1})
        with self.assertRaisesRegex(ValueError, "exactly one"):
            check_report((first + start("b::case") + result(1) + complete(2)).splitlines(), {"case": 1})
        with self.assertRaisesRegex(ValueError, "exactly one"):
            check_report((first + complete(1)).splitlines(), {"b::case": 1})

    def test_deleted_crate_cannot_disappear_from_selection(self):
        with TemporaryDirectory() as root, patch.object(kani, "ROOT", Path(root)), \
                self.assertRaisesRegex(ValueError, "bald-output-dyn-relocs"):
            kani.crates_with_proofs()

    def test_required_suite_runs_separately_from_shared_workers(self):
        selected = ["pkg1", "pkg2", "pkg3"]
        with patch.object(kani, "SHARED_RUN", set(selected)), patch.dict(REQUIRED, {"pkg2": {"a": 1}}):
            self.assertEqual(kani.verification_groups(selected, True), [["pkg1", "pkg3"], ["pkg2"]])
            self.assertEqual(kani.verification_groups(selected, False), [["pkg1"], ["pkg2"], ["pkg3"]])

    def test_batching_does_not_drop_package_specific_flags(self):
        # Run eligible packages individually to catch overrides bypassed
        # when the runner handles a multi-package group.
        selected = sorted(kani.SHARED_RUN - REQUIRED.keys())
        with patch.object(sys, "argv", ["kani.py", "--parallel", *selected]), \
                patch.object(kani, "SHARED_RUN", set()), \
                patch.object(kani, "installed_version", return_value=kani.KANI_VERSION), \
                patch.object(kani, "verify", return_value=0) as verify_one, redirect_stdout(StringIO()):
            self.assertEqual(kani.main(), 0)
        self.assertEqual(verify_one.call_count, len(selected))
        for crate, call in zip(selected, verify_one.call_args_list, strict=True):
            self.assertEqual(call.args[0], ["cargo", "kani", "--tests", "-Z", "stubbing", "-p", crate,
                                           "--jobs", "--output-format=terse"])

    def test_short_suites_share_bounded_batches_in_selection_order(self):
        selected = [f"pkg{i}" for i in range(10)]
        with patch.object(kani, "SHARED_RUN", set(selected)):
            self.assertEqual(kani.verification_groups(selected, True),
                             [selected[:4], selected[4:8], selected[8:]])
            repeated = selected + selected[:1]
            self.assertEqual(kani.verification_groups(repeated, True), [[name] for name in repeated])

    def test_workers_finish_out_of_order_then_reuse_thread(self):
        log = ("Thread 2: " + start("a") + "Thread 1: " + start("b")
               + "Thread 1: " + result(3) + "Thread 1: " + start("c")
               + "Thread 2: " + result(2) + "Thread 1: " + result(0) + complete(3))
        check_report(log.splitlines(), {"a": 2, "b": 3, "c": 0})
        # Same totals with proofs swapped must fail.
        with self.assertRaisesRegex(ValueError, "a: expected"):
            check_report(log.splitlines(), {"a": 3, "b": 2, "c": 0})

    def test_only_ordinary_groups_may_have_extra_proofs(self):
        log = (start("required") + result(2) + start("other") + result(1) + complete(2)).splitlines()
        check_report(log, {"required": 2})
        with self.assertRaisesRegex(ValueError, "unexpected harnesses"):
            check_report(log, {"required": 2}, exact=True)

    def test_require_every_witness_and_a_complete_proof(self):
        full = start("a") + result(2) + complete(1)
        check_report(full.splitlines(), {"a": 2})
        for log in (
            full.replace("2 of 2", "1 of 2"),
            full.replace("2 of 2", "12 of 2"),
            full.replace("2 of 2", "3 of 3"),
            full.replace("0 of 150", "0 of 0"),
            full.replace("0 of 150", "1 of 150"),
            full.replace("SUCCESSFUL", "FAILED"),
            full.replace("harness a", "harness b"),
            full.replace("1 total", "2 total"),
            full.replace(complete(1), ""),
            "Out of memory\n" + full,
            "CBMC failed with status 6\n" + full,
            full + "SIGKILL\n",
            start("a") + result(0) + complete(1),
            start("a") + result(2) + start("a") + result(2) + complete(2),
        ):
            with self.subTest(log=log), self.assertRaises(ValueError):
                check_report(log.splitlines(), {"a": 2})

    def test_keep_nonzero_exit_status_despite_success_report(self):
        full = start("a") + result(1) + complete(1)
        with redirect_stdout(StringIO()):
            status = verify([sys.executable, "-c", f"print({full!r}); raise SystemExit(9)"], kani.ROOT, os.environ, {"a": 1})
        self.assertEqual(status, 9)

    def test_incomplete_listing_never_falls_back_to_unchecked_run(self):
        for log in ("", start("a"), start("a") + complete(2), start("b") + complete(1),
                    "Out of memory\n" + start("a") + complete(1)):
            listing = SimpleNamespace(returncode=0, stdout=log)
            with self.subTest(log=log), patch("subprocess.run", return_value=listing) as invoke, \
                    redirect_stderr(StringIO()):
                status = kani.verify_with_loop_bounds(["cargo", "kani"], {}, expected={"a": 2})
                self.assertEqual(invoke.call_count, 1)
                self.assertNotEqual(status, 0)

    def test_loop_runs_keep_cover_requirements_and_reachability_flags(self):
        for package in ("bald-pdb-msf", "bald-layout-dyn-gnu-order", "bald-gc-mark"):
            expected = REQUIRED[package]
            loops = ""
            if package == "bald-gc-mark":
                loops = "".join(f"Loop batch.{i}:\n  file lib.rs function drain_pre::go\n" for i in range(3))
            prefix = {"bald-pdb-msf": "proofs::", "bald-gc-mark": "closure::"}.get(package, "")
            qualified = {prefix + key: count for key, count in expected.items()}
            listing = "".join(start(name) + loops for name in qualified) + complete(len(qualified))
            with self.subTest(package=package), patch("subprocess.run", return_value=SimpleNamespace(
                    returncode=0, stdout=listing)), patch("kani.verify", return_value=0) as checked:
                self.assertEqual(kani.verify_with_loop_bounds(["cargo", "kani"], {}, expected=expected), 0)
                self.assertEqual(checked.call_count, len(expected))
                for name, call in zip(qualified, checked.call_args_list, strict=True):
                    self.assertIn(name, call.args[0])
                    self.assertEqual(call.args[3], {name: qualified[name]})
                    if loops:
                        self.assertIn("batch.0:5,batch.1:1,batch.2:4", call.args[0])
                    large = name == "proofs::directory_recovers_each_byte" or name.startswith("lookup::")
                    self.assertEqual("--no-assertion-reach-checks" in call.args[0], large)


if __name__ == "__main__":
    unittest.main()
