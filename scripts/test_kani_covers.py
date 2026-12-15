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


def complete(n):
    return f"Complete - {n} successfully verified harnesses, 0 failures, {n} total.\n"


def start(name):
    return f"Checking harness {name}...\n"


def result(n):
    covers = f" ** {n} of {n} cover properties satisfied\n" if n else ""
    return f"\nVERIFICATION RESULT:\n ** 0 of 150 failed (6 unreachable)\n\n{covers}\nVERIFICATION:- SUCCESSFUL\n"


class RequiredCovers(unittest.TestCase):
    def test_suffix_placement_keeps_array_flags_local_to_older_proofs(self):
        placement = "final_placement::final_grown_placement_preserves_both_markers"
        long_name = "proofs::long::long_name_placement"
        removal = "proofs::after_removal_fits_agrees_with_every_retained_contribution"
        flags = ("--no-array-field-sensitivity",)
        for parallel in (False, True):
            reports = [(placement, ""), (removal, ""), (long_name, "")]
            groups = list(kani.harness_groups(reports, flags, parallel, {placement: 4, long_name: 3}))
            self.assertEqual(len(groups), 3)
            by_name = {tuple(names): (list(args), covers) for names, args, covers in groups}
            self.assertEqual(by_name[(placement,)], ([], 4))
            self.assertEqual(by_name[(long_name,)], (list(kani.EXPLICIT_ARRAYS), 3))
            self.assertEqual(by_name[(removal,)], (["-Z", "unstable-options", "--cbmc-args", *flags], 0))

    def test_memory_heavy_proofs_and_mutations_use_the_same_solver(self):
        replay = runpy.run_path(str(Path(__file__).with_name("kani-mutations.py")))
        cases = replay["catalog"](kani.ROOT)
        for name in ("X121", "X196", "X213", "DRV3", "ELF5", "PUB2.publish", "X19", "RES5.plan", "WAS2"):
            case = cases[name]
            crate = case.proof.parts[1]
            with patch.object(sys, "argv", ["kani.py", "--parallel", crate]), \
                    patch.object(kani, "crates_with_proofs", return_value=[crate]), \
                    patch.object(kani, "installed_version", return_value=kani.KANI_VERSION), \
                    patch.object(kani, "verify", return_value=0) as proof, redirect_stdout(StringIO()):
                self.assertEqual(kani.main(), 0)
            with patch("subprocess.run") as mutation:
                replay["verify"](kani.ROOT, {}, ["cargo", "kani"], case)
            for command in (proof.call_args.args[0], mutation.call_args.args[0]):
                self.assertEqual(command[command.index("--solver"):], list(kani.MINISAT))
            command = proof.call_args.args[0]
            self.assertEqual(command[command.index("--jobs") + 1], {"DRV3": "1", "X121": "4"}.get(name, "2"))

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
