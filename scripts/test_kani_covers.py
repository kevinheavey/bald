"""Regression tests for the pinned Kani report formats. No Rust toolchain needed."""

from contextlib import redirect_stderr, redirect_stdout
from dataclasses import replace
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

    def test_groups_keep_witness_checks_separate(self):
        groups = list(kani.harness_groups(["a", "b", "c"], True, {"a": 1, "c": 2}))
        self.assertEqual([names for names, _ in groups], [["a", "c"], ["b"]])

    def test_parallel_flag_reaches_separate_harnesses(self):
        crate = "bald-pdb-msf"
        for flags in ([], ["--parallel"]):
            with patch.object(sys, "argv", ["kani.py", *flags, crate]), \
                    patch.object(kani, "crates_with_proofs", return_value=[crate]), \
                    patch.object(kani, "installed_version", return_value=kani.KANI_VERSION), \
                    patch("kani.verify_each", return_value=0) as each, redirect_stdout(StringIO()):
                self.assertEqual(kani.main(), 0)
            self.assertIn(crate, each.call_args.args[0])
            self.assertEqual(each.call_args.kwargs["parallel"], bool(flags))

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

    def test_large_parsers_keep_minisat_in_both_modes(self):
        crate = "bald-args-parse-a"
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
        crate = "bald-args-parse-b"
        case = next(iter(replay["catalog"](kani.ROOT).values()))
        case = replace(case, proof=Path("crates") / crate / "tests/proof.rs")
        with patch.object(sys, "argv", ["kani.py", "--parallel", crate]), \
                patch.object(kani, "crates_with_proofs", return_value=[crate]), \
                patch.object(kani, "installed_version", return_value=kani.KANI_VERSION), \
                patch.object(kani, "verify", return_value=0) as proof, redirect_stdout(StringIO()):
            self.assertEqual(kani.main(), 0)
        with patch("subprocess.run") as mutation:
            replay["verify"](kani.ROOT, {}, ["cargo", "kani"], case)
        options = list(kani.MINISAT)
        for command in (proof.call_args.args[0], mutation.call_args.args[0]):
            self.assertEqual(command[command.index("--solver"):], options)
        command = proof.call_args.args[0]
        self.assertEqual(command[command.index("--jobs") + 1], "3")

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
                self.assertRaisesRegex(ValueError, "bald-output-patch"):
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
                status = kani.verify_each(["cargo", "kani"], {}, expected={"a": 2})
                self.assertEqual(invoke.call_count, 1)
                self.assertNotEqual(status, 0)

    def test_separate_runs_keep_cover_requirements_and_reachability_flags(self):
        expected = REQUIRED["bald-pdb-msf"]
        qualified = {"proofs::" + key: count for key, count in expected.items()}
        listing = "".join(start(name) for name in qualified) + complete(len(qualified))
        with patch("subprocess.run", return_value=SimpleNamespace(returncode=0, stdout=listing)), \
                patch("kani.verify", return_value=0) as checked:
            self.assertEqual(kani.verify_each(["cargo", "kani"], {}, expected=expected), 0)
        self.assertEqual(checked.call_count, len(expected))
        for name, call in zip(qualified, checked.call_args_list, strict=True):
            self.assertIn(name, call.args[0])
            self.assertEqual(call.args[3], {name: qualified[name]})
            large = name == "proofs::directory_recovers_each_byte"
            self.assertEqual("--no-assertion-reach-checks" in call.args[0], large)


if __name__ == "__main__":
    unittest.main()
