"""Regression tests for Kani CI selection and required coverage. No Rust toolchain needed."""

from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path
import runpy
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from kani import CRATE_SECONDS, MUTATION_SECONDS, verify_with_loop_bounds


selector = runpy.run_path(str(Path(__file__).with_name("kani-changes.py")))


class Selection(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        (self.root / "Cargo.toml").write_text("""
            [workspace]
            members = ["crates/*"]
            [workspace.dependencies]
            shared = { package = "base", path = "crates/base" }
        """)
        self.crate("base")
        self.crate("via", "[build-dependencies]\nshared.workspace = true")
        self.crate("client", """
            [target.'cfg(unix)'.dependencies]
            alias = { path = "../via", package = "via" }
        """)
        self.crate("dev", "[dev-dependencies]\nshared.workspace = true")
        self.crate("other", '[dependencies]\ndev = { path = "../dev" }')
        self.crate("outside")
        self.suites = ["dev", "client", "other", "outside"]
        self.cases = {
            "X1": self.case("X1", "client", "client"),
            "X1.width": self.case("X1.width", "base", "outside"),
            "Y2": self.case("Y2", "other", "other"),
        }

    def crate(self, name, extra=""):
        path = self.root / "crates" / name
        path.mkdir(parents=True)
        (path / "Cargo.toml").write_text(f'[package]\nname = "{name}"\nversion = "1.0.0"\n{extra}')

    def case(self, name, source, proof):
        return SimpleNamespace(name=name, harness=proof, source=Path("crates", source, "src/lib.rs"),
                               proof=Path("crates", proof, "tests/kani.rs"))

    def selected(self, *paths):
        return selector["select"](self.root, paths, self.suites, self.cases)

    def test_deleted_source_reaches_consumers_and_cross_crate_proofs(self):
        # A dev dependency of dev does not affect the library consumed by other.
        self.assertEqual(self.selected("crates/base/src/deleted.rs"), {
            "crates": ["client", "dev", "outside"], "mutations": ["X1", "X1.width"],
        })

    def test_test_manifest_and_target_changes(self):
        self.assertEqual(self.selected("crates/client/tests/kani.rs", "crates/via/Cargo.toml"),
                         {"crates": ["client"], "mutations": ["X1"]})
        self.assertEqual(self.selected("crates/outside/tests/kani.rs"),
                         {"crates": ["outside"], "mutations": ["X1.width"]})

    def test_global_input_or_removed_crate_runs_all_checks(self):
        for path in ("Cargo.lock", "Cargo.toml", "rust-toolchain.toml", "scripts/kani.py",
                     "scripts/kani-mutations.tsv", ".github/workflows/kani.yml", "crates/old/src/lib.rs"):
            with self.subTest(path=path):
                self.assertEqual(self.selected("crates/client/src/lib.rs", path),
                                 {"crates": sorted(self.suites), "mutations": sorted(self.cases)})

    def test_no_changes_or_unrelated_docs(self):
        self.assertEqual(self.selected(), {"crates": [], "mutations": []})
        self.assertEqual(self.selected("README.md"), self.selected())

    def test_timing_and_line_number_updates_keep_the_affected_checks(self):
        scope = selector["scope_roadmap"]
        paths = ["clanker-docs/kani-roadmap.md", "scripts/kani-timings.toml", "crates/client/tests/kani.rs"]
        before = "| X1 | S | Sufficient | src | [proof](../crates/client/tests/kani.rs#L10) | text |"
        after = before.replace("#L10", "#L12")
        self.assertEqual(self.selected(*scope(paths, before, after)),
                         {"crates": ["client"], "mutations": ["X1"]})
        self.assertEqual(self.selected("scripts/kani-timings.toml"), self.selected())
        for edit in (after.replace("proof", "other"), after.replace("client", "other"),
                     after.replace("Sufficient", "Partial")):
            self.assertEqual(scope(paths, before, edit), paths)

    def test_new_roadmap_evidence_must_belong_to_a_changed_file(self):
        scope = selector["scope_roadmap"]
        paths = ["clanker-docs/kani-roadmap.md", "crates/client/tests/kani.rs"]
        before = "| X1 | B | Open | [src](../crates/client/src/lib.rs#L2) | — | claim |"
        proof = "[check](../crates/client/tests/kani.rs#L10)"
        after = before.replace("Open", "Sufficient").replace("—", proof).replace("#L2", "#L3")
        self.assertEqual(scope(paths, before, after + "\nNew notes"), paths[1:])
        self.assertEqual(scope(paths, before, before.replace("—", proof)), paths[1:])
        self.assertEqual(scope(paths[:1], before, after), paths[:1])
        self.assertEqual(scope(paths, after, before), paths)
        self.assertEqual(scope(paths, "| X1 | malformed |", after), paths)
        for edit in (after.replace(" B ", " A "), after.replace("[src]", "[other]"),
                     after.replace("X1", "X2"), after.replace("kani.rs", "other.rs"),
                     after.replace(proof, "—")):
            self.assertEqual(scope(paths, before, edit), paths)

    def test_catalog_selects_the_proof_crate_for_a_new_or_updated_case(self):
        scope = selector["scope_catalog"]
        file = "scripts/kani-mutations.tsv"
        header = "case\tsource\tharness\tbefore\tafter\texpected assertion\n"
        row = "X1.width\tbase\toutside\told\tnew\tcorrect\n"
        after = header + row
        for before in (header, after.replace("new", "different")):
            paths = scope([file], before, after, file=file, cases=self.cases)
            self.assertEqual(self.selected(*paths), {"crates": ["outside"], "mutations": ["X1.width"]})
        for edit in (header, after.replace("outside", "client"), after.replace("base", "other"),
                     after.replace("X1.width", "X1"), after.replace("source", "other")):
            self.assertEqual(scope([file], after, edit, file=file, cases=self.cases), [file])

    def test_composition_witness_edits_keep_all_other_changed_crates(self):
        scope = selector["scope_catalog"]
        file = "scripts/kani-compositions.tsv"
        paths = [file, "crates/other/src/lib.rs"]
        before = ("case\tsource\tproof\tharness\tbefore\tafter\texpected assertion\tcovers\n"
                  "X1\tclient\tcrates/client/tests/kani.rs\tcheck\told\tnew\tcorrect\t1\n")
        updated = scope(paths, before, before.replace("\t1\n", "\t2\n"), file=file, cases=self.cases)
        self.assertEqual(self.selected(*updated), {"crates": ["client", "other"], "mutations": ["X1", "Y2"]})
        moved = before.replace("kani.rs", "other.rs")
        self.assertEqual(scope(paths, before, moved, file=file, cases=self.cases), paths)

    def test_workspace_versions_follow_only_the_corresponding_local_manifests(self):
        scope = selector["scope_workspace"]
        paths = ["Cargo.toml", "crates/base/Cargo.toml", "crates/via/Cargo.toml"]
        before = """
            [workspace.dependencies]
            base = { path = "crates/base", version = "1" }
            via = { path = "crates/via", version = "1" }
            external = "1.0"
        """
        after = before.replace('version = "1"', 'version = "2"')
        scoped = scope(paths, before, after)
        self.assertEqual(scoped, paths[1:])
        self.assertEqual(self.selected(*scoped), {
            "crates": ["client", "dev", "outside"], "mutations": ["X1", "X1.width"],
        })
        self.assertEqual(scope(paths[:-1], before, after), paths[:-1])
        self.assertEqual(scope(paths, before, before), paths)
        profile = "\n[profile.release]\ndebug = "
        self.assertEqual(scope(paths, before + profile + "true", after + profile + "1"), paths)
        for other in (after.replace('"1.0"', '"2.0"'),
                      after.replace("crates/via", "crates/elsewhere"),
                      after.replace('path =', 'features = ["extra"], path ='),
                      after.replace(', version = "2"', ''),
                      after + '\n[workspace.package]\nversion = "2"'):
            with self.subTest(other=other):
                self.assertEqual(scope(paths, before, other), paths)
        for location in ('registry = "external"', 'path = "vendor/base"', 'path = "crates/base", package = "alias"'):
            with self.subTest(location=location):
                self.assertEqual(scope(paths, before.replace('path = "crates/base"', location),
                                       after.replace('path = "crates/base"', location)), paths)

    def test_local_lock_changes_follow_the_edited_manifest(self):
        paths = ["Cargo.lock", "crates/base/Cargo.toml"]
        scope = selector["scope_lockfile"]
        before = """
            version = 4
            [[package]]
            name = "base"
            dependencies = ["old"]
            [[package]]
            name = "other"
            version = "1"
        """
        after = before.replace("old", "new")
        self.assertEqual(scope(paths, before, after), paths[1:])
        self.assertEqual(scope(paths, before, after.replace('"1"', '"2"')), paths)
        self.assertEqual(scope(paths, before, after.replace("version = 4", "version = 5")), paths)
        self.assertEqual(scope(["Cargo.lock"], before, after), ["Cargo.lock"])
        for source in ("git+https://example.org", "registry+https://example.org"):
            external = f'\n[[package]]\nname = "base"\nsource = "{source}"\nversion = "1"'
            self.assertEqual(scope(paths, before + external, after + external.replace('"1"', '"2"')), paths)

    def test_register_local_paths_alongside_a_version_bump(self):
        scope = selector["scope_workspace"]
        paths = ["Cargo.toml", "crates/base/Cargo.toml", "crates/via/Cargo.toml", "crates/dev/Cargo.toml"]
        before = '[workspace.dependencies]\ndev = { path = "crates/dev", version = "1" }\n'
        after = ('[workspace.dependencies]\n'
                 'base = { path = "crates/base", version = "1" }\n'
                 'dev = { path = "crates/dev", version = "2" }\n'
                 'via = { path = "crates/via", version = "1" }\n')
        scoped = scope(paths, before, after)
        self.assertEqual(scoped, paths[1:])
        self.assertEqual(self.selected(*scoped), {
            "crates": ["client", "dev", "other", "outside"], "mutations": ["X1", "X1.width", "Y2"],
        })
        self.assertEqual(scope(paths[:-1], before, after), paths[:-1])
        missing_via = [path for path in paths if path != "crates/via/Cargo.toml"]
        self.assertEqual(scope(missing_via, before, after), missing_via)
        for edit in (after.replace("crates/via", "vendor/via"),
                     after.replace("crates/via", "crates/other"),
                     after.replace('path = "crates/via"', 'package = "alias", path = "crates/via"'),
                     after.replace('path = "crates/base"', 'features = ["f"], path = "crates/base"'),
                     after + '[profile.release]\ndebug = true\n'):
            self.assertEqual(scope(paths, before, edit), paths)

    def test_witness_requirements_follow_only_already_selected_crates(self):
        scope = selector["scope_covers"]
        paths = ["scripts/kani-covers.toml", "crates/client/tests/kani.rs"]
        before = "[outside]\nother = 1\n"
        after = before + "[client]\nproof = 4\n"
        for old in (before, after.replace("4", "3")):
            scoped = scope(paths, old, after)
            self.assertEqual(scoped, paths[1:])
            self.assertEqual(self.selected(*scoped), {"crates": ["client"], "mutations": ["X1"]})
        self.assertEqual(scope(paths[:1], before, after), paths[:1])
        self.assertEqual(scope(paths, before, after.replace("1", "2")), paths)
        self.assertEqual(scope(paths, after, before), paths)

    def test_matrix_never_schedules_an_empty_selection(self):
        matrix = selector["matrix"]
        self.assertEqual(matrix({"crates": [], "mutations": []}, {}), {"include": []})
        jobs = matrix({"crates": self.suites, "mutations": []}, {})["include"]
        self.assertEqual(len(jobs), 1)
        self.assertEqual(jobs[0]["kind"], "crates")
        self.assertCountEqual(jobs[0]["targets"].split(), self.suites)

    def test_matrix_preserves_exact_case_names(self):
        matrix = selector["matrix"]
        selected = self.selected("crates/outside/tests/kani.rs")
        jobs = matrix(selected, self.cases)["include"]
        self.assertEqual([(j["kind"], j["targets"]) for j in jobs],
                         [("crates", "outside"), ("mutations", "X1.width")])
        with self.assertRaises(ValueError):
            matrix(selected, {})

    def test_expensive_suites_split_even_on_small_changes(self):
        with patch.dict(CRATE_SECONDS, {"dev": 750, "client": 1000, "other": 380, "outside": 35}):
            jobs = selector["matrix"]({"crates": self.suites, "mutations": []}, {})["include"]
        self.assertEqual([j["targets"] for j in jobs], ["client", "dev", "other outside"])

    def test_fast_checks_share_a_runner_when_the_other_kind_dominates(self):
        cases = {**self.cases, "Y3": self.case("Y3", "dev", "extra")}
        selection = {"crates": ["dev"], "mutations": list(cases)}
        with patch.dict(MUTATION_SECONDS, {"client": 150, "outside": 140, "other": 130, "extra": 120}):
            jobs = selector["matrix"](selection, cases)["include"]
            self.assertEqual([j["targets"] for j in jobs], ["dev", "X1 Y3", "X1.width Y2"])
            with patch.dict(CRATE_SECONDS, {"dev": 800}):
                jobs = selector["matrix"](selection, cases)["include"]
            self.assertEqual([j["targets"] for j in jobs], ["dev", "X1 X1.width Y2 Y3"])

    def test_mutation_estimate_includes_serial_work_and_the_slower_worker(self):
        cases = {**self.cases, "heavy": self.case("heavy", "base", "bald-args-parse-b")}
        times = {"bald-args-parse-b": 100, "client": 80, "outside": 50, "other": 20}
        plan = selector["mutation_plan"]
        with patch.dict(MUTATION_SECONDS, times):
            self.assertEqual(plan(cases, 1)[0], 360)
            self.assertEqual(plan(cases, 2), (200, [["heavy"], ["X1", "X1.width", "Y2"]]))

    def test_original_packing_can_keep_both_workers_busy(self):
        cases = {**self.cases, "A": self.case("A", "base", "bald-args-parse-b"),
                 "B": self.case("B", "base", "bald-pdb-msf")}
        # The two exclusive groups fit on one runner. Splitting them
        # leaves A on the same runner as the longest shared group.
        times = {"bald-args-parse-b": 30, "bald-pdb-msf": 40, "client": 10, "outside": 20, "other": 50}
        with patch.dict(MUTATION_SECONDS, times):
            self.assertEqual(selector["mutation_plan"](cases, 2), (140, [["Y2", "X1.width", "X1"], ["B", "A"]]))

    def test_large_batches_shift_runners_toward_the_slower_kind(self):
        cases = {str(i): self.case(str(i), "base", f"proof-{i}") for i in range(54)}
        suites = [case.harness for case in cases.values()]
        selection = {"crates": suites, "mutations": list(cases)}
        for proof, replay in [(100, 10), (10, 100)]:
            with patch.dict(CRATE_SECONDS, dict.fromkeys(suites, proof)), patch.dict(
                MUTATION_SECONDS, dict.fromkeys(suites, replay)
            ):
                jobs = selector["matrix"](selection, cases)["include"]
            self.assertEqual(len(jobs), 18)
            slower = "crates" if proof > replay else "mutations"
            self.assertGreater(sum(job["kind"] == slower for job in jobs), 9)

    def test_proof_sweep_uses_spare_runners_within_the_time_allowance(self):
        suites = [f"suite-{i}" for i in range(108)]
        with patch.dict(CRATE_SECONDS, dict.fromkeys(suites, 120)):
            jobs = selector["matrix"]({"crates": suites, "mutations": []}, {})["include"]
        # Eighteen runners need six rounds. Sixteen suffice for seven.
        self.assertEqual(len(jobs), 16)
        self.assertEqual(max(len(job["targets"].split()) for job in jobs), 7)
        self.assertCountEqual([name for job in jobs for name in job["targets"].split()], suites)

    def test_already_fast_shards_do_not_get_slower_to_save_a_runner(self):
        selection = {"crates": [f"test-{i}" for i in range(7)], "mutations": []}
        jobs = selector["matrix"](selection, {})["include"]
        self.assertEqual(sorted(len(j["targets"].split()) for j in jobs), [3, 4])

    def test_paths_are_nul_terminated(self):
        parse = selector["changed_paths"]
        self.assertEqual(parse(b"note\nbook\0crates/base/src/old name.rs\0"),
                         ["note\nbook", "crates/base/src/old name.rs"])
        with self.assertRaises(SystemExit):
            parse(b"crates/base/src/lib.rs\n")


class PushBatch(unittest.TestCase):
    def test_batch_includes_reverts_moves_and_merge_results(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)

            def git(*args):
                return subprocess.check_output(["git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                                                *args], cwd=root, text=True).strip()

            git("init", "-q", "-b", "main")
            old = root / "old name"
            old.write_text("original")
            git("add", ".")
            git("commit", "-qm", "base")
            base = git("rev-parse", "HEAD")
            git("checkout", "-qb", "side")
            (root / "merged").touch()
            git("add", ".")
            git("commit", "-qm", "side")
            side = git("rev-parse", "HEAD")
            git("checkout", "-q", "main")
            transient = root / "temporary"
            transient.touch()
            git("add", ".")
            git("commit", "-qm", "first push")
            transient.unlink()
            old.rename(root / "new name")
            git("add", "-A")
            git("commit", "-qm", "second push")
            git("merge", "-q", "--no-edit", "side")
            paths = selector["batch_paths"]
            self.assertEqual(paths(root, base), ["merged", "new name", "old name", "temporary"])
            for unknown in ("", "bad", "0" * 40, side, git("rev-parse", "HEAD")):
                self.assertIsNone(paths(root, unknown))


class LoopBounds(unittest.TestCase):
    def verify(self, reports, outputs, *, parallel=True, expected=None):
        listing = "".join(f"Checking harness {name}...\n{report}" for name, report in reports)
        n = len(reports)
        listing += f"Complete - {n} successfully verified harnesses, 0 failures, {n} total.\n"
        runs = [SimpleNamespace(returncode=0, stdout=log) for log in [listing, *outputs]]
        with patch("subprocess.run", side_effect=runs) as invoke, \
                redirect_stdout(StringIO()), redirect_stderr(StringIO()):
            status = verify_with_loop_bounds(["cargo", "kani"], {}, expected=expected or {},
                                             cbmc_args=("--arrays-uf-never",), parallel=parallel)
        self.assertNotIn("--jobs", invoke.call_args_list[0].args[0])
        return status, [call.args[0] for call in invoke.call_args_list[1:]]

    def test_parallel_groups_share_only_compatible_bounds(self):
        loop = "Loop expand.1:\n  file lib.rs line 1 function memcmp\n"
        reports = [("lookup::reordered_exports_resolve_to_original_definitions", loop),
                   ("entry", ""),
                   ("lookup::colliding_exports_resolve_to_original_definitions", loop.replace(".1", ".2"))]
        complete = "Complete - 1 successfully verified harnesses, 0 failures, 1 total."
        pair = "Complete - 2 successfully verified harnesses, 0 failures, 2 total."
        status, (shared, plain) = self.verify(reports, [pair, complete])
        self.assertEqual(status, 0)
        self.assertEqual(shared, ["cargo", "kani", "--exact", "--jobs", "2", "--output-format=terse",
                                  "--harness", reports[0][0], "--harness", reports[2][0], "--no-assertion-reach-checks",
                                  "-Z", "unstable-options",
                                  "--cbmc-args", "--arrays-uf-never", "--unwindset", "expand.1:2,expand.2:2"])
        self.assertEqual(plain[-2:], ["--harness", "entry"])
        self.assertNotIn("--cbmc-args", plain)
        for incomplete in (complete, "out of memory\n" + pair):
            self.assertNotEqual(self.verify(reports, [incomplete])[0], 0)

    def test_joined_operand_keeps_reach_checks_and_default_byte_bound(self):
        loop = ("Loop outer.0:\n  file pattern.rs line 1 function <CharSearcher as Searcher>::next_match\n"
                "Loop word.0:\n  file memchr.rs line 1 function core::slice::memchr::memchr_aligned::runtime\n"
                "Loop inner.0:\n  file memchr.rs line 2 function core::slice::memchr::memchr_naive\n")
        joined = "joined_operand_is_returned_once_before_any_following_input"
        complete = "Complete - 1 successfully verified harnesses, 0 failures, 1 total."
        status, (bounded, plain) = self.verify([(joined, loop), ("another", loop)], [complete, complete])
        self.assertEqual(status, 0)
        self.assertEqual(bounded[-2:], ["--unwindset", "outer.0:2,word.0:2"])
        self.assertNotIn("--no-assertion-reach-checks", bounded)
        self.assertNotIn("--unwindset", plain)

    def test_bound_would_override_another_binarys_default(self):
        loop = "Loop expand.1:\n  file lib.rs line 1 function memcmp\n"
        other = loop.replace(".1", ".2") + loop.replace("memcmp", "different")
        reports = [("lookup::reordered_exports_resolve_to_original_definitions", loop),
                   ("lookup::colliding_exports_resolve_to_original_definitions", other)]
        complete = "Complete - 1 successfully verified harnesses, 0 failures, 1 total."
        status, commands = self.verify(reports, [complete, complete])
        self.assertEqual(status, 0)
        self.assertEqual([cmd[-1] for cmd in commands], ["expand.1:2", "expand.2:2"])

    def test_serial_runs_stay_separate_and_parallel_lookups_keep_required_covers(self):
        complete = "Complete - 1 successfully verified harnesses, 0 failures, 1 total."
        reports = [("a", ""), ("b", "")]
        status, commands = self.verify(reports, [complete, complete], parallel=False)
        self.assertEqual(status, 0)
        self.assertEqual(commands, [["cargo", "kani", "--exact", "--harness", name] for name, _ in reports])
        reports = [("lookup::reordered_exports_resolve_to_original_definitions", ""),
                   ("lookup::colliding_exports_resolve_to_original_definitions", "")]
        expected = {name: 3 for name, _ in reports}
        with patch("kani.verify", side_effect=[0, 1]) as checked:
            status, commands = self.verify(reports, [], expected=expected, parallel=False)
        self.assertNotEqual(status, 0)
        self.assertEqual(commands, [])
        self.assertEqual(checked.call_count, 2)
        for (name, _), call in zip(reports, checked.call_args_list, strict=True):
            self.assertNotIn("--jobs", call.args[0])
            self.assertEqual(call.args[3], {name: 3})
        with patch("kani.verify", return_value=1) as checked:
            status, commands = self.verify(reports, [], expected=expected)
        self.assertNotEqual(status, 0)
        self.assertEqual(commands, [])
        checked.assert_called_once()
        self.assertIn("--no-assertion-reach-checks", checked.call_args.args[0])
        self.assertEqual(checked.call_args.args[3], expected)


if __name__ == "__main__":
    unittest.main()
