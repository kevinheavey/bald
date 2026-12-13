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

from kani import verify_with_loop_bounds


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
            "X1": self.case("client", "client"),
            "X1.width": self.case("base", "outside"),
            "Y2": self.case("other", "other"),
        }

    def crate(self, name, extra=""):
        path = self.root / "crates" / name
        path.mkdir(parents=True)
        (path / "Cargo.toml").write_text(f'[package]\nname = "{name}"\nversion = "1.0.0"\n{extra}')

    def case(self, source, proof):
        return SimpleNamespace(source=Path("crates", source, "src/lib.rs"), proof=Path("crates", proof, "tests/kani.rs"))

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

    def test_matrix_never_schedules_an_empty_selection(self):
        matrix = selector["matrix"]
        self.assertEqual(matrix({"crates": [], "mutations": []}, {}, None), {"include": []})
        jobs = matrix({"crates": self.suites, "mutations": []}, {}, None)["include"]
        self.assertEqual(len(jobs), 1)
        self.assertEqual(jobs[0]["kind"], "crates")
        self.assertCountEqual(jobs[0]["targets"].split(), self.suites)

    def test_matrix_preserves_exact_case_names(self):
        def split(cases, names, exact, index, count):
            self.assertTrue(exact)
            return [SimpleNamespace(name=name) for name in names[index - 1::count]]

        selected = self.selected("crates/outside/tests/kani.rs")
        jobs = selector["matrix"](selected, self.cases, split)["include"]
        self.assertEqual([(j["kind"], j["targets"]) for j in jobs],
                         [("crates", "outside"), ("mutations", "X1.width")])
        with self.assertRaises(ValueError):
            selector["matrix"](selected, self.cases, lambda *_: [])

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
    def verify(self, reports, outputs, *, parallel=True):
        listing = "".join(f"Checking harness {name}...\n{report}" for name, report in reports)
        n = len(reports)
        listing += f"Complete - {n} successfully verified harnesses, 0 failures, {n} total.\n"
        runs = [SimpleNamespace(returncode=0, stdout=log) for log in [listing, *outputs]]
        with patch("subprocess.run", side_effect=runs) as invoke, \
                redirect_stdout(StringIO()), redirect_stderr(StringIO()):
            status = verify_with_loop_bounds(["cargo", "kani"], {}, cbmc_args=("--arrays-uf-never",), parallel=parallel)
        self.assertNotIn("--jobs", invoke.call_args_list[0].args[0])
        return status, [call.args[0] for call in invoke.call_args_list[1:]]

    def test_parallel_groups_share_only_compatible_bounds(self):
        loop = "Loop cmp.1:\n  file lib.rs line 1 function memcmp\n"
        reports = [("coff_address_requests_base", loop), ("entry", ""),
                   ("coff_address_requests_nx", loop.replace(".1", ".2"))]
        complete = "Complete - 1 successfully verified harnesses, 0 failures, 1 total."
        pair = "Complete - 2 successfully verified harnesses, 0 failures, 2 total."
        status, (shared, plain) = self.verify(reports, [pair, complete])
        self.assertEqual(status, 0)
        self.assertEqual(shared, ["cargo", "kani", "--exact", "--jobs", "2", "--output-format=terse",
                                  "--harness", reports[0][0], "--harness", reports[2][0], "-Z", "unstable-options",
                                  "--cbmc-args", "--arrays-uf-never", "--unwindset", "cmp.1:24,cmp.2:24"])
        self.assertEqual(plain[-2:], ["--harness", "entry"])
        self.assertNotIn("--cbmc-args", plain)
        for incomplete in (complete, "out of memory\n" + pair):
            self.assertNotEqual(self.verify(reports, [incomplete])[0], 0)

    def test_bound_would_override_another_binarys_default(self):
        loop = "Loop cmp.1:\n  file lib.rs line 1 function memcmp\n"
        other = loop.replace(".1", ".2") + loop.replace("memcmp", "different")
        reports = [("coff_address_requests_base", loop), ("coff_address_requests_nx", other)]
        complete = "Complete - 1 successfully verified harnesses, 0 failures, 1 total."
        status, commands = self.verify(reports, [complete, complete])
        self.assertEqual(status, 0)
        self.assertEqual([cmd[-1] for cmd in commands], ["cmp.1:24", "cmp.2:24"])

    def test_serial_runs_and_required_covers_stay_separate(self):
        complete = "Complete - 1 successfully verified harnesses, 0 failures, 1 total."
        reports = [("a", ""), ("b", "")]
        status, commands = self.verify(reports, [complete, complete], parallel=False)
        self.assertEqual(status, 0)
        self.assertEqual(commands, [["cargo", "kani", "--exact", "--harness", name] for name, _ in reports])
        reports = [("lookup::reordered_exports_resolve_to_original_definitions", ""),
                   ("lookup::colliding_exports_resolve_to_original_definitions", "")]
        covered = "3 of 3 cover properties satisfied\n" + complete
        status, commands = self.verify(reports, [covered, complete])
        self.assertNotEqual(status, 0)
        self.assertEqual(len(commands), 2)
        for command in commands:
            self.assertNotIn("--jobs", command)


class RequiredCovers(unittest.TestCase):
    def run_harness(self, harness, output):
        complete = 'Complete - 1 successfully verified harnesses, 0 failures, 1 total.'
        listing = SimpleNamespace(returncode=0, stdout=f"Checking harness {harness}...\n{complete}\n")
        verification = SimpleNamespace(returncode=0, stdout=output)
        with patch("subprocess.run", side_effect=[listing, verification]) as invoke, \
                redirect_stdout(StringIO()), redirect_stderr(StringIO()):
            status = verify_with_loop_bounds(["cargo", "kani"], {})
        self.assertIn("--no-assertion-reach-checks", invoke.call_args.args[0])
        return status

    def test_require_every_witness_and_a_complete_proof(self):
        for harness, count in (("proofs::directory_recovers_each_byte", 2),
                               ("lookup::reordered_exports_resolve_to_original_definitions", 3)):
            with self.subTest(harness=harness):
                covers = f" ** {count} of {count} cover properties satisfied\n"
                complete = "Complete - 1 successfully verified harnesses, 0 failures, 1 total.\n"
                self.assertEqual(self.run_harness(harness, covers + complete), 0)
                self.assertNotEqual(self.run_harness(harness, covers), 0)
                self.assertNotEqual(self.run_harness(harness, "1 of 2 cover properties satisfied\n" + complete), 0)
                self.assertNotEqual(self.run_harness(harness, "Out of memory\n" + covers + complete), 0)


if __name__ == "__main__":
    unittest.main()
