"""Integration coverage must count shared dependencies once and keep foreign interfaces visible."""
from copy import deepcopy
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from release_delta import check_identity, outcomes, research_diff
from release_scope import closure, main
from test_release_delta import example


def fixture():
    plan, probes, counts = example()
    packages = plan["packages"]
    return dict(outcomes(plan, probes, counts),
                identity={"sources": {k: (v["external"],) for k, v in packages.items()}},
                summary=dict(run="test", bald_revision="test", translator="test"))


class Scope(unittest.TestCase):
    def test_reachable_only_and_checked_provider(self):
        report = closure(fixture(), "api")
        self.assertEqual(report["selected"], 2)
        self.assertEqual(report["passed"], ["api"])
        self.assertEqual(report["bindings"], {"c": "partial bindings"})
        self.assertEqual(report["foreign_edits"], ["api"])
        self.assertTrue(report["all_libraries_passed_mir"])
        self.assertFalse(report["all_packages_passed_mir"])
        self.assertEqual(report["workspace_passed"], 1)
        self.assertEqual(report["external_passed"], 0)
        self.assertFalse(report["failures"])

    def test_diamond_and_overlapping_failures(self):
        run = fixture()
        run["graph"].update(other=[], left=["bad"], right=["bad", "other"],
                            root=["left", "right", "api", "blocked"])
        for k, causes in (("other", ["other"]), ("left", ["bad"]),
                          ("right", ["bad", "other"]), ("root", ["bad", "other"])):
            stage = "generation" if k == "other" else "blocked before generation"
            run["stages"][k] = dict(stage=stage, known_blockers=causes)
            run["identity"]["sources"][k] = (False,)
        report = closure(run, "root")
        self.assertEqual(report["selected"], 8)
        self.assertEqual(report["direct_failures"], 2)
        self.assertEqual(report["dependency_blocked"], 4)
        self.assertEqual(report["failures"]["bad"]["path"], ["root", "blocked", "bad"])
        self.assertEqual(report["failures"]["bad"]["blocked_dependents"], 4)
        self.assertEqual(report["failures"]["bad"]["sole_known_blocker_for"], 2)
        self.assertEqual(report["failures"]["other"]["blocked_dependents"], 2)
        self.assertNotIn("absent", report["blocked"])
        self.assertFalse(report["all_libraries_passed_mir"])
        run["stages"]["root"]["known_blockers"].pop()
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            closure(run, "root")

    def test_unknown_label_and_provider_cannot_be_the_root(self):
        for name in ("absent_package", "c"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                closure(fixture(), name)

    def test_mir_success_cannot_carry_contradictory_evidence(self):
        plan, probes, coverage = example()
        probes["api"]["mir"] = False
        with self.assertRaisesRegex(ValueError, "MIR success"):
            outcomes(plan, probes, coverage)

    def test_exit_status_for_blocked_and_manual(self):
        run = fixture()
        with patch("release_scope.capture", return_value=run), patch("builtins.print"):
            main(".", "api")
            with self.assertRaises(SystemExit):
                main(".", "absent")
            run["manual"].add("api")
            with self.assertRaises(SystemExit):
                main(".", "api")


class Revisions(unittest.TestCase):
    def test_only_the_revision_can_differ(self):
        first = dict(cargo="abc", tools=dict(bald_revision="a"*40, rustc="pinned"),
                     sources={"x": (False, "abc")}, scripts=[{"target": True}], epoch=0)
        with patch("release_delta.research_diff", return_value=3) as check:
            self.assertEqual(check_identity(first, first), 0)
            check.assert_not_called()
            after = deepcopy(first)
            after["tools"]["bald_revision"] = "b"*40
            self.assertEqual(check_identity(first, after), 3)
            for field in first:
                changed = deepcopy(after)
                if field == "tools":
                    changed["tools"]["rustc"] = "new"
                else:
                    changed[field] = None
                with self.subTest(field=field), self.assertRaises(ValueError):
                    check_identity(first, changed)
            self.assertEqual(check.call_count, 1)

    def test_commit_objects_and_path_boundaries(self):
        with tempfile.TemporaryDirectory() as scratch:
            repo = Path(scratch)

            def git(*args):
                return subprocess.check_output(
                    ["git", "-C", scratch, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                     "-c", "commit.gpgSign=false", *args], text=True).strip()

            def snapshot(path):
                file = repo / path
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text("content")
                git("add", "--force", "--", path)
                return git("commit-tree", git("write-tree"), "-m", "fixture")

            git("init", "-q")
            first = snapshot("crates/linker/src/lib.rs")
            snapshot("scripts/rattle/translator/src/edits.rs")
            second = snapshot("clanker-docs/rattle-integration.md")
            self.assertEqual(research_diff(repo, first, second), 2)
            for rev in ("main", "a"*40, git("write-tree"), "--help"):
                with self.subTest(rev=rev), self.assertRaises(ValueError):
                    research_diff(repo, first, rev)
            for path in ("scripts/rattle-test/helper", "clanker-docs/rattle-foo/sub.md",
                         "crates/linker/build.rs", "Cargo.lock"):
                git("read-tree", first)
                with self.subTest(path=path), self.assertRaisesRegex(ValueError, "outside"):
                    research_diff(repo, first, snapshot(path))
            git("read-tree", first)
            git("rm", "--cached", "--quiet", "--", "crates/linker/src/lib.rs")
            with self.assertRaisesRegex(ValueError, "outside"):
                research_diff(repo, first, snapshot("scripts/rattle/moved.rs"))
