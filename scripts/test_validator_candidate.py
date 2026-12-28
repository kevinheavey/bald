"""Linux release acceptance must fail closed on partial or mismatched evidence."""
import hashlib
import io
import json
import os
from pathlib import Path
import re
import tempfile
import unittest
import zipfile
from unittest.mock import patch

from script_support import load_script, save_json, sha256_file

candidate = load_script("verify-validator-candidate.py")
acceptance = load_script("accept-validator-candidate.py")


class Candidate(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "candidate.json"
        env = patch.dict(os.environ, GITHUB_REPOSITORY="owner/project", GITHUB_SHA="sha", GITHUB_RUN_ID="12", GITHUB_RUN_ATTEMPT="1", VALIDATION_JOB="success")
        env.start()
        self.addCleanup(env.stop)
        self.manifest = dict(revision="sha", binaries={"bald-elf": "abc"}, attempt="1", run="12")
        self.steps = dict.fromkeys(candidate.PROFILES, "success")

    def record(self, *, proof="success", original=None, digest=None):
        save_json(self.path, original or self.manifest)
        with patch.object(candidate, "identity", return_value=self.manifest), \
                patch.object(candidate, "proofs", return_value=dict(result=proof or "missing")):
            ok = candidate.finish(self.path, self.steps, digest or sha256_file(self.path), "3" if proof else "")
        return ok, json.loads(self.path.read_bytes())

    def test_acceptance_requires_matching_revision_binary_and_attempt(self):
        self.assertTrue(self.record()[1]["accepted"])
        for change in (dict(revision="old"), dict(attempt="2"), dict(binaries={"bald-elf": "rebuilt"})):
            ok, result = self.record(original=self.manifest | change)
            self.assertFalse(ok)
            self.assertEqual(result["candidate"], "changed")
        self.assertFalse(self.record(digest="stale")[0])

    def test_restored_inputs_must_match_before_and_after_testing(self):
        save_json(self.path, self.manifest)
        digest = sha256_file(self.path)
        with patch.object(candidate, "identity", return_value=self.manifest):
            candidate.check(self.path, digest)
            for wrong in (None, "stale"):
                with self.assertRaisesRegex(ValueError, "digest"):
                    candidate.check(self.path, wrong)
        for changed in (dict(attempt="2"), dict(run="13"), dict(revision="other"),
                        dict(binaries={}), dict(lto_helper="rebuilt"), dict(tools={})):
            with patch.object(candidate, "identity", return_value=self.manifest | changed):
                with self.assertRaisesRegex(ValueError, "changed"):
                    candidate.check(self.path, digest)

    def test_job_must_pass_even_when_every_profile_passed(self):
        for job in ("failure", "cancelled", "skipped", ""):
            with patch.dict(os.environ, VALIDATION_JOB=job):
                ok, report = self.record()
                self.assertFalse(ok)
                self.assertFalse(report["accepted"])

    def test_skipped_and_missing_profiles(self):
        for status in ("skipped", "missing", "failure", "cancelled"):
            self.steps["archives"] = status
            ok, result = self.record()
            self.assertFalse(ok)
            self.assertEqual(result["profiles"]["archives"], status)

    def test_regular_dispatch_does_not_claim_proofs(self):
        ok, result = self.record(proof=None)
        self.assertTrue(ok)
        self.assertFalse(result["accepted"])
        self.assertEqual(result["proofs"]["result"], "missing")
        for status in ("cancelled", "failure", "pending"):
            self.assertFalse(self.record(proof=status)[0])

    def test_collect_one_attempt_and_reject_incomplete_pages(self):
        run = dict(head_sha="sha", path=".github/workflows/lean-proofs.yml", event="schedule",
                   head_repository=dict(full_name="owner/project"), run_attempt=3, status="completed", conclusion="cancelled")
        page = dict(jobs=[dict(name="audit", conclusion="success")], total_count=1)
        with patch.dict(os.environ, GITHUB_REPOSITORY="owner/project"):
            with patch.object(candidate, "output", side_effect=map(json.dumps, [run, page])) as command:
                self.assertEqual(candidate.proofs("42", "sha")["result"], "cancelled")
                command.assert_called_with("gh", "api", "repos/owner/project/actions/runs/42/attempts/3/jobs?per_page=100")
            page["total_count"] = 2
            with patch.object(candidate, "output", side_effect=map(json.dumps, [run, page])):
                with self.assertRaisesRegex(ValueError, "truncated"):
                    candidate.proofs("42", "sha")

    def test_reject_carried_over_jobs(self):
        run = dict(run_attempt=2, run_started_at="2026-01-01T02:00:00Z", conclusion="success")
        page = dict(jobs=[dict(name="audit", conclusion="success", started_at="2026-01-01T01:00:00Z")], total_count=1)
        with patch.dict(os.environ, GITHUB_REPOSITORY="owner/project"), \
                patch.object(candidate, "output", side_effect=map(json.dumps, [run, page])):
            with self.assertRaisesRegex(ValueError, "partial rerun"):
                candidate.run_jobs("42")

    def test_require_each_lean_suite_on_the_same_revision(self):
        run = dict(head_sha="sha", path=".github/workflows/lean-proofs.yml", event="workflow_dispatch",
                   head_repository=dict(full_name="owner/project"), status="completed", conclusion="success")
        jobs = dict.fromkeys(candidate.THEOREM_JOBS, "success")
        for event in ("schedule", "workflow_dispatch"):
            self.assertEqual(candidate.proof_result("sha", run | dict(event=event), jobs), "success")
        for change in (dict(head_sha="stale"), dict(path="smoke.yml"), dict(event="push"),
                       dict(event="pull_request"), dict(head_repository=dict(full_name="other/project"))):
            self.assertEqual(candidate.proof_result("sha", run | change, jobs), "ineligible")
        for status in ("cancelled", "failure"):
            self.assertEqual(candidate.proof_result("sha", run | dict(conclusion=status), jobs), status)
        self.assertEqual(candidate.proof_result("sha", run | dict(status="in_progress"), jobs), "pending")
        for name in jobs:
            incomplete = jobs.copy()
            del incomplete[name]
            self.assertEqual(candidate.proof_result("sha", run, incomplete), "missing")
            for status in ("skipped", "cancelled", "failure"):
                self.assertEqual(candidate.proof_result("sha", run, jobs | {name: status}), status)


class StandaloneAcceptance(unittest.TestCase):
    def setUp(self):
        env = patch.dict(os.environ, GITHUB_REPOSITORY="owner/project", GITHUB_REF_NAME="main",
                         GITHUB_SHA="verifier", GITHUB_RUN_ID="32", GITHUB_RUN_ATTEMPT="1")
        env.start()
        self.addCleanup(env.stop)
        self.linux = dict(id=12, run_attempt=2, head_sha="tested", path=".github/workflows/deep-validation.yml",
                          head_repository=dict(full_name="owner/project"), head_branch="main", event="workflow_dispatch",
                          status="completed", conclusion="success")
        self.lean = self.linux | dict(id=22, path=".github/workflows/lean-proofs.yml")
        self.jobs = dict.fromkeys(acceptance.LINUX_JOBS, "success")
        self.proof_jobs = dict.fromkeys(candidate.THEOREM_JOBS, "success")
        identity = dict(revision="tested", run="12", attempt="2")
        self.manifest = identity | dict(binaries=dict.fromkeys(candidate.BINARIES, "a"*64),
                                        lto_helper="b"*64, tools=dict.fromkeys(candidate.TOOLS, "version"))
        self.report = identity | dict(manifest=self.manifest, candidate="verified", validation_job="success",
                                      profiles=dict.fromkeys(candidate.PROFILES, "success"), accepted=False,
                                      proofs=dict(result="missing"))
        self.digest()

    def digest(self):
        raw = (json.dumps(self.manifest, indent=2) + "\n").encode()
        self.report["manifest_sha256"] = hashlib.sha256(raw).hexdigest()

    def join(self):
        lookups = [(self.linux, self.jobs), (self.lean, self.proof_jobs)]
        with patch.object(acceptance.candidate, "run_jobs", side_effect=lookups), \
                patch.object(acceptance, "linux_report", return_value=(self.report, dict(id=123))):
            return acceptance.accept("12", "22")

    def test_accepted_revision_is_the_tested_revision(self):
        result = self.join()
        self.assertTrue(result["accepted"])
        self.assertEqual(result["revision"], "tested")
        self.assertEqual(result["verification"]["revision"], "verifier")
        self.assertEqual(result["proofs"]["run"], "22")
        self.assertEqual(result["proofs"]["revision"], "tested")
        self.assertEqual(result["linux_artifact"]["id"], 123)

    def test_required_theorem_jobs_exist(self):
        workflow = (Path(__file__).parents[1] / ".github/workflows/lean-proofs.yml").read_text()
        job = workflow.split("\n  relr-theorem:\n", 1)[1]
        suites = re.search(r"^        suite: \[(.*)\]$", job, re.M)[1].split(", ")
        self.assertEqual(candidate.THEOREM_JOBS, tuple(f"relr-theorem ({suite})" for suite in suites))

    def test_required_linux_jobs_exist(self):
        workflow = (Path(__file__).parents[1] / ".github/workflows/deep-validation.yml").read_text()
        jobs = re.findall(r"^  ([\w-]+):$", workflow.split("\njobs:\n", 1)[1], re.M)
        self.assertEqual(acceptance.LINUX_JOBS, tuple(jobs))

    def test_reject_unrelated_or_incomplete_runs(self):
        for record, changes in [
            (self.linux, [dict(head_sha="other"), dict(path="other"), dict(head_branch="other"),
                          dict(run_attempt=3), dict(id=33), dict(conclusion="failure")]),
            (self.jobs, [{"histories-pe": "skipped"}]),
            (self.lean, [dict(event="push"), dict(head_sha="other"), dict(status="in_progress")]),
            (self.proof_jobs, [{name: "failure"} for name in candidate.THEOREM_JOBS]),
            (self.report, [dict(validation_job="failure"), dict(candidate="missing"), dict(manifest_sha256="wrong")]),
            (self.report["profiles"], [dict(hosted="skipped")]),
            (self.manifest, [dict(attempt="1"), dict(revision="other")]),
        ]:
            for change in changes:
                with self.subTest(change=change), patch.dict(record, change), self.assertRaises(ValueError):
                    self.join()
        del self.manifest["binaries"]["bald"]
        self.digest()
        with self.assertRaisesRegex(ValueError, "incomplete Linux candidate"):
            self.join()

    def test_artifact_scope_and_integrity(self):
        buf = io.BytesIO()
        with zipfile.ZipFile(buf, "w") as bundle:
            bundle.writestr("candidate.json", json.dumps(self.report))
        payload = buf.getvalue()
        artifact = dict(name="validator-candidate-tested-2", id=123, expired=False,
                        workflow_run=dict(id=12, head_sha="tested"), digest="sha256:" + hashlib.sha256(payload).hexdigest())
        with patch.object(acceptance.candidate, "output") as api, \
                patch.object(acceptance.subprocess, "check_output", return_value=payload):
            api.return_value = json.dumps(dict(total_count=1, artifacts=[artifact]))
            self.assertEqual(acceptance.linux_report(self.linux)[0], self.report)
            for change in (dict(name="other"), dict(expired=True), dict(digest="bad"), dict(workflow_run=dict(id=99))):
                api.return_value = json.dumps(dict(total_count=1, artifacts=[artifact | change]))
                with self.assertRaises(ValueError):
                    acceptance.linux_report(self.linux)
            for rows in ([], [artifact, artifact]):
                api.return_value = json.dumps(dict(total_count=len(rows), artifacts=rows))
                with self.assertRaises(ValueError):
                    acceptance.linux_report(self.linux)


if __name__ == "__main__":
    unittest.main()
