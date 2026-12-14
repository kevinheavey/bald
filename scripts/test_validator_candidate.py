"""Linux release acceptance must fail closed on partial or mismatched evidence."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from script_support import load_script, save_json, sha256_file

candidate = load_script("verify-validator-candidate.py")


class Candidate(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / "candidate.json"
        env = patch.dict(os.environ, GITHUB_SHA="sha", GITHUB_RUN_ID="12", GITHUB_RUN_ATTEMPT="1", VALIDATION_JOB="success")
        env.start()
        self.addCleanup(env.stop)
        self.manifest = dict(revision="sha", binaries={"bald-validate": "abc"}, attempt="1", run="12")
        self.steps = dict.fromkeys(candidate.PROFILES, "success")

    def record(self, *, proof="success", original=None, digest=None):
        save_json(self.path, original or self.manifest)
        with patch.object(candidate, "identity", return_value=self.manifest), \
                patch.object(candidate, "proofs", return_value=dict(result=proof or "missing")):
            ok = candidate.finish(self.path, self.steps, digest or sha256_file(self.path), "3" if proof else "")
        return ok, json.loads(self.path.read_bytes())

    def test_acceptance_requires_matching_revision_binary_and_attempt(self):
        self.assertTrue(self.record()[1]["accepted"])
        for change in (dict(revision="old"), dict(attempt="2"), dict(binaries={"bald-validate": "rebuilt"})):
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
            self.assertEqual(result["scale"], "deferred")

    def test_regular_dispatch_does_not_claim_proofs(self):
        ok, result = self.record(proof=None)
        self.assertTrue(ok)
        self.assertFalse(result["accepted"])
        self.assertEqual(result["proofs"]["result"], "missing")
        for status in ("cancelled", "failure", "pending"):
            self.assertFalse(self.record(proof=status)[0])

    def test_collect_one_attempt_and_reject_incomplete_pages(self):
        run = dict(head_sha="sha", path=".github/workflows/kani.yml", event="schedule",
                   run_attempt=3, status="completed", conclusion="cancelled")
        page = dict(jobs=[dict(name="plan", conclusion="success")], total_count=1)
        with patch.dict(os.environ, GITHUB_REPOSITORY="owner/project"):
            with patch.object(candidate, "output", side_effect=map(json.dumps, [run, page])) as command:
                self.assertEqual(candidate.proofs("42", "sha")["result"], "cancelled")
                command.assert_called_with("gh", "api", "repos/owner/project/actions/runs/42/attempts/3/jobs?per_page=100")
            page["total_count"] = 2
            with patch.object(candidate, "output", side_effect=map(json.dumps, [run, page])):
                with self.assertRaisesRegex(ValueError, "truncated"):
                    candidate.proofs("42", "sha")

    def test_proof_scope_and_shards(self):
        run = dict(head_sha="sha", path=".github/workflows/kani.yml", event="workflow_dispatch",
                   status="completed", conclusion="success")
        jobs = {"plan": "success", "crates (1)": "success"}
        for change in (dict(head_sha="stale"), dict(path="smoke.yml"), dict(event="push")):
            self.assertEqual(candidate.proof_result("sha", run | change, jobs), "ineligible")
        for status in ("cancelled", "failure"):
            self.assertEqual(candidate.proof_result("sha", run | dict(conclusion=status), jobs), status)
        plan = dict(include=[dict(kind="crates", index=index) for index in (1, 2)])
        with patch.object(candidate, "output", return_value=json.dumps(plan)):
            self.assertEqual(candidate.proof_result("sha", run, jobs), "missing")
            for status in ("skipped", "cancelled", "success"):
                jobs["crates (2)"] = status
                self.assertEqual(candidate.proof_result("sha", run, jobs), status)


if __name__ == "__main__":
    unittest.main()
