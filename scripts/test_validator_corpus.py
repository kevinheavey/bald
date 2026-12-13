"""Controls for the application ledger and isolated replay measurements."""
import gzip
import hashlib
import json
import os
import shutil
import sys
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from script_support import load_script, require_linux_x86_64, sha256_file

survey = load_script("validator-corpus.py")
probe = load_script("capture-validator-app.py")


class Corpus(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_pins_are_not_coverage(self):
        rows = survey.inventory(None, ())
        self.assertEqual(len(rows), 7)
        self.assertTrue(all(row["status"] == "unmeasured" for row in rows))
        self.assertTrue(all(len(row["rsp_sha256"]) == 64 and row["manifest_files"] > 0 for row in rows))
        self.assertEqual(survey.ranked(rows)[0]["affected"], 5)

    def test_selected_workload_detects_multiple_features_and_stale_response(self):
        manifest = self.root / survey.corpus.inventory_name("mold-readme")
        files = {}
        for workload in survey.WORKLOADS:
            path = self.root / workload / "rsp"
            path.parent.mkdir()
            path.write_text("-z now --dynamic-list=exports --gdb-index")
            files[workload + "/rsp"] = sha256_file(path)
        inventory = dict(files=files, archive_md5=survey.corpus.ARCHIVE_MD5, archive_bytes=survey.corpus.ARCHIVE_BYTES)
        manifest.write_bytes(gzip.compress(json.dumps(inventory).encode()))
        with patch.object(survey.corpus, "MOLD_MANIFEST", manifest):
            row = survey.inventory(self.root, ["clang-debug"])[0]
            self.assertEqual(row["response_options"]["-z now"], 1)
            self.assertIn("dynamic export rules", row["blockers"])
            self.assertIn("generated debug metadata", row["blockers"])
            (self.root / "clang-debug/rsp").write_text("--gdb-index")
            self.assertEqual(survey.inventory(self.root, ["clang-debug"])[0]["status"], "blocked")

    def test_distinct_applications_then_risk(self):
        rows = [dict(application="clang", blockers={"a": "medium", "b": "high"}),
                dict(application="clang", blockers={"a": "medium", "c": "low"}),
                dict(application="godot", blockers={"c": "low"})]
        self.assertEqual([(r["reason"], r["affected"]) for r in survey.ranked(rows)],
                         [("c", 2), ("b", 1), ("a", 1)])

    def test_no_invocation_before_compiler_record_pin_check(self):
        source = self.root / "compiler.json"
        source.write_text("{}")
        with patch.object(probe.apps, "compiler_command") as command:
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                probe.freeze(source, "0" * 64, source, source, self.root / "new")
            command.assert_not_called()

    def snapshot(self, unchecked):
        digest = hashlib.sha256(b"data").hexdigest()
        (self.root / digest).write_bytes(b"data")
        data = dict(version=1, output_sha256=digest, driver_sha256="d" * 64,
                    files=[dict(sha256=digest), dict(sha256=None), dict(sha256=digest)], unchecked=unchecked)
        body = json.dumps(data).encode()
        (self.root / "manifest.json").write_bytes(body)
        return hashlib.sha256(body).hexdigest(), len(body)

    def test_count_repeated_lookups_and_image(self):
        pin, size = self.snapshot([])
        stats = survey.bytes_read(self.root, pin)
        self.assertEqual(stats["replay_bytes"], size + 12)
        self.assertEqual(stats["unique_blob_bytes"], 4)
        self.assertEqual(stats["missing"], 1)
        with self.assertRaisesRegex(ValueError, "snapshot changed"):
            survey.bytes_read(self.root, "0" * 64)

    def check(self, code, message):
        args = SimpleNamespace(validator=Path(__file__), timeout=1, runs=3, max_ms=4, max_rss_kib=100)
        pin, _ = self.snapshot(["-z now", "-z relro"] if code == 2 else [])
        run = subprocess.CompletedProcess([], code, message, "")
        with patch.object(subprocess, "run", return_value=run), patch.object(
            survey, "measure", return_value=dict(median_ms=5, peak_rss_kib=101)
        ):
            return survey.replay("case", self.root, pin, args)

    def test_after_rechecks_initial_pin_and_measures_both_snapshots(self):
        pin, size = self.snapshot([])
        initial = self.root / "cold"
        initial.mkdir()
        for file in self.root.iterdir():
            if file.is_file():
                shutil.copyfile(file, initial / file.name)
        args = SimpleNamespace(validator=Path(__file__), timeout=1, runs=3, max_ms=None, max_rss_kib=None)
        result = subprocess.CompletedProcess([], 0, "verified 1 contributions, 2 relocation fields, 40 bytes,", "")
        with patch.object(subprocess, "run", return_value=result) as run, patch.object(
            survey, "measure", return_value={}
        ) as measure:
            row = survey.replay("case", self.root, pin, args, after=(initial, pin))
            command = [str(args.validator.absolute()), "--replay-capture", str(self.root), pin,
                       "--after", str(initial), pin]
            self.assertEqual(run.call_args.args[0], command)
            self.assertEqual(measure.call_args.args[0], command)
            self.assertEqual(row["after"]["pin"], pin)
            self.assertEqual(row["after"]["replay_bytes"], size + 12)
            self.assertEqual(row["replay_bytes"], 2 * (size + 12))
            bad = survey.replay("case", self.root, pin, args, after=(initial, "0" * 64))
            self.assertEqual(bad["status"], "blocked")
            self.assertIn("snapshot changed", bad["error"])
            measure.assert_called_once()

    def test_named_history_preserves_prior_order_and_counts_the_whole_run(self):
        pin, size = self.snapshot([])
        cold, mid = self.root / "cold", self.root / "mid"
        for stage in [cold, mid]:
            stage.mkdir()
            for item in self.root.iterdir():
                if item.is_file():
                    shutil.copyfile(item, stage / item.name)
        args = ["validator-corpus", "--capture", "app", str(self.root), pin,
                "--capture", "single", str(self.root), pin, "--validator", __file__,
                "--json", str(self.root / "report.json"), "--runs", "0",
                "--after", "app", str(cold), pin, "--after", "app", str(mid), pin]
        result = subprocess.CompletedProcess([], 0, "verified 1 contributions, 2 relocation fields, 40 bytes,", "")
        with patch.object(subprocess, "run", return_value=result) as run, patch.object(sys, "argv", args):
            self.assertEqual(survey.main(), 0)
            first, single = [call.args[0] for call in run.call_args_list]
            self.assertEqual(first, [*single, "--after", str(cold), pin, "--after", str(mid), pin])
            self.assertEqual(len(single), 4)
        first, single = json.loads((self.root / "report.json").read_text())["captures"]
        self.assertEqual(first["replay_bytes"], 3 * (size + 12))
        self.assertEqual([row["pin"] for row in first["history"]], [pin, pin])
        self.assertNotIn("history", single)
        self.assertEqual(single["replay_bytes"], size + 12)
        args[-3] = "unknown"
        with patch.object(sys, "argv", args), patch.object(sys, "stderr"), self.assertRaises(SystemExit):
            survey.main()

    def test_failure_in_prior_capture_cannot_satisfy_a_negative_control(self):
        pin, _ = self.snapshot([])
        args = SimpleNamespace(validator=Path(__file__), timeout=1, runs=3)
        prior = [(self.root, pin), (self.root, pin)]
        result = subprocess.CompletedProcess([], 1, "", "prior capture 2 failed\ncontradiction: stale")
        with patch.object(subprocess, "run", return_value=result), patch.object(survey, "measure") as measure:
            row = survey.replay("case", self.root, pin, args, history=prior)
            self.assertEqual(row["status"], "blocked")
            self.assertIn("failed prior validation", row["blockers"])
            self.assertNotIn("replay_bytes", row)
            measure.assert_not_called()
            with self.assertRaises(ValueError):
                survey.replay("case", self.root, pin, args, history=prior, after=prior[0])

    def test_separate_rust_status_and_budgets(self):
        result = self.check(0, "verified 1 contributions, 2 relocation fields, 40 bytes, 0 unwind records")
        self.assertEqual(result["status"], "verified")
        self.assertEqual(result["contribution_bytes"], 40)
        self.assertEqual(len(result["blockers"]), 2)
        self.assertEqual(self.check(1, "contradiction")["status"], "contradiction")
        self.assertEqual(self.check(3, "missing")["status"], "blocked")

    def test_retain_all_unsupported_options(self):
        row = self.check(2, 'unsupported: unchecked output options ["-z now", "-z relro"]')
        self.assertEqual(row["status"], "unsupported")
        for option in ("-z now", "-z relro"):
            self.assertIn("unchecked " + option, row["blockers"])

    def test_admitted_flags_do_not_hide_an_archive_blocker(self):
        diagnostic = "unsupported: DSO reference could cause an archive pull"
        row = self.check(2, diagnostic)
        self.assertIn(diagnostic, row["blockers"])
        self.assertNotIn("unchecked -z now", row["blockers"])
        self.assertEqual(row["unchecked"], ["-z now", "-z relro"])

    def test_failed_or_changed_replay_is_not_a_sample(self):
        for result in [(1.0, 2, True, "unsupported"), (0.0, 0, False, "interrupted")]:
            with patch.object(survey.shutil, "which", return_value="/usr/bin/time"), patch.object(
                survey.bench_exec, "run", return_value=result
            ):
                with self.assertRaises(RuntimeError):
                    survey.measure(["validator"], 0, 3, 5, {})


class CompilerProbe(unittest.TestCase):
    def test_driver_response_and_thin_member_survive_relocation(self):
        require_linux_x86_64(self)
        keys = ["BALD_INTERNAL_TEST_GC_LINKER", "BALD_INTERNAL_TEST_SNAPSHOT", "BALD_INTERNAL_TEST_VALIDATOR"]
        if not any(os.getenv(key) for key in keys):
            self.skipTest("set linker, snapshot and validator paths to run a real compiler probe")
        linker, snapshot, validator = [Path(os.environ[key]).resolve(strict=True) for key in keys]
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ld.bfd").symlink_to(linker)
            for name, code in [("entry", ".globl _start\n_start: call hello\nret\n"),
                               ("hello", ".globl hello\nhello: ret\n")]:
                subprocess.run(["as", "--64", "-o", name + ".o"], input=code, cwd=root, text=True, check=True)
            subprocess.run(["ar", "crsT", "libhello.a", "hello.o"], cwd=root, check=True)
            (root / "inputs.rsp").write_text("libhello.a\n")
            compiler = Path(__file__).resolve().with_name("route-capture-compiler.py")
            environment = dict(os.environ, BALD_CAPTURE_COMPILER=shutil.which("gcc"), BALD_CAPTURE_DIR=str(root))
            subprocess.run([sys.executable, compiler, "-fno-use-linker-plugin", "-static", "-nostdlib",
                            "-Wl,--no-incremental,--no-fork,--build-id=none,-e,_start", "-B", str(root),
                            "-fuse-ld=bfd", "entry.o", "-Wl,@inputs.rsp", "-o", "app"],
                           cwd=root, env=environment, check=True)
            source, = root.glob("compiler-*.json")
            frozen = root / "frozen"
            pin = probe.freeze(source, sha256_file(source), root / "ld.bfd", snapshot, frozen)
            for name in ["inputs.rsp", "libhello.a", "hello.o", "entry.o", "app", "ld.bfd"]:
                (root / name).unlink()
            args = SimpleNamespace(validator=validator, runs=0, timeout=30)
            moved = frozen.rename(root / "relocated snapshot")
            self.assertEqual(survey.replay("thin", moved, pin, args)["status"], "verified")
            files = json.loads((moved / "manifest.json").read_bytes())["files"]
            member, = [f for f in files if Path(f["path"]).name == "hello.o"]
            (moved / member["sha256"]).unlink()
            self.assertEqual(survey.replay("thin", moved, pin, args)["status"], "blocked")


if __name__ == "__main__":
    unittest.main()
