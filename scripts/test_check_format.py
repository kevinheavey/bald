"""Coverage and failure behavior of the full-tree formatting check."""

import contextlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location("check_format", Path(__file__).with_name("check-format.py"))
fmt = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fmt)


class Batches(unittest.TestCase):
    def test_large_neighbors_are_distributed_without_repeating_roots(self):
        files = [f"/crate/{i:04}.rs" for i in range(3860)]
        batches = list(fmt.batches(reversed(files), 4))
        self.assertEqual(len(batches), 4)
        self.assertCountEqual([path for batch in batches for path in batch], files)
        for batch in batches:
            self.assertEqual(len(set(batch).intersection(files[-100:])), 25)

    def test_small_manifests_and_argument_limits(self):
        self.assertEqual(list(fmt.batches([], 8)), [])
        self.assertEqual(list(fmt.batches(["b", "a"], 8)), [["a", "b"]])
        for prefix in ["", "é" * 200]:
            files = [f"/{prefix}/{i}.rs" for i in range(2500)]
            batches = list(fmt.batches(files, 1))
            self.assertCountEqual([path for batch in batches for path in batch], files)
            for batch in batches:
                self.assertLessEqual(len(batch), 1000)
                self.assertLessEqual(sum(len(os.fsencode(p)) + 1 for p in batch), 96 * 1024)


class Format(unittest.TestCase):
    def run_check(self, failed):
        calls = []

        def run(command, **options):
            self.assertEqual(options["cwd"], fmt.ROOT)
            if command[0] == "cargo":
                self.assertTrue(options["check"])
                manifest = command[-1]
                self.assertEqual(command[1:-1], ["metadata", "--no-deps", "--format-version", "1", "--manifest-path"])
                targets = [{"src_path": manifest + ".rs", "edition": edition} for edition in ("2021", "2024")]
                metadata = {"packages": [{"targets": targets}, {"targets": targets[:1]}]}
                return subprocess.CompletedProcess(command, 0, json.dumps(metadata))
            self.assertEqual(command[:3], ["rustfmt", "--check", "--edition"])
            self.assertEqual(options["stderr"], subprocess.STDOUT)
            calls.append(command[3:])
            status = failed.get(command[4], 0)
            return subprocess.CompletedProcess(command, status, f"diagnostic {command[4]}\n" if status > 0 else "")

        out, err = io.StringIO(), io.StringIO()
        with patch.object(subprocess, "run", run), contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            status = fmt.main()
        self.assertCountEqual(calls, [[e, m + ".rs"] for m in (
            "Cargo.toml", "fuzz/Cargo.toml", "third-party/rayon-core/Cargo.toml"
        ) for e in ("2021", "2024")])
        return status, out.getvalue(), err.getvalue()

    def test_clean(self):
        self.assertEqual(self.run_check({}), (0, "format: OK\n", ""))

    def test_multiple_failures(self):
        status, out, err = self.run_check({"Cargo.toml.rs": 1, "third-party/rayon-core/Cargo.toml.rs": -9})
        self.assertEqual(status, 1)
        self.assertEqual(out, "")
        self.assertEqual(err.count("diagnostic"), 2)
        self.assertIn("rustfmt status -9 for third-party/rayon-core/Cargo.toml", err)
        self.assertEqual(err.count("run `cargo fmt --all`"), 1)
        self.assertEqual(err.count("run `cargo fmt --manifest-path third-party/rayon-core/Cargo.toml`"), 1)
        self.assertNotIn("fuzz/", err)

    def test_metadata_failure(self):
        with patch.object(subprocess, "run", side_effect=subprocess.CalledProcessError(2, "cargo")):
            with self.assertRaises(subprocess.CalledProcessError):
                fmt.main()


if __name__ == "__main__":
    unittest.main()
