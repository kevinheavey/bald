"""An interface, a theorem diagnostic and an executable are all distinct from MIR."""

import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import byte_mir
import byte_strings


class DriverMIR(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        for module in [byte_mir, byte_strings]:
            workspace = patch.object(module, "WORKSPACE", self.root)
            workspace.start()
            self.addCleanup(workspace.stop)

    def test_closure_requires_all_transitive_mir_and_both_interfaces(self):
        crate = self.root / "run/reader"
        out = self.root / "bazel-bin"
        index = out / "run/reader/frontend.json"
        labels = {"wire": "//translated/abc/wire", "rt_helper": "//translated/def/rt_helper"}
        files = [f"library/{name}/{name}.rtm" for name in byte_mir.STANDARD]
        files.extend(["translated/def/rt_helper/rt_helper.rtm", "translated/abc/wire/wire.rtm",
                      "run/reader/reader.rti", "run/reader/reader.rtc", "run/reader/reader.rtm"])
        for path in files:
            (out / path).parent.mkdir(exist_ok=True, parents=True)
            (out / path).write_bytes(b"checked")
        index.write_text(json.dumps(files))
        self.assertEqual(set(byte_mir.files(crate, labels)), {Path(f).name for f in files})
        for bad in [files[1:], files[:-1], files[:-2] + files[-1:], files + files[-1:],
                    files[:-4] + files[-3:], files + ["../other.rtm"], "wrong"]:
            index.write_text(json.dumps(bad))
            with self.assertRaisesRegex(ValueError, "closure"):
                byte_mir.files(crate, labels)
        index.write_text(json.dumps(files))
        file = out / files[-1]
        file.write_bytes(b"")
        with self.assertRaisesRegex(ValueError, "invalid"):
            byte_mir.files(crate, labels)
        file.unlink()
        file.symlink_to(out / files[-2])
        with self.assertRaisesRegex(ValueError, "invalid"):
            byte_mir.files(crate, labels)

    def test_only_helpers_of_the_checked_closure(self):
        deps = {"//one/a": {"used_by": ["reader-lib"]}, "//two/b": {"used_by": ["other"]}}
        plan = {"source_forms": {"support": deps}}
        labels = {"reader_lib": "//client"}
        with patch.object(byte_mir, "package") as read:
            self.assertEqual(byte_mir.support(plan, labels), {"a": "//one/a"})
            read.assert_called_once_with("//one/a", "a")
            deps["//three/a"] = {"used_by": ["reader-lib"]}
            with self.assertRaisesRegex(ValueError, "ambiguous"):
                byte_mir.support(plan, labels)

    def test_successful_command_cannot_hide_a_changed_driver_or_compiler(self):
        compiler = self.root / "build/rattle"
        compiler.parent.mkdir()
        compiler.write_bytes(b"stock")
        selection = dict(command=["probe", "wire"], labels={"wire": "//wire"})
        plan = {"source_forms": {"support": {}}}
        for index, change in enumerate(["none", "source", "compiler"]):
            crate = byte_strings.driver_library(self.root / str(index), "driver", b"fn main() {}", ["//wire"])

            def build(args, cwd, check):
                self.assertTrue(check)
                self.assertEqual(cwd, self.root)
                self.assertIn("--//bazel:rattle=//:bootstrapped", args)
                self.assertEqual(args[-1], f"//{index}/driver:frontend")
                if change == "compiler":
                    compiler.write_bytes(b"other")
                if change == "source":
                    (crate / "src/lib.rs").write_bytes(b"changed")

            with (patch.object(byte_mir, "completed", return_value=(None, lambda _: plan)),
                  patch.object(byte_mir, "files", return_value={"driver.rtm": "digest"}),
                  patch.object(byte_mir.subprocess, "run", side_effect=build)):
                if change == "none":
                    report = byte_mir.check(crate, self.root, selection)
                    self.assertEqual(report["stage"], "passed MIR")
                    self.assertFalse(report["executed"] or report["proved"])
                else:
                    with self.assertRaisesRegex(ValueError, "changed during MIR"):
                        byte_mir.check(crate, self.root, selection)

    def test_driver_check_is_separate_from_execution_and_proof(self):
        entry = dict(libraries=["wire"])
        reference = {"cases": {"reader": entry}}
        selection = dict(labels={"wire": "//wire"})
        client = dict(client=b"fn main() {}")

        def inspect(crate, run, selected, *, execution):
            self.assertEqual(run, self.root)
            self.assertEqual(selected, selection)
            self.assertIsNone(execution)
            self.assertEqual((crate / "src/lib.rs").read_bytes(), client["client"])
            label = byte_mir.stage(crate)
            self.assertEqual(label, f"//{crate.relative_to(self.root)}:frontend")
            build = (crate / "BUILD.bazel").read_text()
            self.assertIn('byte_mir(name="frontend", crate=":reader")', build)
            self.assertNotIn("rattle_binary", build)
            self.assertIn('"//wire"', build)
            return dict(stage="passed MIR", proved=False, executed=False)

        with (patch.object(byte_strings, "client", return_value=client),
              patch.object(byte_strings, "inputs", return_value=selection),
              patch.object(byte_mir, "check", side_effect=inspect) as check,
              patch.object(byte_strings, "strict_library") as proof,
              patch.object(byte_strings, "checked_client") as runtime, patch("builtins.print") as report):
            byte_strings.comparison(self.root, self.root, reference, "reader", set(), mir_only=True)
            self.assertEqual(json.loads(report.call_args.args[0])["driver"],
                             dict(stage="passed MIR", proved=False, executed=False))
            check.side_effect = ValueError("missing interface")
            with self.assertRaisesRegex(ValueError, "missing interface"):
                byte_strings.comparison(self.root, self.root, reference, "reader", set(), mir_only=True)
            proof.assert_not_called()
            runtime.assert_not_called()

    def test_zero_seed_runs_the_projected_client_without_linking(self):
        entry = dict(libraries=["wire"])
        reference = {"cases": {"reader": entry}}
        selection = dict(labels={"wire": "//wire"})
        client = dict(client=b"fn main() {}", stdout=b"one\n", stderr=b"two\n")
        with (patch.object(byte_strings, "client", return_value=client),
              patch.object(byte_strings, "inputs", return_value=selection),
              patch.object(byte_mir, "check", return_value=dict(executed=True, proved=False)) as run,
              patch.object(byte_strings, "strict_library") as proof,
              patch.object(byte_strings, "checked_client") as runtime, patch("builtins.print") as report):
            byte_strings.comparison(self.root, self.root, reference, "reader", set(), interpret=0)
            self.assertEqual(run.call_args.kwargs, dict(execution=(client, 0)))
            self.assertEqual(json.loads(report.call_args.args[0])["driver"], dict(executed=True, proved=False))
            proof.assert_not_called()
            runtime.assert_not_called()

    def test_interpreter_requires_a_normal_return_and_both_exact_streams(self):
        crate = self.root / "driver"
        artifacts = {n: self.root / n for n in ["wire.rtm", "driver.rtc", "driver.rti", "driver.rtm"]}
        wanted = dict(stdout=b"a\xff\n", stderr=b"warning\n")
        seed = 2 ** 64 - 1

        def run(args, cwd, capture_output, check, timeout):
            self.assertTrue(capture_output and check and timeout > 0)
            outcome = Path(cwd) / "outcome"
            self.assertEqual(args, ["stock", "interpret", "--crate-name", "driver", "--seed", str(seed),
                                    "--max-interpreted-steps", str(byte_mir.STEP_LIMIT),
                                    "--output", outcome, artifacts["wire.rtm"], artifacts["driver.rtm"]])
            if change != "missing":
                outcome.write_bytes(b"returned 0\n" if change not in ("fault", "status") else
                                    (b"faulted: Overflow\n" if change == "fault" else b"returned 1\n"))
            if change == "extra":
                outcome.with_suffix(".txt").write_bytes(b"extra")
            stdout = b"a\xfe\n" if change == "stdout" else wanted["stdout"]
            stderr = b"" if change == "stderr" else wanted["stderr"]
            return subprocess.CompletedProcess(args, 0, stdout, stderr)

        with (patch.object(byte_mir, "outputs", return_value=artifacts),
              patch.object(byte_mir.subprocess, "run", side_effect=run) as invoked):
            for bad in [-1, 2 ** 64]:
                self.assertRaisesRegex(ValueError, "seed", byte_mir.interpret, crate, {}, "stock", wanted, bad)
            invoked.assert_not_called()
            change = "none"
            self.assertEqual(byte_mir.interpret(crate, {}, "stock", wanted, seed),
                             dict(stage="interpreted MIR", executed=True, seed=seed, result=0, native=False,
                                  step_limit=byte_mir.STEP_LIMIT))
            for change, diagnostic in [("fault", "faulted"), ("status", "returned 1"), ("extra", "files"),
                                       ("missing", "files"), ("stdout", "byte 1"), ("stderr", "byte 0")]:
                with self.subTest(change=change):
                    self.assertRaisesRegex(ValueError, diagnostic, byte_mir.interpret, crate, {}, "stock", wanted, seed)

    def test_mir_cannot_change_while_the_interpreter_runs(self):
        compiler = self.root / "build/rattle"
        compiler.parent.mkdir()
        compiler.write_bytes(b"stock")
        crate = byte_strings.driver_library(self.root, "driver", b"fn main() {}", ["//wire"])
        selection = dict(command=["probe", "wire"], labels={"wire": "//wire"})
        plan = {"source_forms": {"support": {}}}
        with (patch.object(byte_mir, "completed", return_value=(None, lambda _: plan)),
              patch.object(byte_mir, "files", side_effect=[{"driver.rtm": "before"}, {"driver.rtm": "after"}]),
              patch.object(byte_mir.subprocess, "run"), patch.object(byte_mir, "interpret", return_value={})):
            with self.assertRaisesRegex(ValueError, "changed during interpretation"):
                byte_mir.check(crate, self.root, selection, execution=({}, 0))
