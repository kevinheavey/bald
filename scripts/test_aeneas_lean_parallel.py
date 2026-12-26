#!/usr/bin/env python3
"""Scheduler tests independent of Lean and the generated proof tree."""

import contextlib
import importlib.util
import io
from pathlib import Path
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location("parallel", Path(__file__).with_name("aeneas-lean-parallel.py"))
parallel = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parallel)


class SchedulerTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name)
        self.log = self.root / "log"
        self.log.write_text("previous\n")
        self.stdout = io.StringIO()
        self.stderr = io.StringIO()

    def run_graph(self, sources, build, *options):
        for mod, source in sources.items():
            path = self.root / f"{mod}.lean"
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)
        args = ["parallel", "--lean", "lean", "--log", str(self.log), *options, *sources]
        with (patch.object(sys, "argv", args), patch.object(parallel, "build_one", build),
              patch.object(parallel, "Path", self.root.joinpath),
              contextlib.redirect_stdout(self.stdout), contextlib.redirect_stderr(self.stderr)):
            return parallel.main()

    def test_import_candidates(self):
        source = (
            "import First\n"
            "  public\tmeta import Second.Child -- import Ignored\n"
            "def important := \"import FalsePositive\"\n"
            "-- import Comment\n"
            "imported Invalid\n"
            "import\n"
            "x" + "y" * 100000 + "\n"
            "\tmeta import Last"
        )
        self.assertEqual(list(parallel.imports(source)), ["First", "Second.Child", "Last"])

    def test_expensive_branch_and_join(self):
        order = []

        def build(lean, flags, mod):
            order.append(mod)
            return mod, 0, mod + "\n"

        sources = {"Small": "", "Join": "import Small\nimport Large",
                   "Large": "public meta import Dir.Base\nimport Dir.Base\n" + "x" * 30000,
                   "Dir/Base": "", "Other": ""}
        self.assertEqual(self.run_graph(sources, build, "--jobs", "1"), 0)
        self.assertEqual(order, ["Dir/Base", "Large", "Small", "Join", "Other"])
        expected = "".join(mod + "\n" for mod in sources)
        self.assertEqual(self.stdout.getvalue(), expected)
        self.assertEqual(self.log.read_text(), "previous\n" + expected)

    def test_control_tables_do_not_delay_proof_chain(self):
        order = []

        def build(lean, flags, mod):
            order.append(mod)
            return mod, 0, ""

        header = "-- Normal control flow extracted by Aeneas from Charon ULLBC.\n"
        sources = {
            "SmallTable": header + "x" * 20000,
            "LargeTable": header + "x" * 40000,
            "Start": "",
            "Proof": "import Start\n" + "x" * 10000,
            "Join": "import Proof\nimport LargeTable\nimport SmallTable",
        }
        self.assertEqual(self.run_graph(sources, build, "--jobs", "1"), 0)
        self.assertEqual(order, ["Start", "Proof", "LargeTable", "SmallTable", "Join"])

    def test_cost_can_outweigh_depth_across_queues(self):
        order = []

        def build(lean, flags, mod):
            order.append(mod)
            return mod, 0, ""

        sources = {"A": "", "B": "import A", "C": "import B",
                   "Start": "", "Big": "import Start\n" + "x" * 30000}
        self.assertEqual(self.run_graph(sources, build, "--jobs", "1", "--heavy", "Big"), 0)
        self.assertEqual(order, ["Start", "Big", "A", "B", "C"])

    def test_heavy_exclusion_with_light_backfill(self):
        pair = threading.Barrier(2, timeout=5)
        exclusive = threading.Lock()
        order = []

        def build(lean, flags, mod):
            order.append(mod)
            if mod == "Light":
                pair.wait()
            else:
                self.assertTrue(exclusive.acquire(blocking=False))
                if mod == "A":
                    pair.wait()
                exclusive.release()
            return mod, 0, ""

        sources = dict.fromkeys(["A", "B", "Light"], "")
        self.assertEqual(self.run_graph(sources, build, "--jobs", "2", "--heavy", "A", "--heavy", "B"), 0)
        self.assertCountEqual(order[:2], ["A", "Light"])
        self.assertEqual(order[2:], ["B"])

    def test_rejections_before_build(self):
        def unexpected(*args):
            self.fail("unexpected build")

        self.assertEqual(self.run_graph({"A": ""}, unexpected, "--heavy", "B"), 1)
        self.assertIn("no listed module", self.stderr.getvalue())
        self.assertEqual(self.run_graph({"A": "import B", "B": "import A", "C": ""}, unexpected), 1)
        self.assertIn("dependency cycle", self.stderr.getvalue())

    def test_failures_drain_in_input_order_and_stop_dispatch(self):
        # Both workers start. Make the second failure visible to the scheduler first.
        started = threading.Barrier(2, timeout=5)
        release = threading.Event()
        wait = parallel.wait

        def finish_second_first(futures, **kwargs):
            result = wait(futures, **kwargs)
            release.set()
            return result

        def build(lean, flags, mod):
            self.assertIn(mod, ("A", "B"))
            started.wait()
            if mod == "A":
                self.assertTrue(release.wait(timeout=5))
            return mod, 7, mod + "\n"

        with patch.object(parallel, "wait", finish_second_first):
            sources = {"A": "", "B": "", "Queued": "", "User": "import A"}
            self.assertEqual(self.run_graph(sources, build, "--jobs", "2"), 1)
        self.assertEqual(self.stderr.getvalue(), "lean failed for A.lean (exit 7):\nA\n"
                                                 "lean failed for B.lean (exit 7):\nB\n")
        self.assertEqual(self.stdout.getvalue(), "A\nB\n")
        self.assertEqual(self.log.read_text(), "previous\nA\nB\n")

    def test_launch_error(self):
        def build(lean, flags, mod):
            raise FileNotFoundError("missing compiler")

        self.assertEqual(self.run_graph({"A": ""}, build), 1)
        self.assertIn("cannot run lean for A.lean: missing compiler", self.stderr.getvalue())


if __name__ == "__main__":
    unittest.main()
