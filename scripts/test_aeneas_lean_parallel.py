#!/usr/bin/env python3
"""Scheduler tests independent of Lean and the generated proof tree."""

import contextlib
import importlib.util
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import threading
import time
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
        self.enterContext(patch.dict(os.environ, LEAN_PATH=""))
        self.enterContext(patch.object(parallel, "memory_limit", return_value=16384))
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

        def build(lean, flags, mod, lease):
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

        def build(lean, flags, mod, lease):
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

        def build(lean, flags, mod, lease):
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

        def build(lean, flags, mod, lease):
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

        def build(lean, flags, mod, lease):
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
        def build(lean, flags, mod, lease):
            raise FileNotFoundError("missing compiler")

        self.assertEqual(self.run_graph({"A": ""}, build), 1)
        self.assertIn("cannot run lean for A.lean: missing compiler", self.stderr.getvalue())

    def test_import_memory_backfill_and_oversized_progress(self):
        pair = threading.Barrier(2, timeout=5)
        order = []

        def build(lean, flags, mod, lease):
            order.append(mod)
            if mod in ("Base", "Light"):
                pair.wait()
            return mod, 0, ""

        # Base and Light fit together, but no two Lean importers do.
        # User inherits the library cost even without a direct import.
        sources = {"Base": "import Lean", "User": "import Base",
                   "Other": "import Lean", "Light": ""}
        wait = parallel.wait

        def check_cost(futures, **kwargs):
            active = list(futures.values())
            self.assertLessEqual(sum(768 if m == "Light" else 1792 for m in active), 2560)
            return wait(futures, **kwargs)

        with (patch.object(parallel, "memory_limit", return_value=2560),
              patch.object(parallel, "wait", check_cost)):
            self.assertEqual(self.run_graph(sources, build), 0)
        self.assertCountEqual(order[:2], ["Base", "Light"])
        self.assertCountEqual(order[2:], ["Other", "User"])
        with patch.object(parallel, "memory_limit", return_value=1):
            self.assertEqual(self.run_graph({"Big": "import Aeneas"}, build), 0)
        self.assertEqual(order[-1], "Big")


@unittest.skipUnless(sys.platform == "linux", "Linux build leases")
class SharedBudgetTests(unittest.TestCase):
    def setUp(self):
        self.root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.compiler = self.root / "compiler"
        self.compiler.write_text(f"#!{sys.executable}\n" + """
from pathlib import Path
import sys
import time

name = Path(sys.argv[-1]).stem
Path(name + ".started").touch()
for _ in range(1000):
    if Path(name + ".go").exists():
        print(name, flush=True)
        sys.exit(7 if name == "Fail" else 0)
    time.sleep(.01)
sys.exit(90)
""")
        self.compiler.chmod(0o700)

    def launch(self, stage, name, budget=1):
        stage.mkdir(parents=True, exist_ok=True)
        (stage / f"{name}.lean").write_text("import Lean" if budget == 1 else "")
        shared = stage.parent / "reference" if stage.name == "windows" else stage.parent
        env = dict(os.environ, LEAN_PATH=f"{stage}:{shared}", BALD_LEAN_MEMORY_MIB=str(budget))
        proc = subprocess.Popen([sys.executable, parallel.__file__, "--lean", self.compiler, name],
                                env=env, cwd=stage, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.addCleanup(proc.communicate, timeout=15)
        return proc

    def started(self, stage, name):
        for _ in range(500):
            if (stage / f"{name}.started").exists():
                return
            time.sleep(.01)
        self.fail(f"{name} did not start")

    def test_failure_releases_capacity_and_builds_are_independent(self):
        a, b = self.root / "one/driver", self.root / "one/windows"
        other = self.root / "two/driver"
        first = self.launch(a, "Fail")
        self.started(a, "Fail")
        second = self.launch(b, "Second")
        independent = self.launch(other, "Other")
        self.started(other, "Other")
        self.assertFalse((b / "Second.started").exists())
        (other / "Other.go").touch()
        self.assertEqual(independent.wait(timeout=5), 0)
        (a / "Fail.go").touch()
        self.assertEqual(first.communicate(timeout=5), ("Fail\n", "lean failed for Fail.lean (exit 7):\nFail\n"))
        self.assertEqual(first.returncode, 1)
        self.started(b, "Second")
        (b / "Second.go").touch()
        self.assertEqual(second.wait(timeout=5), 0)

    def test_orphan_holds_lease_until_exit(self):
        a, b = self.root / "driver", self.root / "windows"
        first = self.launch(a, "First")
        self.started(a, "First")
        first.kill()
        first.wait(timeout=5)
        second = self.launch(b, "Second")
        for _ in range(500):
            if list((self.root / ".aeneas-memory").glob("lease_-*")):
                break
            self.assertFalse((b / "Second.started").exists())
            time.sleep(.01)
        else:
            self.fail("no waiter")
        (a / "First.go").touch()
        self.started(b, "Second")
        (b / "Second.go").touch()
        self.assertEqual(second.wait(timeout=5), 0)
        self.assertEqual(list((self.root / ".aeneas-memory").iterdir()), [])

    def test_old_waiter_gets_priority_over_backfill(self):
        with (patch.object(parallel, "build_directory", return_value=self.root),
              patch.object(time, "monotonic_ns", return_value=100) as clock):
            first, second = parallel.Budget(), parallel.Budget()
            with first.admission(0):
                first.waiting(True)
            with second.admission(0) as used:
                self.assertEqual(used, 0)
            clock.return_value += 10**9
            with second.admission(0) as used:
                self.assertIsNone(used)
                second.waiting(True)
            with first.admission(0) as used:
                self.assertEqual(used, 0)
                first.waiting(False)
            with second.admission(0) as used:
                self.assertEqual(used, 0)
                second.waiting(False)

    def test_room_for_both(self):
        a, b = self.root / "driver", self.root / "windows"
        first = self.launch(a, "First", 4096)
        second = self.launch(b, "Second", 4096)
        self.started(a, "First")
        self.started(b, "Second")
        for stage, name in [(a, "First"), (b, "Second")]:
            (stage / f"{name}.go").touch()
        self.assertEqual(first.wait(timeout=5), 0)
        self.assertEqual(second.wait(timeout=5), 0)


if __name__ == "__main__":
    unittest.main()
