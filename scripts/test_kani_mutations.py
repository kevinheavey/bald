"""Selection and replay tests. No Kani installation needed."""

import io
import runpy
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from pathlib import Path
from threading import Barrier, Event
from unittest.mock import patch

from kani import MUTATION_SECONDS


runner = runpy.run_path(str(Path(__file__).with_name("kani-mutations.py")))
select = runner["select"]
success = "2 of 2 cover properties satisfied\nComplete - 1 successfully verified harnesses, 0 failures, 1 total."
failure = ('Failed Checks: assertion failed: correct\n File: "crates/pkg/src/proofs.rs", line 3, in h\n'
           'Complete - 0 successfully verified harnesses, 1 failures, 1 total.')


def fixture(name, harness):
    return runner["Case"](name, Path("input.rs"), Path("crates/pkg/src/proofs.rs"),
                          harness, "original", name, "correct")


class Mutations(unittest.TestCase):
    def setUp(self):
        self.a = fixture("LAY1", "a")
        self.b = fixture("LAY1.other", "b")
        self.c = fixture("LAY2", "a")
        self.cases = {x.name: x for x in (self.a, self.b, self.c)}

    def test_individual_or_whole_family(self):
        self.assertEqual(select(self.cases, ["LAY1"], True, 1, 1), [self.a])
        self.assertEqual(select(self.cases, ["LAY1", "LAY1.other"], False, 1, 1), [self.a, self.b])
        self.assertEqual(select(self.cases, ["LAY1.other"], False, 1, 1), [self.b])
        for names in ([], [""], ["invalid"], ["LAY1", "none"]):
            with self.assertRaises(ValueError):
                select(self.cases, names, True, 1, 1)

    def test_shards(self):
        for index, count in ((0, 1), (1, 0), (3, 2)):
            with self.assertRaises(ValueError):
                select(self.cases, [], False, index, count)
        shards = [select(self.cases, [], False, i, 3) for i in range(1, 4)]
        self.assertEqual(shards, [[self.a, self.c], [self.b], []])

    def test_shards_charge_one_baseline_per_harness(self):
        other = fixture("LAY3", "other")
        cases = {**self.cases, other.name: other}
        # Harness b costs 40 seconds. Both edits of a cost 30 together,
        # so that shard also receives the remaining 20-second group.
        with patch.dict(MUTATION_SECONDS, {"a": 10, "b": 20, "other": 10}):
            shards = [select(cases, [], False, i, 2) for i in (1, 2)]
        self.assertEqual(shards, [[self.b], [self.a, self.c, other]])

    def test_compositions_cover_distinct_harnesses_and_share_base(self):
        cases = runner["catalog"](runner["ROOT"])
        composed = [case for name, case in cases.items() if name.startswith("X")]
        self.assertEqual(len({(c.proof, c.harness) for c in composed}), 213)
        planner = runpy.run_path(str(Path(__file__).with_name("kani-changes.py")))
        selected = {"crates": planner["crates_with_proofs"](), "mutations": sorted(cases)}
        jobs = planner["matrix"](selected, cases)["include"]
        self.assertEqual(len(jobs), 18)
        for kind, names in selected.items():
            groups = [job["targets"].split() for job in jobs if job["kind"] == kind]
            self.assertCountEqual([name for group in groups for name in group], names)
            if kind == "mutations":
                for group in groups:
                    serial, shared = runner["parallel_batches"]([cases[name] for name in group])
                    batches = [serial, *shared]
                    self.assertCountEqual([case.name for batch in batches for case in batch], group)
                    if "X12" in group:
                        self.assertTrue(any({"PUB2.publish", "X12"} <= {c.name for c in batch} for batch in batches))

    def test_codeview_comparison_has_its_own_bound(self):
        cases = runner["catalog"](runner["ROOT"])
        with patch.object(subprocess, "run") as invoke:
            for name in ("X102", "X103"):
                runner["verify"](Path("."), {}, ["cargo", "kani"], cases[name])
                args = invoke.call_args.args[0]
                self.assertEqual("memcmp.0:9" in args, name == "X103")

    def test_gc_requires_discovered_loop_bounds(self):
        case = runner["catalog"](runner["ROOT"])["X14"]

        def verify(stdout):
            listing = subprocess.CompletedProcess([], 0, stdout)
            with patch.object(subprocess, "run", side_effect=[listing, success]) as invoke:
                result = runner["verify"](Path("."), {}, ["cargo", "kani"], case)
            return result, invoke.call_args.args[0]

        result, _ = verify("No loops")
        self.assertNotEqual(result.returncode, 0)
        result, args = verify("Loop id.2:\n  file lib.rs function drain_pre::go\n")
        self.assertEqual(result, success)
        self.assertIn("id.2:4", args)
        self.assertIn("--no-sat-preprocessor", args)

    def test_incomplete(self):
        self.assertTrue(runner["baseline"](0, success))
        self.assertFalse(runner["baseline"](0, success, required=3))
        self.assertTrue(runner["caught"](self.a, 1, failure))
        self.assertFalse(runner["baseline"](0, success.replace("2 of", "1 of")))
        self.assertFalse(runner["caught"](self.a, 1, failure.replace("correct", "wrong")))
        for message in ("Out of memory", "CBMC failed with status 6", "SIGKILL"):
            self.assertFalse(runner["baseline"](0, message + success))
            self.assertFalse(runner["caught"](self.a, 1, message + failure))

    def test_parallel_edits_have_private_sources_targets_and_baselines(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / self.a.source
            source.write_text("original")
            third = fixture("LAY3", "c")
            edits = {"a": [], "b": [], "c": []}
            roots = {}
            ready = Barrier(3, timeout=10)

            def verify(cmd, *, cwd, env, **kwargs):
                harness = cmd[cmd.index("--harness") + 1]
                self.assertEqual(roots.setdefault(harness, cwd), cwd)
                self.assertEqual(Path(env["CARGO_TARGET_DIR"]), cwd / "target")
                # All workers must see the clean tree, then their own
                # simultaneous edits of the same relative path.
                if len(edits[harness]) < 2:
                    ready.wait()
                value = (cwd / self.a.source).read_text()
                edits[harness].append(value)
                caught = value in {"LAY1", "LAY2", "LAY3"}
                return subprocess.CompletedProcess(cmd, int(caught), stdout=failure if caught else success)

            output = io.StringIO()
            with patch.object(subprocess, "run", verify), redirect_stdout(output), self.assertRaises(SystemExit):
                runner["run_cases"](root, [self.a, self.b, self.c, third], parallel=True)
            self.assertEqual(len(set(roots.values())), 3)
            self.assertEqual(edits, {"a": ["original", "LAY1", "LAY2"], "b": ["original", "LAY1.other"],
                                     "c": ["original", "LAY3"]})
            self.assertEqual(source.read_text(), "original")
            self.assertIn("Caught 3 of 4 mutations: LAY1 LAY2 LAY3", output.getvalue())
            self.assertIn("FAIL LAY1.other survived", output.getvalue())

    def test_first_free_worker_takes_the_next_whole_harness(self):
        cases = [fixture(name, name) for name in "abcde"]
        cases.append(fixture("e.other", "e"))
        ready = Barrier(3, timeout=10)
        finished = Event()
        roots = {}

        def replay(root, case, verified):
            roots[case.name] = root
            if case.name in "abc":
                ready.wait()
            if case.name in "ab":
                self.assertTrue(finished.wait(10))
            if case.name == "e.other":
                finished.set()

        costs = {"a": 100, "b": 90, "c": 80, "d": 40, "e": 10}
        parallel = runner["replay_parallel"]
        with tempfile.TemporaryDirectory() as directory, patch.dict(MUTATION_SECONDS, costs), \
                patch.dict(parallel.__globals__, replay=replay):
            results = parallel(Path(directory), list(reversed(cases)))
        self.assertCountEqual(results, [case.name for case in cases])
        self.assertEqual(len({roots[k] for k in "abc"}), 3)
        self.assertEqual({roots[k] for k in ("d", "e", "e.other")}, {roots["c"]})

    def test_serial_cases_and_single_harness_need_no_second_checkout(self):
        heavy = replace(self.c, proof=Path("crates/bald-response/src/proofs.rs"))
        batches = runner["parallel_batches"]
        serial, workers = batches([heavy, self.a, self.b])
        self.assertEqual(serial, [heavy])
        self.assertCountEqual(workers, [[self.a], [self.b]])
        for cases in ([heavy], [self.a, heavy], [self.a, self.c]):
            self.assertEqual(batches(cases), (cases, []))

    def test_large_compositions_run_outside_the_parallel_pool(self):
        cases = runner["catalog"](runner["ROOT"])
        large = [cases["X196"], cases["X213"]]
        serial, workers = runner["parallel_batches"]([self.a, *large, self.b])
        self.assertEqual(serial, large)
        self.assertCountEqual(workers, [[self.a], [self.b]])

    def test_replay_continues_and_restores(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / self.a.source
            source.write_text("original")
            edits = []

            def verify(cmd, **kwargs):
                edits.append(source.read_text())
                caught = edits[-1] in {"LAY1", "LAY2"}
                return subprocess.CompletedProcess(cmd, int(caught), stdout=failure if caught else success)

            output = io.StringIO()
            with patch.object(subprocess, "run", verify), redirect_stdout(output), self.assertRaises(SystemExit):
                runner["run_cases"](root, [self.a, self.b, self.c])
            self.assertEqual(edits, ["original", "LAY1", "original", "LAY1.other", "LAY2"])
            self.assertEqual(source.read_text(), "original")
            self.assertIn("Caught 2 of 3 mutations: LAY1 LAY2", output.getvalue())
            self.assertIn("FAIL LAY1.other survived", output.getvalue())


if __name__ == "__main__":
    unittest.main()
