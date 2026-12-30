"""Small offline coordinator and publication tests. No Docker or Hub credentials."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import shutil
import sys
from pathlib import Path
import subprocess
import tempfile
from threading import Barrier
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

import pyarrow.parquet as pq

import coordinator as c
import plan
import publish_debug as pub
import restore_worker
import select_debug as selection


class Production(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.queue = self.root / "plan"
        self.output = self.root / "attempts"
        csv = self.root / "plan.csv"
        plan.write_csv(csv, [dict(cpv=f"dev-libs/pkg-{i}", cp="dev-libs/pkg", links=1, shipped=1,
                                  seconds=1, bytes=7, files=1, license="MIT", restrict="", tree_commit=plan.TREE)
                             for i in range(1, 5)])
        plan.plan(SimpleNamespace(workers=2, out=self.queue, csv=csv, revision="a"*40))

    def test_select(self):
        cpvs = ["cat/name-" + str(i) for i in range(5)]
        def inputs(root, name, columns):
            if name == "packages.parquet":
                return [dict(cpv=cpv, build_ok=i != 4) for i, cpv in enumerate(cpvs)]
            return [dict(cpv=cpv, role="configure-probe" if i == 2 else "shipped",
                         exit=int(i == 3), output="prog") for i, cpv in enumerate(cpvs)]
        with (self.root / "queue.jsonl").open("w") as f:
            for cpv in cpvs:
                print(json.dumps(dict(cpv=cpv, source="indexed", debug_roles={}, shards=[])), file=f)
        with patch.object(selection, "release", inputs), patch.object(
                selection, "source_index", return_value={cpvs[0]: {"pkg": {"size": 7}}}):
            rows = list(selection.candidates(None, self.root, {cpvs[1]}))
        self.assertEqual(rows, [dict(cpv=cpvs[0], links=1, shipped=1, bytes=7, files=1)])

    def test_concurrent_lanes_and_retry(self):
        barrier = Barrier(2, timeout=10)
        def run(job, path):
            self.assertEqual(job["revision"], "a"*40)
            barrier.wait()
            if job["worker"] == "w001":
                raise subprocess.CalledProcessError(1, "build")
        with ThreadPoolExecutor(2) as pool:
            failures = list(pool.map(lambda w: c.dispatch(self.queue, w, self.output, run, 1),
                                     ["w001", "w002"]))
        self.assertEqual(failures, [1, 0])
        first = c.checkpoint(self.queue, "w001", "status")[0]
        self.assertEqual(first["state"], "failed")
        c.checkpoint(self.queue, "w001", "retry", first)
        self.assertEqual(c.dispatch(self.queue, "w001", self.output, lambda *args: None, 3), 0)
        self.assertEqual(c.checkpoint(self.queue, "w001", "status")[0]["attempt"], 2)
        self.assertEqual(len(list(self.output.rglob("claim.json"))), 4)

    def test_partial_attempt_is_not_reclaimed(self):
        with self.assertRaises(OSError):
            c.dispatch(self.queue, "w001", self.output, Mock(side_effect=OSError()), 2)
        self.assertEqual(c.checkpoint(self.queue, "w001", "resume")["attempt"], 1)
        with self.assertRaises(ValueError):
            c.dispatch(self.queue, "w001", self.output, Mock(), 1)

    def test_seed(self):
        job = c.checkpoint(self.queue, "w001", "claim")
        sha = hashlib.sha256(b"archive").hexdigest()
        sources = {job["cpv"]: {"a.tar": dict(sha256=sha, size=7)}}
        (self.root / sha).write_bytes(b"archive")
        dest = self.root / "seed"
        c.seed(job, sources, dest, self.root, True)
        self.assertEqual((dest / "packages").read_text().strip(), job["cpv"])
        self.assertEqual((dest / "distfiles/a.tar").read_bytes(), b"archive")
        (self.root / sha).write_bytes(b"changed")
        with self.assertRaises(ValueError):
            c.seed(job, sources, self.root / "new", self.root, True)

    def test_replay_review(self):
        case = dict(status="identical", exit=0, actual="a"*64, reference="a"*64,
                    gcc_lto=None, capture_sha256="b"*64)
        report = dict(cpv="cat/example-1", ok=True, evidence={"example": case})
        row, = c.review_rows(report, report["cpv"])
        self.assertEqual(row["capture_sha256"], "b"*64)
        for changes in (dict(exit=1), dict(actual="e"*64), dict(gcc_lto="ran")):
            with self.assertRaises(ValueError):
                c.review_rows(dict(report, evidence={"case": dict(case, **changes)}), report["cpv"])

    @unittest.skipUnless(os.getenv("DEBUG_WORK"), "needs the verified example, demo and extracted base")
    def test_nested_replay(self):
        # Exercise the actual nested sandbox. These reconstructed records and
        # synthetic status files are test inputs only, never production evidence.
        work = Path(os.environ["DEBUG_WORK"])
        example = work / "example"
        recipes = {r["cpv"]: r["effective"] for r in json.loads((example / "recipes.json").read_bytes())}
        cases = pq.read_table(example / "invocations.parquet").to_pylist()
        self.assertEqual(len(cases), 2)
        for case in cases:
            cpv = case["cpv"]
            root = self.root / cpv
            links = root / "records/links-bfd"
            links.mkdir(parents=True)
            (root / "records/installed.json").write_text(json.dumps({"target": cpv}))
            (root / "status").write_text("0")
            (root / "effective.json").write_text(json.dumps(recipes[cpv]))
            raw = json.loads((work / "demo/cases" / (case["case_id"] + ".json")).read_bytes())
            raw.update({k: case[k] for k in ("output_kind", "output_size")})
            data = json.dumps(raw).encode()
            (links / "record.json").write_bytes(data)
            shutil.copytree(work / "demo/store", root / "store")
            run = subprocess.run([sys.executable, "-I", c.HERE / "check_capture.py", "--base", work / "base",
                                  "--corpus", root, "--cpv", cpv], capture_output=True)
            self.assertEqual(run.returncode, 0, (run.stdout, run.stderr))
            row, = c.review_rows(json.loads(run.stdout), cpv)
            self.assertEqual(row["capture_sha256"], hashlib.sha256(data).hexdigest())
            self.assertEqual(row["output_sha256"], case["output_sha256"])

    def test_bad_manifest_leaves_no_worker(self):
        def corrupt(url, path):
            path.write_text("invalid")
        with self.assertRaises(ValueError):
            restore_worker.restore("wave", self.output, corrupt)
        self.assertFalse(self.output.exists())

    def test_publish_is_explicit_and_pinned(self):
        args = SimpleNamespace(publish=False, shard=self.root, expected_upstream="b"*40,
                               destination="gentoo-debug/recovery-20261230/w001/part-01", published=None)
        path = self.root / "summary.json"
        path.write_bytes(b"{}")
        (self.root / "unlisted.log").write_text("private")
        remote = args.destination + "/summary.json"
        result = dict(files={remote: dict(sha256=hashlib.sha256(b"{}").hexdigest())})
        commit = Mock(return_value="c"*40)
        with patch.object(pub.publication, "plan", return_value=result) as check:
            pub.publish(args, commit)
            commit.assert_not_called()
            args.publish = True
            pub.publish(args, commit)
            commit.assert_called_once_with([(remote, path)], "b"*40, args.destination)
            self.assertEqual(check.call_count, 3)
            self.assertEqual(args.published, "c"*40)
            path.write_bytes(b"edited")
            with self.assertRaises(ValueError):
                pub.publish(args, commit)
            self.assertEqual(commit.call_count, 1)


if __name__ == "__main__":
    unittest.main()
