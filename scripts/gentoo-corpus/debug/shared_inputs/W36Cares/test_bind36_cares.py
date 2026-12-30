"""Synthetic private snapshots for bind36.py. No real captures or review decisions."""

import csv
import json
import os
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr
from io import StringIO
from pathlib import Path
from unittest.mock import patch

import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_owners

import bind36 as bind
from bind36 import CPV, sha

CACHE = os.getenv("W36_CARES_CACHE")
WORK = os.getenv("W36_CARES_WORK")
TARGET = "test/consumer-1"
OTHER = "test/other-2"
ALIAS = "/usr/lib64/libcares.so"
REAL = ALIAS + ".2.19.8"
FLAGS = {
    "LICENSE": "MIT",
    "USE": "",
    "RESTRICT": "",
    "CFLAGS": "-O0 -g -pipe",
    "CXXFLAGS": "-O2 -O0 -g2 -pipe",
}


def save(path, value):
    data = json.dumps(value, sort_keys=True).encode()
    path.write_bytes(data)
    return sha(data)


def fixture(root):
    raw = b"synthetic library"
    digest = sha(raw)
    work = root / "work"
    work.mkdir()
    (work / "COPYING").write_bytes(b"example")
    evidence = {
        "base_tar_sha256": "e" * 64,
        "artifacts": {},
        "packages": {},
        "owners": {
            CPV: {
                "license": "MIT ISC",
                "restrict": "test",
                "exceptions": ["check notices"],
                "upstream": [{"path": "COPYING", "sha256": sha(b"example")}],
                "texts": {},
                "redistributable": False,
            }
        },
        "installed": {
            "flags": {
                "LICENSE": "MIT ISC",
                "RESTRICT": "test",
                "SLOT": "0/2",
                "USE": "amd64",
                "BUILD_TIME": "123",
                "BUILD_ID": "1",
            },
            "ebuild_sha256": "a" * 64,
            "build_environment_sha256": "b" * 64,
        },
        "shared_object": {"sha256": digest, "size": len(raw)},
        "aliases": {
            ALIAS: {
                "path": ALIAS,
                "real_path": REAL,
                "sha256": digest,
                "size": len(raw),
                "symlinks": [{"link": ALIAS, "target": Path(REAL).name}],
                "response_file": False,
            }
        },
    }
    return work, save(work / "evidence.json", evidence), zstandard.compress(raw)


def example(work, frame, root, target=TARGET):
    evidence = bind.recovered(work)
    folder = root / target.replace("/", "__")
    (folder / "records/links-bfd").mkdir(parents=True)
    (folder / "status").write_text("0\n")
    save(folder / "effective.json", FLAGS)
    inputs = [
        dict(
            path=a["path"],
            size=a["size"],
            sha256=a["sha256"],
            real=a["real_path"],
            symlinks=a["symlinks"],
        )
        for a in evidence["aliases"].values()
    ]
    owners = {p: CPV for i in inputs for p in (i["path"], i["real"], i["symlinks"][0]["link"])}
    installed = {
        "target": target,
        "input_owners": owners,
        "packages": [dict(cpv=CPV, **evidence["installed"]["flags"])],
    }
    rec = {
        "argv0": "ld",
        "args": ["consumer.o", "-lcares"],
        "output": "result,debug",
        "cwd": "/var/tmp/portage/" + target + "/work",
        "flavor": "bfd",
        "depfile": True,
        "inputs": [dict(path="consumer.o", sha256="c" * 64, size=12), *inputs],
        "output_kind": "exec",
        "output_size": 50,
        "output_sha256": "d" * 64,
        "exit": 0,
    }
    save(folder / "records/installed.json", installed)
    save(folder / "records/links-bfd/one.json", rec)
    digest = inputs[0]["sha256"]
    obj = folder / "store" / digest[:2] / (digest + ".zst")
    obj.parent.mkdir(parents=True)
    obj.write_bytes(frame)
    return folder, rec, installed, obj


def write_csv(path, draft, targets):
    with path.open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(bind.HEADER)
        for target in targets:
            for digest, row in draft["packages"][target]["candidates"].items():
                writer.writerow([target, row["case_id"], digest, row["record"], row["output"]])


class Private(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.work, pin, self.frame = fixture(self.root)
        self.enterContext(patch.object(bind, "EVIDENCE", pin))
        self.folder, self.record, self.inst, self.obj = example(self.work, self.frame, self.root)
        self.item = self.record["inputs"][1]
        self.draft = self.root / "draft.json"
        self.csv = self.root / "candidates.csv"
        self.out = self.root / "out.json"
        self.scan()

    def scan(self, targets=(TARGET,), selected=(TARGET,), release=True):
        save(self.folder / "records/installed.json", self.inst)
        save(self.folder / "records/links-bfd/one.json", self.record)
        draft, inventory = review_owners.scan(self.root, targets)
        draft["release_matches"] = [self.obj.stem] if release else []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.draft, draft)
        write_csv(self.csv, draft, selected)
        return draft

    def run_bind(self, store=None):
        return bind.bind(self.root, self.draft, self.csv, self.work, store)

    def cli(self):
        return bind.main(
            [
                "--captures",
                self.root.as_posix(),
                "--draft",
                str(self.draft),
                "--candidates",
                str(self.csv),
                "--work",
                str(self.work),
                "--out",
                str(self.out),
            ]
        )

    def withheld(self, reason):
        r = self.run_bind()
        self.assertFalse(r["owners"])
        self.assertIn(reason, " ".join(r["gaps"][CPV]))
        self.assertTrue(r["review_required"])

    def test_cli_and_exact_selection(self):
        self.assertEqual(self.cli(), 0)
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o600)
        r = json.loads(self.out.read_bytes())
        self.assertTrue(r["snapshot_checked"])
        self.assertTrue(r["review_required"])
        self.assertFalse(r["owners"][CPV]["redistributable"])
        self.assertIn("hashes absent", " ".join(r["owners"][CPV]["exceptions"]))
        self.assertNotIn("packages", r)
        (use,) = r["uses"][CPV]
        self.assertEqual((use["group"], use["index"], use["path"]), ("inputs", 1, ALIAS))
        self.assertTrue(use["store_checked"])
        self.assertEqual(
            use["capture_sha256"], sha((self.folder / "records/links-bfd/one.json").read_bytes())
        )
        self.assertEqual(r["draft_sha256"], sha(self.draft.read_bytes()))
        self.assertEqual(r["candidates_sha256"], sha(self.csv.read_bytes()))
        with redirect_stderr(StringIO()), self.assertRaises(SystemExit) as failed:
            self.cli()
        self.assertEqual(failed.exception.code, 2)
        self.assertEqual(json.loads(self.out.read_bytes()), r)

    def test_subset_and_duplicate_or_changed_selection(self):
        other, *_ = example(self.work, self.frame, self.root, OTHER)
        self.scan((TARGET, OTHER))
        other.rename(self.root / "omitted")
        self.assertFalse(self.run_bind()["snapshot_checked"])
        header, line = self.csv.read_text().splitlines()
        for bad in (
            header,
            header + "\n" + line + "\n" + line,
            header + "\n,",
            header + "\n" + line.replace("one.json", "../one.json"),
            header + "\n" + line.replace("result,debug", "other"),
            header + "\n" + line.replace("one.json", "missing.json"),
        ):
            with self.subTest(bad=bad), self.assertRaises((ValueError, OSError)):
                self.csv.write_text(bad)
                self.run_bind()

    def test_stale_evidence_and_redirected_files(self):
        notice = self.work / "COPYING"
        notice.write_text("modified")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            self.run_bind()
        notice.write_text("example")
        moved = self.root / "elsewhere"
        notice.rename(moved)
        notice.symlink_to(moved)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.run_bind()

    def test_stale_draft_or_capture(self):
        draft = self.scan()
        draft["owners"][CPV]["notices"] = ["invented"]
        save(self.draft, draft)
        with self.assertRaisesRegex(ValueError, "stale"):
            self.run_bind()
        self.scan()
        path = self.folder / "records/links-bfd/one.json"
        path.write_bytes(path.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "stale"):
            self.run_bind()
        self.scan()
        (self.folder / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "failed build"):
            self.run_bind()

    def test_capture_conditions(self):
        for flags in (
            dict(FLAGS, CFLAGS="-O0 -g -O2"),
            dict(FLAGS, RESTRICT="bindist"),
            dict(FLAGS, CXXFLAGS="-O0 -g -g0"),
            dict(FLAGS, PF="wrong-1"),
        ):
            with self.subTest(flags=flags), self.assertRaises(ValueError):
                save(self.folder / "effective.json", flags)
                self.scan()
                self.run_bind()
        save(self.folder / "effective.json", FLAGS)
        self.record["args"].append("@missing")
        self.scan()
        with self.assertRaisesRegex(ValueError, "response files"):
            self.run_bind()
        self.record["args"].pop()
        self.record["cwd"] = "/var/tmp/portage/test/consumer-10/work"
        self.scan()
        with self.assertRaisesRegex(ValueError, "cwd"):
            self.run_bind()

    def test_hash_aliases_and_wrong_build(self):
        row = self.inst["packages"][0]
        row.update(ebuild_sha256="a" * 64, environment_sha256="b" * 64)
        self.scan()
        self.assertEqual(self.run_bind()["gaps"][CPV], ["check notices"])
        for key in (
            "BUILD_TIME",
            "SLOT",
            "RESTRICT",
            "USE",
            "LICENSE",
            "ebuild_sha256",
            "environment_sha256",
            "build_environment_sha256",
        ):
            with self.subTest(key=key):
                original = row.copy()
                row[key] = "wrong"
                self.scan()
                self.withheld(key)
                row.clear()
                row.update(original)
        row.pop("RESTRICT")
        self.scan()
        self.withheld("RESTRICT")

    def test_mismatches_withhold_all(self):
        original = self.item.copy()
        for changes, reason in [
            ({"sha256": "0" * 64}, "digest"),
            ({"size": 111}, "size"),
            ({"owner": OTHER}, "owner"),
            ({"symlinks": []}, "symlink"),
            ({"real": "/usr/lib64/other.so"}, "resolution"),
            ({"path": "/usr/lib64//libcares.so"}, "unverified path"),
        ]:
            with self.subTest(changes=changes):
                self.item.clear()
                self.item.update(original, **changes)
                self.scan()
                self.withheld(reason)
        self.item.clear()
        self.item.update(original)
        self.scan(release=False)
        self.withheld("missing release match")
        self.inst["input_owners"].pop(REAL)
        self.scan()
        self.withheld("installed owner")
        self.inst["input_owners"] = {REAL: OTHER, ALIAS: OTHER}
        self.scan()
        self.withheld("owner")
        self.inst["input_owners"] = {REAL: CPV, ALIAS: CPV}
        second = dict(
            self.record,
            output="second",
            args=["second.o", "-lcares"],
            inputs=[dict(self.item, size=100)],
        )
        save(self.folder / "records/links-bfd/two.json", second)
        self.scan()
        self.withheld("entire selection")
        self.assertEqual(len(self.run_bind()["uses"][CPV]), 2)

    def test_cross_consumer_conflict_and_missing_owner(self):
        other, _, inst, _ = example(self.work, self.frame, self.root, OTHER)
        inst["packages"][0]["BUILD_TIME"] = "456"
        save(other / "records/installed.json", inst)
        self.scan((TARGET, OTHER), (TARGET, OTHER))
        r = self.run_bind()
        self.assertFalse(r["owners"])
        self.assertEqual({u["target"] for u in r["uses"][CPV]}, {TARGET, OTHER})
        self.assertIn("BUILD_TIME", " ".join(r["gaps"][CPV]))
        inst.update(packages=[], input_owners={})
        save(other / "records/installed.json", inst)
        self.scan((TARGET, OTHER), (OTHER,))
        self.withheld("unresolved or conflicting owner")
        # A direct contradiction on a raw link still matters when the
        # resolved object is assigned to the right package.
        self.inst["input_owners"][ALIAS] = OTHER
        self.scan()
        self.withheld("conflicting installed owner")

    def test_unrelated_and_response_file(self):
        self.record["inputs"].pop()
        self.scan()
        self.withheld("No selected")
        self.record.update(response_files=[self.item], args=["consumer.o", "@" + ALIAS])
        self.scan()
        self.withheld("response file")
        self.assertEqual(self.run_bind()["uses"][CPV][0]["group"], "response_files")

    def test_damaged_and_missing_store(self):
        self.obj.write_bytes(self.frame + zstandard.compress(b""))
        with self.assertRaisesRegex(ValueError, "extra frame"):
            self.run_bind()
        self.obj.write_bytes(zstandard.compress(b"wrong"))
        with self.assertRaisesRegex(ValueError, "store mismatch"):
            self.run_bind()
        self.obj.unlink()
        with self.assertRaises(FileNotFoundError):
            self.run_bind()
        self.obj.write_bytes(self.frame)
        shared = self.root / "shared"
        (self.folder / "store").rename(shared)
        self.assertEqual(self.cli(), 1)
        self.withheld("no private store")
        self.assertTrue(self.run_bind(shared)["uses"][CPV][0]["store_checked"])


@unittest.skipUnless(CACHE and WORK, "set W36_CARES_CACHE and W36_CARES_WORK for the public run")
class PublicCLI(unittest.TestCase):
    def test_real_draft_public_blob_all_five_paths(self):
        with tempfile.TemporaryDirectory() as d:
            root, work = Path(d), Path(WORK)
            raw = (Path(CACHE) / "data/00007.range").read_bytes()
            folder, rec, _, obj = example(work, raw[512:], root)
            draft, candidates, out = [root / name for name in ("draft.json", "ids.csv", "out.json")]
            subprocess.run(
                [
                    sys.executable,
                    "-B",
                    review_owners.__file__,
                    "--captures",
                    root,
                    "--cpv",
                    TARGET,
                    "--release-objects",
                    Path(CACHE) / "objects.parquet",
                    "--out",
                    draft,
                ],
                check=True,
            )
            original = json.loads(draft.read_bytes())
            self.assertEqual(original["release_matches"], [obj.stem])
            write_csv(candidates, original, [TARGET])
            command = [
                sys.executable,
                "-B",
                bind.__file__,
                "--captures",
                root,
                "--work",
                work,
                "--draft",
                draft,
                "--candidates",
                candidates,
                "--out",
                out,
            ]
            subprocess.run(command, check=True)
            result = json.loads(out.read_bytes())
            self.assertEqual(len(result["uses"][CPV]), 5)
            for row, item in zip(result["uses"][CPV], rec["inputs"][1:], strict=True):
                self.assertEqual(row["path"], item["path"])
                self.assertEqual(row["real"], REAL)
                self.assertTrue(row["store_checked"])
                self.assertEqual(row["issues"], [])
            self.assertFalse(result["owners"][CPV]["redistributable"])
            self.assertNotIn("packages", result)
            self.assertEqual(result["evidence_sha256"], bind.EVIDENCE)
            self.assertEqual(out.stat().st_mode & 0o777, 0o600)
            out.unlink()
            (folder / "records/installed.json").write_text("{}")
            attempt = subprocess.run(command, capture_output=True)
            self.assertEqual(attempt.returncode, 2)
            self.assertFalse(out.exists())
            self.assertNotIn(b"Traceback", attempt.stderr)


if __name__ == "__main__":
    unittest.main()
