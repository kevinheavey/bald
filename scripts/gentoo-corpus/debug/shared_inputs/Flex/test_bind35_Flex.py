"""Offline JoinFlex controls. Optional public checks are described in binding35.md."""

import bz2
import csv
import io
import json
import os
import sys
import tarfile
import tempfile
import unittest
from argparse import Namespace
from collections import Counter
from contextlib import redirect_stderr
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

import bind35 as b
from bind35 import FLEX, READLINE, review_notices, review_owners, sha, validate

TARGET = "app-test/consumer-1-r2"
FLAGS = {"LICENSE": "MIT", "USE": "amd64", "RESTRICT": "", "CFLAGS": "-O0 -g", "CXXFLAGS": "-O0 -g"}
CACHE = os.environ.get("FLEX35_CACHE")
BASE = os.environ.get("FLEX35_BASE")
PILOT = os.environ.get("FLEX35_PILOT")
INDEX = os.environ.get("FLEX35_INDEX")


def save(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(obj if isinstance(obj, bytes) else json.dumps(obj, sort_keys=True).encode())
    return path


def aliases(report):
    for digest, obj in report["inputs"].items():
        for alias in obj["aliases"]:
            item = {"path": alias["path"], "sha256": digest, "size": obj["size"]}
            if alias["path"] != obj["installed_path"]:
                item["real"] = obj["installed_path"]
            if alias["symlinks"]:
                item["symlinks"] = alias["symlinks"]
            yield obj["owner"], item


class Batch:
    """Construct only temporary private-format records. No capture decisions."""

    def __init__(self, root, work, report):
        self.root = root
        self.work = work
        self.captures = root / "recaptured"
        self.folder = self.captures / TARGET.replace("/", "__")
        self.links = self.folder / "records/links-bfd"
        self.store = self.folder / "store"
        self.draft = root / "owners.json"
        self.csv = root / "candidates.csv"
        self.out = root / "supplement.json"
        self.flags = FLAGS.copy()
        self.packages = {
            o: dict(cpv=o, **b.expected_build(o, report["provenance"][o])) for o in b.BUILDS
        }
        self.installed = {
            "target": TARGET,
            "packages": list(self.packages.values()),
            "input_owners": {},
        }
        self.items = []
        for owner, item in aliases(report):
            self.items.append(item)
            for field in ("path", "real"):
                if field in item:
                    self.installed["input_owners"][item[field]] = owner
        self.rec = {
            "cwd": f"/var/tmp/portage/{TARGET}/work",
            "argv0": "ld",
            "args": ["main.o", "@opts"],
            "inputs": [{"path": "main.o", "sha256": "1" * 64, "size": 12}, *self.items],
            "response_files": [{"path": "opts", "sha256": "2" * 64, "size": 3}],
            "flavor": "bfd",
            "mode": "bfd",
            "exit": 0,
            "depfile": True,
            "output": "test,tool",
            "output_kind": "exec",
            "output_size": 42,
            "output_sha256": "3" * 64,
        }
        save(self.folder / "status", b"0\n")

    def blob(self, digest, compressed):
        return save(self.store / digest[:2] / (digest + ".zst"), compressed)

    def prepare(self, release=None, targets=(TARGET,)):
        save(self.folder / "effective.json", self.flags)
        save(self.folder / "records/installed.json", self.installed)
        self.record = save(self.links / "1.json", self.rec)
        self.digest = sha(self.record.read_bytes())
        if release:
            args = [
                "review_owners.py",
                "--captures",
                str(self.captures),
                "--cpv",
                TARGET,
                "--release-objects",
                str(release),
                "--out",
                str(self.draft),
            ]
            with patch.object(sys, "argv", args):
                review_owners.main()
            draft = b.parse(self.draft.read_bytes())
        else:
            draft, inventory = review_owners.scan(self.captures, targets)
            draft["release_matches"] = sorted({i["sha256"] for i in self.items})
            draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
            save(self.draft, draft)
        case = draft["packages"][TARGET]["candidates"][self.digest]
        with self.csv.open("w", newline="") as stream:
            writer = csv.writer(stream)
            writer.writerow(b.HEADER)
            writer.writerow([TARGET, case["case_id"], self.digest, "1.json", case["output"]])
        return draft

    def join(self, **kwargs):
        return b.bind(self.captures, self.draft, self.csv, self.work, **kwargs)

    def run(self):
        return b.main(
            [
                "--work",
                str(self.work),
                "--captures",
                str(self.captures),
                "--draft",
                str(self.draft),
                "--candidates",
                str(self.csv),
                "--out",
                str(self.out),
            ]
        )

    def review(self, result):
        # Only the test supplies the reviewer's selection lookup. Deliberately
        # leave target attribution open so unrelated gaps must survive the join.
        case = b.parse(self.draft.read_bytes())["packages"][TARGET]["candidates"][self.digest]
        packages = {TARGET: {"approved": {self.digest: {"input_owners": case["input_owners"]}}}}
        base = [{"cpv": cpv, "flags": self.packages[cpv]} for cpv in result["owners"]]
        return review_notices.review(
            Namespace(
                captures=self.captures,
                recipes=save(self.root / "recipes", [{"cpv": TARGET, "effective": self.flags}]),
                base_recipes=save(self.root / "base", base),
                public_part=None,
                sources=self.work,
                evidence=save(self.root / "merged", dict(result, packages=packages)),
                out=self.root / "notices",
            )
        )


class Local(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        work = root / "work"
        report = {"owners": {}, "provenance": {}, "inputs": {}}
        blobs = {}
        for cpv, name, license_name, restrict in (
            (FLEX, "libfl.a", "FLEX", "test"),
            (READLINE, "libreadline.so", "GPL-3+", ""),
        ):
            data = name.encode()
            pin = {"path": name + ".txt", "sha256": sha(data)}
            save(work / pin["path"], data)
            report["owners"][cpv] = {
                "license": license_name,
                "restrict": restrict,
                "exceptions": ["inspect terms"],
                "upstream": [pin],
                "texts": {license_name.rstrip("+"): pin},
            }
            report["provenance"][cpv] = {
                "license": license_name,
                "restrict": restrict,
                "use": "amd64",
                "files": [{"url": cpv + ".ebuild", "sha256": "a" * 64}],
            }
            path = "/usr/lib64/" + name
            links = [{"link": path, "target": name + ".8"}] if cpv == READLINE else []
            report["inputs"][sha(data)] = {
                "owner": cpv,
                "installed_path": path + (".8" if links else ""),
                "size": len(data),
                "aliases": [{"path": path, "symlinks": links, "response_file": False}],
            }
            blobs[sha(data)] = b.zstandard.compress(data)
        pin = save(work / "flex.json", report)
        self.enterContext(patch.object(b, "FLEX_SHA256", sha(pin.read_bytes())))
        self.batch = Batch(root, work, report)
        self.files = [self.batch.blob(d, data) for d, data in blobs.items()]

    def test_join_and_reviewer(self):
        x = self.batch
        x.prepare()
        self.assertEqual(x.run(), 0)
        self.assertEqual(x.out.stat().st_mode & 0o777, 0o600)
        result = b.parse(x.out.read_bytes())
        self.assertEqual(set(result["owners"]), {FLEX, READLINE})
        self.assertNotIn("env", result["targets"][TARGET])
        self.assertTrue(result["review_required"] and result["snapshot_checked"])
        self.assertNotIn("packages", result)
        self.assertNotIn("approved", result)
        self.assertEqual(result["owners"][READLINE]["restrict"], "")
        self.assertEqual(result["uses"][READLINE][0]["index"], 2)
        self.assertEqual(result["uses"][FLEX][0]["capture_sha256"], x.digest)
        self.assertTrue(all(o["redistributable"] is False for o in result["owners"].values()))
        draft = x.review(result)
        self.assertEqual(list(draft["uncovered"]), [TARGET])
        self.assertTrue(any("Missing private ebuild" in s for s in draft["warnings"]))
        self.assertTrue(any("installed Flex ebuild" in s for s in draft["warnings"]))
        self.assertTrue(draft["review_required"])
        self.assertFalse(any(o["redistributable"] for o in draft["owners"].values()))
        before = x.out.read_bytes()
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
            x.run()
        self.assertEqual(error.exception.code, 2)
        self.assertEqual(x.out.read_bytes(), before)

    def test_only_selected_occurrences(self):
        x = self.batch
        other = dict(x.rec, output="other", args=["another.o", "@opts"])
        save(x.links / "other.json", other)
        x.rec["inputs"].pop()
        x.prepare()
        self.assertEqual(set(x.join()["owners"]), {FLEX})
        x.rec["inputs"].pop()
        x.prepare()
        self.assertEqual(x.run(), 1)
        result = b.parse(x.out.read_bytes())
        self.assertFalse(result["owners"])
        self.assertEqual(result["uses"], {FLEX: [], READLINE: []})

    def test_mixed_batch_and_conflicting_installs(self):
        x = self.batch
        other = TARGET + "0"
        folder = x.captures / other.replace("/", "__")
        save(folder / "status", b"0")
        save(folder / "effective.json", x.flags)
        installed = deepcopy(x.installed)
        installed["target"] = other
        installed["packages"][0]["BUILD_TIME"] = "9999"
        save(folder / "records/installed.json", installed)
        save(folder / "records/links-bfd/2.json", dict(x.rec, cwd=f"/var/tmp/portage/{other}/work"))
        draft = x.prepare(targets=(TARGET, other))
        first = x.join()
        self.assertFalse(first["snapshot_checked"])
        self.assertEqual(set(first["owners"]), {FLEX, READLINE})
        [(digest, case)] = draft["packages"][other]["candidates"].items()
        with x.csv.open("a", newline="") as stream:
            csv.writer(stream).writerow([other, case["case_id"], digest, "2.json", case["output"]])
        both = x.join(store=x.store)
        self.assertTrue(both["snapshot_checked"])
        self.assertEqual(len(both["uses"][READLINE]), 2)
        self.assertEqual(set(both["owners"]), {READLINE})
        self.assertIn("BUILD_TIME", str(both["gaps"][FLEX]))

    def test_missing_owner_or_release_match(self):
        x = self.batch
        del x.installed["input_owners"][x.items[0]["path"]]
        x.prepare()
        result = x.join()
        self.assertNotIn(FLEX, result["owners"])
        self.assertIn("owner", str(result["gaps"][FLEX]))
        # The raw Readline entry remains, but the simulated release index lacks it.
        x.items.pop()
        x.prepare()
        result = x.join()
        self.assertFalse(result["owners"])
        self.assertIn("missing release match", result["gaps"][READLINE])

    def test_missing_restrict_is_not_empty(self):
        x = self.batch
        del x.packages[READLINE]["RESTRICT"]
        x.prepare()
        self.assertEqual(x.run(), 1)
        result = b.parse(x.out.read_bytes())
        self.assertNotIn("restrict", result["owners"][READLINE])
        self.assertIn("RESTRICT", str(result["gaps"][READLINE]))
        self.assertIn(f"{READLINE}: unknown RESTRICT", x.review(result)["issues"])

    def test_supplied_build_hashes(self):
        x = self.batch
        x.packages[FLEX].update(b.INSTALLED[FLEX])
        x.packages[FLEX]["environment_sha256"] = b.INSTALLED[FLEX]["build_environment_sha256"]
        x.prepare()
        first = x.join()
        self.assertEqual(first["targets"][TARGET]["installed"][FLEX]["hashes"], b.INSTALLED[FLEX])
        self.assertNotIn("Missing private ebuild", str(first["gaps"][FLEX]))
        x.packages[FLEX]["environment_sha256"] = "0" * 64
        x.prepare()
        self.assertEqual(set(x.join()["owners"]), {READLINE})
        del x.packages[READLINE]["BUILD_ID"]
        x.prepare()
        self.assertIn("BUILD_ID", str(x.join()["gaps"][READLINE]))

    def test_build_and_terms(self):
        x = self.batch
        for field in (
            *b.BUILDS[FLEX],
            *b.INSTALLED[FLEX],
            "EAPI",
            "CHOST",
            "CFLAGS",
            "CXXFLAGS",
            "repository",
            "LICENSE",
            "USE",
            "RESTRICT",
        ):
            with self.subTest(field=field), patch.dict(x.packages[FLEX], {field: "different"}):
                x.prepare()
                result = x.join()
                self.assertEqual(set(result["owners"]), {READLINE})
                self.assertIn(field, str(result["uses"][FLEX][0]["issues"]))
        for restriction in (None, " ", "fetch", "foo? ( mirror )", "bindist"):
            with (
                self.subTest(restriction=restriction),
                patch.dict(x.packages[READLINE], RESTRICT=restriction),
            ):
                x.prepare()
                self.assertNotIn(READLINE, x.join()["owners"])

    def test_provenance_mismatches(self):
        x = self.batch
        item = x.items[1]
        for change in (
            {"size": 1},
            {"sha256": "8" * 64},
            {"real": "/other"},
            {"symlinks": []},
            {"path": "//" + item["path"]},
            {"owner": FLEX},
        ):
            with self.subTest(change=change), patch.dict(item, change):
                x.prepare()
                self.assertNotIn(READLINE, x.join()["owners"])
        paths = x.installed["input_owners"]
        paths[item["real"]] = FLEX
        x.prepare()
        self.assertFalse(x.join()["owners"])
        paths[item["real"]] = paths[item["path"]] = READLINE + "0"
        x.packages[READLINE]["cpv"] = READLINE + "0"
        x.prepare()
        self.assertNotIn(READLINE, x.join()["owners"])

    def test_one_bad_use_withholds_whole_owner(self):
        x = self.batch
        item = deepcopy(x.items[1])
        x.rec["response_files"].append(item)
        x.rec["args"].append("@" + item["path"])
        x.prepare()
        result = x.join()
        self.assertEqual(set(result["owners"]), {FLEX})
        good, bad = result["uses"][READLINE]
        self.assertTrue(good["store_checked"])
        self.assertEqual(bad["group"], "response_files")
        self.assertTrue(bad["issues"])

    def test_store(self):
        x = self.batch
        x.prepare()
        shared = x.store.rename(x.root / "shared")
        self.assertEqual(x.run(), 1)
        result = b.parse(x.out.read_bytes())
        self.assertFalse(result["uses"][FLEX][0]["store_checked"])
        self.assertIn("Private store absent", str(result["owners"][FLEX]["exceptions"]))
        self.assertTrue(x.join(store=shared)["uses"][FLEX][0]["store_checked"])
        obj = shared / self.files[0].relative_to(x.store)
        raw = obj.read_bytes()
        for changed in (raw[:-1], raw + raw, b.zstandard.compress(b"wrong!!")):
            obj.write_bytes(changed)
            with self.assertRaises(ValueError):
                x.join(store=shared)

    def test_stage(self):
        x = self.batch
        x.prepare()
        path = x.work / "libfl.a.txt"
        path.write_bytes(b"edited")
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            x.join()
        path.unlink()
        path.symlink_to(x.work / "libreadline.so.txt")
        with self.assertRaisesRegex(ValueError, "unsafe file"):
            x.join()
        (x.work / "flex.json").write_bytes(b"{}")
        with self.assertRaisesRegex(ValueError, "flex.json"):
            x.join()

    def test_draft_and_capture_tampering(self):
        x = self.batch
        draft = x.prepare()
        case = draft["packages"][TARGET]["candidates"][x.digest]
        for part, change in (
            (draft, {"snapshot": "0" * 64}),
            (draft["owners"][FLEX], {"redistributable": True}),
            (draft["packages"][TARGET], {"approved": {x.digest: {}}}),
            (case, {"role": "shipped"}),
            (case, {"input_owners": {}}),
            (case, {"inputs": {}}),
        ):
            with self.subTest(change=change), patch.dict(part, change):
                save(x.draft, draft)
                with self.assertRaises(ValueError):
                    x.join()
        save(x.draft, draft)
        for path in (x.folder / "effective.json", x.links.parent / "installed.json", x.record):
            raw = path.read_bytes()
            path.write_bytes(raw + b"\n")
            with self.assertRaises(ValueError):
                x.join()
            path.write_bytes(raw)
        (x.links / "copy.json").symlink_to(x.record)
        with self.assertRaisesRegex(ValueError, "unsafe file"):
            x.join()

    def test_selection(self):
        x = self.batch
        x.prepare()
        csv_data = x.csv.read_bytes()
        for data in (
            csv_data.splitlines()[0],
            csv_data.replace(b"1.json", b"../1.json"),
            csv_data.replace(b"test,tool", b"other"),
            csv_data + csv_data.splitlines()[1],
            csv_data.replace(x.digest.encode(), b"0" * 64),
        ):
            x.csv.write_bytes(data)
            with self.assertRaises((ValueError, KeyError)):
                x.join()

    def test_debug_levels(self):
        x = self.batch
        for flags in ("-O0 -g3 -pipe", "-O2 -O0 -g2", "-O0 -g -g3"):
            with self.subTest(flags=flags):
                x.flags.update(CFLAGS=flags, CXXFLAGS=flags)
                x.prepare()
                self.assertEqual(set(x.join()["owners"]), {FLEX, READLINE})

    def test_wrong_consumer_or_build(self):
        x = self.batch
        for record, change in (
            (x.rec, {"cpv": TARGET + "0"}),
            (x.rec, {"cwd": x.rec["cwd"].replace(TARGET, TARGET + "0")}),
            (x.rec, {"env": {"PF": "wrong"}}),
            (x.rec, {"response_files": []}),
            (x.flags, {"CFLAGS": "-g -pipe -O2"}),
            (x.flags, {"CXXFLAGS": "-O0 -g -g0"}),
            (x.flags, {"CFLAGS": "-O0 -g1"}),
            (x.flags, {"USE": " "}),
            (x.flags, {"RESTRICT": "\0"}),
            (x.flags, {"RESTRICT": "bindist"}),
        ):
            with self.subTest(change=change), patch.dict(record, change):
                x.prepare()
                with self.assertRaises(ValueError):
                    x.join()
        x.prepare()
        save(x.folder / "status", b"1\n")
        with self.assertRaisesRegex(ValueError, "failed build"):
            x.join()


@unittest.skipUnless(CACHE, "set FLEX35_CACHE to the populated recover_flex.py cache")
class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import recover_flex

        directory = tempfile.TemporaryDirectory()
        cls.addClassCleanup(directory.cleanup)
        cls.root = Path(directory.name)
        cls.work = cls.root / "stage"
        cls.cache = Path(CACHE)
        recover_flex.recover(cls.cache, cls.work, True)
        cls.report = b.recovered(cls.work)

    def test_all_aliases_through_reviewers(self):
        x = Batch(self.root / "fixtures", self.work, self.report)
        for digest in self.report["inputs"]:
            x.blob(digest, (self.cache / (digest + ".zst")).read_bytes())
        x.prepare(self.cache / validate.PINS["release_files"]["objects.parquet"])
        self.assertEqual(x.run(), 0)
        result = b.parse(x.out.read_bytes())
        self.assertEqual({k: len(v) for k, v in result["uses"].items()}, {FLEX: 2, READLINE: 10})
        self.assertEqual(
            {row["path"] for uses in result["uses"].values() for row in uses},
            {item["path"] for _, item in aliases(self.report)},
        )
        review = x.review(result)
        self.assertEqual(list(review["uncovered"]), [TARGET])
        self.assertTrue(review["review_required"])
        for cpv in (FLEX, READLINE):
            self.assertIs(review["owners"][cpv]["redistributable"], False)
            self.assertEqual(len(review["owners"][cpv]["notices"]), 2)
        self.assertTrue(any("scanner skeleton" in s for s in review["warnings"]))
        self.assertTrue(any("GCC 15" in s for s in review["warnings"]))

    @unittest.skipUnless(BASE, "set FLEX35_BASE to the uncompressed base.tar")
    def test_runtime(self):
        import owner_paths

        self.assertEqual(validate.file_hash(Path(BASE)), validate.PINS["base_tar_sha256"])
        with tarfile.open(BASE, "r:") as archive:
            base = owner_paths.Base(archive)
            for owner in (FLEX, READLINE):
                recipe = self.report["provenance"][owner]
                flags = b.expected_build(owner, recipe)
                prefix = "/var/db/pkg/" + owner + "/"

                def read(name, prefix=prefix):
                    return archive.extractfile(base.members[prefix + name]).read()

                pf = owner.split("/")[1]
                ebuild = sha(read(pf + ".ebuild"))
                env = read("environment.bz2")
                self.assertEqual(ebuild, b.INSTALLED[owner]["ebuild_sha256"])
                self.assertEqual(sha(env), b.INSTALLED[owner]["build_environment_sha256"])
                tree = next(f for f in recipe["files"] if f["url"].endswith("/" + pf + ".ebuild"))
                self.assertEqual(tree["sha256"] == ebuild, owner == READLINE)
                saved = bz2.decompress(env).splitlines()
                archives = [
                    Path(f["url"]).name for f in recipe["files"] if "/distfiles/" in f["url"]
                ]
                self.assertEqual(len(archives), 2 if owner == FLEX else 7)
                self.assertIn(f'declare -x A="{" ".join(archives)}"'.encode(), saved)
                for key in ("LICENSE", "USE"):
                    self.assertIn(f'declare -x {key}="{flags[key]}"'.encode(), saved)
                self.assertIn(f'declare RESTRICT="{flags["RESTRICT"]}"'.encode(), saved)
                if owner == READLINE:
                    self.assertNotIn(prefix + "RESTRICT", base.members)
                    del flags["RESTRICT"]
                for field, expected in flags.items():
                    self.assertEqual(read(field).decode().strip(), expected, field)

            for digest, obj in self.report["inputs"].items():
                item = {"path": obj["installed_path"], "sha256": digest, "size": obj["size"]}
                observed = base.inspect(item["path"], item=item)
                self.assertEqual(observed["issues"], [])
                self.assertEqual(observed["owner"], obj["owner"])
            for owner, item in aliases(self.report):
                observed = base.inspect(item["path"], item=item)
                if "/15/" in item["path"]:
                    self.assertIn("missing or non-directory", str(observed["issues"]))
                else:
                    self.assertEqual(observed["owner"], owner, item["path"])

    @unittest.skipUnless(PILOT, "set FLEX35_PILOT to recovery-20261230/w001/part-01")
    def test_pilot_no_coverage(self):
        part = Path(PILOT)
        files = validate.PINS["release_files"]
        counts = validate.validate(
            part,
            "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd",
            self.cache / files["src/sources.parquet"],
            self.cache / files["objects.parquet"],
        )
        self.assertEqual(counts, {"packages": 2, "cases": 2, "objects": 20, "direct": 2})
        for case in validate.table(part, "invocations"):
            for item in case["inputs"]:
                self.assertFalse(b.affected(self.report, case["cpv"], item["owner"], item, {}))

    @unittest.skipUnless(INDEX, "set FLEX35_INDEX to the pinned invocation indexes")
    def test_public_debug_inputs(self):
        import case_duplicates

        _, *indexes = case_duplicates.pinned(Path(INDEX))
        self.assertEqual(len(indexes), 399)
        counts, unknown = Counter(), []
        ids, targets, parts = Counter(), set(), set()
        for path in indexes:
            for row in review_owners.pq.ParquetFile(path).iter_batches(
                columns=["cpv", "case_id", "inputs", "argv0", "args", "env", "cwd"]
            ):
                for case in row.to_pylist():
                    shared = False
                    for item in case["inputs"]:
                        if item["owner"] not in b.BUILDS:
                            continue
                        if item["owner"] == case["cpv"]:
                            counts["target"] += 1
                            continue
                        shared = True
                        obj = self.report["inputs"][item["sha256"]]
                        self.assertEqual(obj["owner"], item["owner"])
                        item["symlinks"] = b.parse(item["symlinks"] or "[]")
                        if item["real_path"]:
                            item["real"] = item["real_path"]
                        group = "response_files" if item["response_file"] else "inputs"
                        if b.input_issues(self.report, item["owner"], item, group):
                            unknown.append((case["case_id"], item["path"]))
                        else:
                            counts[obj["installed_path"]] += 1
                    if shared:
                        targets.add(case["cpv"])
                        parts.add(path)
                        identity = case_duplicates.evidence(case, True)
                        ids[identity["canonical"] == identity["published"]] += 1
        self.assertEqual((len(targets), len(parts)), (171, 87))
        self.assertEqual(ids, {True: 157, False: 113})
        self.assertEqual(
            counts,
            {
                "target": 84,
                "/usr/lib64/libfl.a": 20,
                "/usr/lib64/libreadline.so.8.3": 250,
                "/usr/lib64/libhistory.so.8.3": 11,
            },
        )
        self.assertEqual(unknown, [("b8b9b0553176ef76015658e6", "//usr/lib64/libreadline.so.8")])


if __name__ == "__main__":
    unittest.main()
