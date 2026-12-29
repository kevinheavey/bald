"""Offline Capture12 checks. See binding.md for the optional public inputs.

Raw link records here are test fixtures. Neither public release contains the
private links or the installed snapshot for these nine debug builds.
"""

import argparse
import csv
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import bind_captures as binder
import review_notices
import review_owners

HERE = Path(__file__).resolve().parent
TARGET = "net-misc/puf-1.0.0-r2"
SECOND = "net-misc/ices-2.0.3"
OTHER = "test/outside-1"
BASE = "sys-libs/glibc-2.43-r7"
PORTAGE = "sys-apps/portage-3.0.83-r1"
LIB = "/lib64/libc.so.6"


def save(path, data):
    path.write_text(json.dumps(data, indent=1) + "\n", encoding="utf-8")


def csv_bytes(rows, header=binder.HEADER):
    stream = io.StringIO(newline="")
    csv.writer(stream).writerows([header, *rows])
    return stream.getvalue().encode()


class Captures(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name)
        self.args = argparse.Namespace(
            captures=root / "recaptured",
            candidates=root / "candidates.csv",
            draft=root / "draft.json",
            work=root / "work",
            out=root / "bound",
        )
        self.row = self.capture(TARGET, "puf-1.0.0.tar.gz", "GPL-2")
        self.pkg = self.args.captures / TARGET.replace("/", "__")
        self.links = self.pkg / "records/links-bfd"
        self.raw = self.links / self.row[3]
        self.draft()

    def capture(self, cpv, distfile, license, base=None):
        root = self.args.captures / cpv.replace("/", "__")
        folder = root / "records/links-bfd"
        folder.mkdir(parents=True, exist_ok=True)
        save(
            root / "effective.json", {"LICENSE": license, "RESTRICT": "", "A": distfile}
        )
        (root / "status").write_bytes(b"0\n")
        save(
            root / "records/installed.json",
            {
                "target": cpv,
                "packages": base
                or [
                    {"cpv": BASE, "LICENSE": "LGPL-2.1+"},
                    {"cpv": PORTAGE, "LICENSE": "GPL-2", "RESTRICT": "test"},
                ],
                "input_owners": {"/usr/lib64/libc.so.6": BASE},
            },
        )
        cat, pf = cpv.split("/")
        rec = {
            "argv0": "ld",
            "args": ["-o", "tool,1", "./main.o", "@./args"],
            "env": {"CATEGORY": cat, "PF": pf, "EBUILD_PHASE": "compile"},
            "cwd": f"/var/tmp/portage/{cpv}/work",
            "inputs": [
                {"path": "./main.o", "sha256": "1" * 64, "size": 3},
                {
                    "path": LIB,
                    "real": "/usr/lib64/libc.so.6",
                    "sha256": "2" * 64,
                    "size": 4,
                },
                {"path": "/etc/ld.so.conf", "sha256": "3" * 64, "size": 5},
            ],
            "response_files": [{"path": "./args", "sha256": "4" * 64, "size": 6}],
            "flavor": "bfd",
            "depfile": True,
            "exit": 0,
            "output_kind": "exec",
            "output": "tool,1",
            "output_sha256": "5" * 64,
            "output_size": 7,
        }
        save(folder / "probe.json", dict(rec, output="conftest"))
        return self.record(folder / "10-1.json", cpv, rec)

    def record(self, path, cpv, rec):
        save(path, rec)
        return [
            cpv,
            review_owners.dataset.case_id(rec),
            binder.sha(path.read_bytes()),
            path.name,
            rec["output"],
        ]

    def draft(self, *rows):
        rows = [self.row, *rows]
        self.args.candidates.write_bytes(csv_bytes(rows))
        self.data, inventory = review_owners.scan(
            self.args.captures, {r[0] for r in rows}
        )
        self.data["release_matches"] = []
        self.data["snapshot"] = binder.sha(
            json.dumps([self.data, inventory], sort_keys=True).encode()
        )
        save(self.args.draft, self.data)
        self.package = self.data["packages"][TARGET]


class Checks(Captures):
    def test_csv(self):
        row = self.row
        other = [OTHER, *row[1:]]
        self.assertEqual(
            binder.select(csv_bytes([other, row]), {TARGET}),
            {TARGET: {row[2]: dict(zip(binder.HEADER, row, strict=True))}},
        )
        for data in (
            csv_bytes([row], binder.HEADER[::-1]),
            csv_bytes([row[:-1]]),
            csv_bytes([row + ["extra"]]),
            csv_bytes([other]),
            csv_bytes([row, row]),
            csv_bytes([row, [TARGET, "0" * 24, *row[2:]]]),
            csv_bytes([row, [TARGET, row[1], "0" * 64, *row[3:]]]),
            csv_bytes([[TARGET, "bad", *row[2:]]]),
            csv_bytes([[*row[:2], "A" * 64, *row[3:]]]),
            csv_bytes([[*row[:3], "../10-1.json", row[4]]]),
        ):
            with self.subTest(data=data), self.assertRaises(ValueError):
                binder.select(data, {TARGET})

    def check(self, row=None):
        inst, _, inventory = binder.metadata(
            self.pkg, TARGET, self.package, {"path": "distfiles/33/puf-1.0.0.tar.gz"}
        )
        return binder.link(
            self.pkg,
            dict(zip(binder.HEADER, row or self.row, strict=True)),
            self.package["candidates"][self.row[2]],
            inst,
            inventory,
        )

    def test_raw_identity(self):
        self.check()
        for i, value in ((1, "a" * 24), (2, "b" * 64), (4, "different")):
            bad = self.row.copy()
            bad[i] = value
            with self.subTest(i=i), self.assertRaises(ValueError):
                self.check(bad)
        self.raw.write_bytes(self.raw.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            self.check()

    def test_record_filename(self):
        self.raw.rename(self.links / "other.json")
        with self.assertRaisesRegex(ValueError, "edited candidate"):
            self.check([*self.row[:3], "other.json", self.row[4]])
        self.raw.symlink_to("other.json")
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.check()

    def test_recomputed_owners(self):
        for field, bad in [
            ("input_owners", {"./main.o": TARGET, LIB: BASE}),
            ("inputs", {"./args": "b" * 64}),
            ("evidence", {}),
            ("case_id", "c" * 24),
            ("owners_reviewed", True),
            ("role", "shipped"),
        ]:
            self.draft()
            self.package["candidates"][self.row[2]][field] = bad
            with (
                self.subTest(field=field),
                self.assertRaisesRegex(ValueError, "edited candidate"),
            ):
                self.check()

    def test_wrong_package_or_unresolved_in_fresh_draft(self):
        rec = binder.parse(self.raw.read_bytes())
        for change in [
            {"cpv": SECOND},
            {"env": {"PF": "puf-1.0.0-r1"}},
            {"case_id": "e" * 24},
            {"cwd": f"/var/tmp/portage/{SECOND}/work"},
            {"env": {"EBUILD_PHASE": "configure"}},
            {"output_size": True},
            {"args": "wrong"},
            {"inputs": [dict(rec["inputs"][0], owner=BASE)]},
            {"input_owners": {"./main.o": BASE}},
            {"inputs": [*rec["inputs"], dict(rec["inputs"][0], size=10)]},
            {
                "response_files": [
                    {"path": "/tmp/no-owner", "sha256": "e" * 64, "size": 9}
                ]
            },
        ]:
            self.row = self.record(self.raw, TARGET, rec | change)
            self.draft()
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check()

    def test_metadata(self):
        for name in ("records/installed.json", "effective.json"):
            path = self.pkg / name
            data = path.read_bytes()
            path.write_bytes(data + b" ")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.check()
            path.write_bytes(data)
        path = self.pkg / "records/installed.json"
        inst = binder.parse(path.read_bytes())
        inst["packages"].append(
            {"cpv": TARGET, "LICENSE": "GPL-2", "RESTRICT": "mirror"}
        )
        save(path, inst)
        self.draft()
        with self.assertRaisesRegex(ValueError, "installed/effective"):
            self.check()

    def test_unpinned_work(self):
        self.args.work.mkdir()
        save(self.args.work / "evidence.json", {})
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            binder.run(self.args)
        self.assertFalse(self.args.out.exists())

    def test_duplicate_keys_and_mismatched_target(self):
        path = self.pkg / "records/installed.json"
        for data, reason in [
            (b'{"target":"a","target":"b"}', "duplicate key"),
            (
                json.dumps({"target": SECOND, "input_owners": {}}).encode(),
                "wrong installed",
            ),
        ]:
            path.write_bytes(data)
            self.package["installed_sha256"] = binder.sha(data)
            with (
                self.subTest(reason=reason),
                self.assertRaisesRegex(ValueError, reason),
            ):
                self.check()


@unittest.skipUnless(os.getenv("W32P12_CACHE"), "needs pinned extractor cache")
class Pinned(Captures):
    @classmethod
    def setUpClass(cls):
        import extract12

        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "review"
        extract12.build(Path(os.environ["W32P12_CACHE"]), cls.work)
        raw = (cls.work / "evidence.json").read_bytes()
        cls.extracted = binder.parse(raw)

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def read(self, name):
        return binder.parse((self.args.out / name).read_bytes())

    def review(self):
        out = self.args.out
        return review_notices.review(
            argparse.Namespace(
                recipes=out / "recipes.json",
                base_recipes=out / "base-recipes.json",
                sources=self.work / "sources",
                captures=self.args.captures,
                evidence=out / "evidence.json",
                public_part=None,
                out=self.root / "stage",
            )
        )

    def test_mixed_subset(self):
        rec = binder.parse(self.raw.read_bytes())
        rec.update(args=["-o", "two", "main.o"], output="two")
        extra = self.record(self.links / "two.json", TARGET, rec)
        self.record(
            self.links / "omit.json",
            TARGET,
            dict(rec, output="omit", args=["-o", "omit"]),
        )
        other = self.capture(OTHER, "other.tar", "MIT")
        omitted = self.capture(SECOND, "ices-2.0.3.tar.bz2", "GPL-2+")
        self.draft(other, extra, omitted)
        self.args.candidates.write_bytes(csv_bytes([other, self.row, extra]))
        (self.args.captures / OTHER.replace("/", "__")).rename(
            self.root / "unavailable"
        )
        binder.run(self.args)
        evidence, gaps = self.read("evidence.json"), self.read("gaps.json")
        self.assertTrue(evidence["review_required"])
        self.assertFalse(gaps["snapshot_checked"])
        self.assertIn(SECOND, gaps["unselected_targets"])
        self.assertEqual(list(evidence["packages"]), [TARGET])
        approved = evidence["packages"][TARGET]["approved"]
        self.assertEqual(set(approved), {self.row[2], extra[2]})
        for choice in approved.values():
            self.assertEqual(set(choice), {"input_owners"})
            self.assertEqual(choice["input_owners"]["./args"], TARGET)
            self.assertEqual(choice["input_owners"][LIB], BASE)
        self.assertEqual(gaps["unknown_restrict"], {BASE: [TARGET]})
        self.assertEqual(set(gaps["shared_owners"]), {BASE, PORTAGE})
        self.assertEqual(
            gaps["targets"][TARGET]["possible_generators"][extra[2]]["/etc/ld.so.conf"],
            [PORTAGE],
        )
        self.assertEqual(evidence["owners"][TARGET]["restrict"], "")
        self.assertNotIn("restrict", evidence["owners"][BASE])
        self.assertEqual(evidence["owners"][PORTAGE]["restrict"], "test")
        self.assertEqual(self.args.out.stat().st_mode & 0o777, 0o700)
        for path in self.args.out.iterdir():
            self.assertEqual(path.stat().st_mode & 0o777, 0o600)
        draft = self.review()
        self.assertTrue(draft["review_required"])
        self.assertEqual(
            draft["uncovered"][BASE], gaps["shared_owners"][BASE]["inputs"]
        )
        self.assertEqual(len(draft["uncovered"][BASE]), 2)
        self.assertTrue(
            all(issue.startswith((BASE, PORTAGE)) for issue in draft["issues"])
        )
        self.assertFalse(
            any(owner["redistributable"] for owner in draft["owners"].values())
        )
        with self.assertRaises(FileExistsError):
            binder.run(self.args)

    def test_response_only_owner(self):
        rec = binder.parse(self.raw.read_bytes())
        rec["response_files"].append(rec["inputs"].pop(1))
        self.row = self.record(self.raw, TARGET, rec)
        self.draft()
        binder.run(self.args)
        gap = self.read("gaps.json")["shared_owners"][BASE]
        self.assertEqual(gap["inputs"], [[TARGET, self.row[2], "response_files", LIB]])
        self.assertEqual(gap["inputs"], self.review()["uncovered"][BASE])

    def test_target_alone(self):
        rec = binder.parse(self.raw.read_bytes())
        rec["inputs"] = rec["inputs"][:1]
        self.row = self.record(self.raw, TARGET, rec)
        self.draft()
        binder.run(self.args)
        self.assertEqual(self.read("base-recipes.json"), [])
        self.assertEqual(self.read("gaps.json")["shared_owners"], {})
        draft = self.review()
        self.assertEqual(draft["issues"], [])
        self.assertTrue(draft["warnings"])
        self.assertFalse(draft["owners"][TARGET]["redistributable"])

    def reject(self, pattern):
        with self.assertRaisesRegex(ValueError, pattern):
            binder.run(self.args)
        self.assertFalse(self.args.out.exists())

    def test_restrictions_and_archive(self):
        path = self.pkg / "effective.json"
        flags = binder.parse(path.read_bytes())
        for change, reason in [
            ({"LICENSE": "GPL-2+"}, "LICENSE"),
            ({"A": "other.tar.gz"}, "effective A"),
            ({"RESTRICT": "foo? ( fetch )"}, "blocked RESTRICT"),
            ({"RESTRICT": "mirror"}, "blocked RESTRICT"),
            ({"RESTRICT": "bindist"}, "blocked RESTRICT"),
        ]:
            save(path, flags | change)
            self.draft()
            self.reject(reason)
        del flags["RESTRICT"]
        save(path, flags)
        self.draft()
        binder.run(self.args)
        self.assertIn(f"{TARGET}: unknown RESTRICT", self.review()["issues"])

    def test_draft_and_duplicate(self):
        self.data["owners"][BASE]["observations"][TARGET]["restrict"] = ""
        save(self.args.draft, self.data)
        self.reject("owner evidence")
        self.draft()
        self.data["snapshot"] = "0" * 64
        save(self.args.draft, self.data)
        self.reject("snapshot")
        self.draft()
        (self.links / "duplicate.json").write_bytes(self.raw.read_bytes())
        self.reject("duplicate record")

    def test_missing_or_edited_mixed_draft(self):
        foreign = self.capture(OTHER, "other.tar", "MIT")
        for reason, change in [
            ("absent", lambda: self.data["packages"].pop(TARGET)),
            ("unedited", lambda: self.package["approved"].update({"bad": {}})),
            (
                "owner evidence",
                lambda: self.data["owners"][BASE].update(redistributable=True),
            ),
            ("no draft candidate", lambda: self.package["candidates"].clear()),
            (
                "no draft candidate",
                lambda: self.package["excluded"].update({self.row[3]: {}}),
            ),
        ]:
            with self.subTest(reason=reason):
                self.draft(foreign)
                change()
                save(self.args.draft, self.data)
                self.reject(reason)

    def test_restricted_or_unlicensed_installed_owner(self):
        path = self.pkg / "records/installed.json"
        for change, reason in [
            ({"RESTRICT": "bindist"}, "blocked RESTRICT"),
            ({"LICENSE": ""}, "owner evidence"),
        ]:
            inst = binder.parse(path.read_bytes())
            inst["packages"][0].update(change)
            save(path, inst)
            self.draft()
            self.reject(reason)

    def test_conflicting_shared(self):
        extra = self.capture(SECOND, "ices-2.0.3.tar.bz2", "GPL-2+")
        path = self.args.captures / SECOND.replace("/", "__") / "records/installed.json"
        inst = binder.parse(path.read_bytes())
        inst["packages"][1]["RESTRICT"] = ""
        save(path, inst)
        self.draft(extra)
        self.reject("conflicting installed")

    def test_cross_target_owner(self):
        extra = self.capture(SECOND, "ices-2.0.3.tar.bz2", "GPL-2+")
        path = self.pkg / "records/installed.json"
        inst = binder.parse(path.read_bytes())
        inst["packages"].append({"cpv": SECOND, "LICENSE": "GPL-2+", "RESTRICT": ""})
        inst["input_owners"]["/usr/lib64/libc.so.6"] = SECOND
        save(path, inst)
        self.draft(extra)
        self.reject("cross-target owner")

    def test_bad_excerpt(self):
        path = (
            self.work
            / "sources"
            / self.extracted["owners"][TARGET]["upstream"][0]["path"]
        )
        self.addCleanup(path.write_bytes, path.read_bytes())
        path.write_bytes(b"changed")
        self.reject("SHA-256")

    @unittest.skipUnless(
        os.getenv("W32P12_PILOT"), "needs full pilot and both release indexes"
    )
    def test_pilot_and_cli(self):
        import extract12
        import pyarrow.parquet as pq
        import validate

        pilot = Path(os.environ["W32P12_PILOT"])
        index = Path(os.environ["W32P12_INDEX"])
        objects = Path(os.environ["W32P12_OBJECTS"])
        self.assertEqual(
            validate.validate(pilot, extract12.PART_SUM, index, objects),
            {"packages": 2, "cases": 2, "objects": 20, "direct": 2},
        )
        targets = extract12.TARGETS
        public = validate.table(pilot, "invocations")
        self.assertTrue({row["cpv"] for row in public}.isdisjoint(targets))
        # Published invocations have neither a raw JSON digest nor a private filename.
        with self.assertRaisesRegex(ValueError, "no wave32part12"):
            binder.select(
                csv_bytes(
                    [[r["cpv"], r["case_id"], "", "", r["output"]] for r in public]
                ),
                targets,
            )
        self.assertEqual(
            {
                (r["cpv"], r["file"], r["license"], r["size"], r["sha256"])
                for r in pq.read_table(index).to_pylist()
                if r["cpv"] in targets
            },
            {
                (c, t["archive"], t["license"], t["size"], t["sha256"])
                for c, t in targets.items()
            },
        )

        # Use the actual pilot's base flags. Keep the nine target links
        # explicitly local fixtures, never relabel a published invocation.
        base = [
            dict(cpv=r["cpv"], **r["flags"])
            for r in binder.parse((pilot / "base-recipes.json").read_bytes())
        ]
        rows = [
            self.capture(c, Path(t["archive"]).name, t["license"], base)
            for c, t in targets.items()
        ]
        self.args.candidates.write_bytes(csv_bytes(rows))
        self.args.draft = self.root / "cli-draft.json"
        command = [
            sys.executable,
            "-B",
            HERE.parents[1] / "review_owners.py",
            "--captures",
            self.args.captures,
            "--release-objects",
            objects,
            "--out",
            self.args.draft,
        ]
        for cpv in targets:
            command.extend(["--cpv", cpv])
        subprocess.run(command, check=True)
        command = [sys.executable, "-B", HERE / "bind_captures.py"]
        for key, value in vars(self.args).items():
            command.extend(["--" + key, value])
        subprocess.run(command, check=True)
        self.assertTrue(self.read("gaps.json")["snapshot_checked"])
        draft = self.review()
        self.assertTrue(all(i.startswith((BASE, PORTAGE)) for i in draft["issues"]))
        self.assertEqual(set(draft["uncovered"]), {PORTAGE, BASE})
        self.assertEqual(set(draft["owners"]), set(targets) | {BASE, PORTAGE})
        self.assertEqual(len(draft["files"]), 13)
        for name in ("GPL-2", "GPL-3", "LGPL-2.1"):
            path = f"notices/{name}.txt"
            self.assertEqual(
                (self.root / "stage" / path).read_bytes(), (pilot / path).read_bytes()
            )
        evidence = self.read("evidence.json")
        for cpv, info in self.extracted["owners"].items():
            notice = f"notices/{cpv.replace('/', '__')}.txt"
            self.assertIn(notice, draft["files"])
            self.assertEqual(evidence["owners"][cpv]["upstream"], info["upstream"])
            self.assertFalse(draft["owners"][cpv]["redistributable"])


if __name__ == "__main__":
    unittest.main()
