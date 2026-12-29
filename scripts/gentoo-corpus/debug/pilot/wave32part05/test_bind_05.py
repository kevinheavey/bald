"""Offline capture fixtures and optional tests against the real public inputs."""

import csv
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path

import bind_captures as bind

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
TARGETS = {r["cpv"]: r for r in bind.checked(HERE / "targets.json", bind.TARGETS_SHA256)}
FIRST, SECOND = list(TARGETS)[:2]
OTHER = "app-admin/fetchlog-1.6"
BASE = "sys-libs/glibc-2.43-r7"


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def load(path):
    return json.loads(path.read_bytes())


class Batch(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.captures = self.root / "recaptured"
        self.draft = self.root / "draft.json"
        self.csv = self.root / "candidates.csv"
        self.work = self.root / "extracted"
        self.out = self.root / "binding"
        self.argv = [
            "--captures",
            str(self.captures),
            "--draft",
            str(self.draft),
            "--candidates",
            str(self.csv),
            "--work",
            str(self.work),
            "--out",
            str(self.out),
        ]
        self.folder = self.package(FIRST)
        self.links = self.folder / "records/links-bfd"
        self.record = self.links / "1.json"
        self.installed = self.folder / "records/installed.json"
        self.effective = self.folder / "effective.json"
        self.draft_for(FIRST)

    def package(self, cpv):
        # Interface fixtures only. Never use a published case as a private capture.
        folder = self.captures / cpv.replace("/", "__")
        links = folder / "records/links-bfd"
        links.mkdir(parents=True)
        row = TARGETS.get(cpv, {"license": "GPL-2+", "file": "other.tar.gz"})
        save(
            folder / "effective.json",
            {
                "A": Path(row["file"]).name,
                "LICENSE": row["license"],
                "RESTRICT": "",
            },
        )
        save(
            folder / "records/installed.json",
            {
                "target": cpv,
                "packages": [{"cpv": BASE, "LICENSE": "LGPL-2.1+"}],
                "input_owners": {"/usr/lib64/libc.so": BASE, "/usr/share/options": BASE},
            },
        )
        cat, pf = cpv.split("/")
        record = {
            "argv0": "ld",
            "args": ["@./args", "@/usr/share/options", "-o", "fixture,one"],
            "env": {"CATEGORY": cat, "PF": pf, "LD_RUN_PATH": "/example"},
            "cwd": f"/var/tmp/portage/{cpv}/work/src",
            "inputs": [
                {"path": "main.o", "sha256": "a" * 64, "size": 3},
                {
                    "path": "/lib64/libc.so",
                    "real": "/usr/lib64/libc.so",
                    "sha256": "b" * 64,
                    "size": 4,
                },
            ],
            "response_files": [
                {"path": "./args", "sha256": "c" * 64, "size": 1},
                {"path": "/usr/share/options", "sha256": "d" * 64, "size": 1},
            ],
            "exit": 0,
            "depfile": True,
            "flavor": "bfd",
            "output": "fixture,one",
            "output_kind": "dyn",
            "output_size": 7,
            "output_sha256": "f" * 64,
        }
        save(links / "1.json", record)
        save(links / "probe.json", dict(record, output="conftest"))
        return folder

    def draft_for(self, *targets):
        draft, inventory = bind.review.scan(self.captures, targets)
        draft["release_matches"] = []
        draft["snapshot"] = bind.sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.draft, draft)
        self.rows = self.candidates(draft)
        self.select(self.rows)
        return draft

    def candidates(self, draft):
        return [
            [cpv, case["case_id"], digest, case["record"], case["output"]]
            for cpv, package in draft["packages"].items()
            for digest, case in package["candidates"].items()
        ]

    def select(self, rows):
        with self.csv.open("w", newline="") as stream:
            writer = csv.writer(stream)
            writer.writerow(["cpv", "case_id", "capture_sha256", "record", "output"])
            writer.writerows(rows)

    def read_selection(self):
        selected = bind.selection(self.csv.read_bytes(), TARGETS)
        return bind.captures(self.captures, load(self.draft), selected, TARGETS)

    def reject(self, pattern):
        error = io.StringIO()
        with redirect_stderr(error), self.assertRaises(SystemExit) as result:
            bind.main(self.argv)
        self.assertEqual(result.exception.code, 2)
        self.assertRegex(error.getvalue(), pattern)
        self.assertFalse(self.out.exists())

    def test_mixed_subset_multiple_links_and_response_files(self):
        other = self.package(OTHER)
        self.package(SECOND)
        rec = load(self.record)
        save(self.links / "2.json", dict(rec, args=["-o", "two"], output="two"))
        save(self.links / "3.json", dict(rec, args=["-o", "three"], output="three"))
        self.draft_for(FIRST, SECOND, OTHER)
        other.rename(self.root / "not-available")
        self.select([r for r in self.rows if r[3] != "3.json"])
        packages, terms, gaps = self.read_selection()
        self.assertEqual(set(packages), {FIRST, SECOND})
        self.assertFalse(gaps["batch_snapshot_checked"])
        self.assertEqual(set(terms), {FIRST, SECOND, BASE})
        self.assertIsNone(terms[BASE]["restrict"])
        subset = packages[FIRST]["approved"]
        self.assertEqual(len(subset), 2)
        self.assertEqual(
            subset[bind.sha(self.record.read_bytes())],
            {
                "input_owners": {
                    "main.o": FIRST,
                    "./args": FIRST,
                    "/lib64/libc.so": BASE,
                    "/usr/share/options": BASE,
                }
            },
        )
        shared = gaps["shared_owners"][BASE]
        self.assertIn("RESTRICT", shared["missing"])
        self.assertEqual(len(shared["uses"]), 6)
        self.assertEqual({u["group"] for u in shared["uses"]}, {"inputs", "response_files"})

    def test_unresolved_is_never_assigned_to_target(self):
        installed = load(self.installed)
        del installed["input_owners"]["/usr/share/options"]
        save(self.installed, installed)
        self.draft_for(FIRST)
        packages, _, gaps = self.read_selection()
        owners = packages[FIRST]["approved"][self.rows[0][2]]["input_owners"]
        self.assertIsNone(owners["/usr/share/options"])
        self.assertEqual(gaps["unresolved"][0]["path"], "/usr/share/options")

    def test_csv_and_duplicates(self):
        row = self.rows[0]
        self.csv.write_text("cpv,capture_sha256,case_id,record,output\n")
        self.reject("expected cpv,case_id")
        for rows, reason in [
            ([], "no wave32"),
            ([[OTHER, *row[1:]]], "no wave32"),
            ([row[:-1]], "field count"),
            ([row + ["extra"]], "field count"),
            ([row, row], "duplicate"),
            ([[*row[:3], "../1.json", row[4]]], "identity"),
            ([[row[0], "ab", *row[2:]]], "identity"),
            ([[row[0], "0" * 24, *row[2:]]], "candidate identity"),
            ([[*row[:2], "1" * 64, *row[3:]]], "SHA-256"),
            ([[*row[:3], "probe.json", row[4]]], "SHA-256"),
            ([[*row[:4], "changed"]], "candidate identity"),
        ]:
            with self.subTest(reason=reason):
                self.select(rows)
                self.reject(reason)

    def test_digest_is_of_exact_bytes_and_cannot_select_twice(self):
        self.record.write_bytes(self.record.read_bytes() + b" ")
        self.reject("SHA-256")
        (self.links / "alias.json").write_bytes(self.record.read_bytes())
        self.reject("duplicate capture")

    def test_repeated_case_id_select_by_digest(self):
        save(self.links / "other.json", dict(load(self.record), seconds=5))
        self.draft_for(FIRST)
        self.assertEqual(self.rows[0][1], self.rows[1][1])
        self.reject("duplicate selection")
        self.select(self.rows[1:])
        packages, _, _ = self.read_selection()
        self.assertEqual(set(packages[FIRST]["approved"]), {self.rows[1][2]})

    def test_stale_details(self):
        digest = self.rows[0][2]
        for key, value in (
            ("case_id", "0" * 24),
            ("record", "different.json"),
            ("output", "other"),
            ("owners_reviewed", True),
            ("role", "shipped"),
            ("evidence", {}),
            ("inputs", {}),
            ("input_owners", {"main.o": FIRST}),
        ):
            draft = self.draft_for(FIRST)
            draft["packages"][FIRST]["candidates"][digest][key] = value
            save(self.draft, draft)
            self.reject("candidate identity or ownership")
        draft = self.draft_for(FIRST)
        draft["packages"][FIRST]["candidates"][digest]["input_owners"]["./args"] = BASE
        save(self.draft, draft)
        self.reject("ownership")
        draft = self.draft_for(FIRST)
        draft["owners"][BASE]["observations"][FIRST]["restrict"] = ""
        save(self.draft, draft)
        self.reject("stale")
        draft = self.draft_for(FIRST)
        draft["owners"][FIRST]["redistributable"] = True
        save(self.draft, draft)
        self.reject("reviewed owner")
        draft = self.draft_for(FIRST)
        draft["snapshot"] = "0" * 64
        save(self.draft, draft)
        self.reject("stale ownership snapshot")

    def test_foreign_capture_in_fresh_draft(self):
        original = load(self.record)
        for rec in (
            dict(original, cwd=f"/var/tmp/portage/{FIRST}0/work"),
            dict(original, env={"PF": "other-1"}),
        ):
            save(self.record, rec)
            self.draft_for(FIRST)
            self.reject("wrong capture")

    def test_metadata(self):
        for path in (self.installed, self.effective):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            self.reject("sha256 mismatch")
            path.write_bytes(raw)
        flags = load(self.effective)
        for key, value in (
            ("LICENSE", "MIT"),
            ("RESTRICT", None),
            ("RESTRICT", "fetch"),
            ("RESTRICT", "flag? ( mirror )"),
            ("A", "other.tar.gz"),
        ):
            save(self.effective, dict(flags, **{key: value}))
            self.draft_for(FIRST)
            self.reject(key)
        save(self.effective, flags)
        installed = load(self.installed)
        save(self.installed, dict(installed, target=SECOND))
        self.reject("installed target differs")
        installed["packages"].append({"cpv": FIRST, "LICENSE": "MIT"})
        save(self.installed, installed)
        self.draft_for(FIRST)
        self.reject("conflicting installed target")

    def test_shared_restrictions(self):
        second = self.package(SECOND) / "records/installed.json"
        for value, reason in [("bindist", "RESTRICT"), ("test", "conflicting terms")]:
            installed = load(second)
            installed["packages"][0]["RESTRICT"] = value
            save(second, installed)
            self.draft_for(FIRST, SECOND)
            self.reject(reason)

    def test_cross_target_and_missing_proofs(self):
        self.package(SECOND)
        installed = load(self.installed)
        installed["packages"].append(dict(cpv=SECOND, LICENSE="GPL-2", RESTRICT=""))
        installed["input_owners"]["/usr/share/options"] = SECOND
        save(self.installed, installed)
        self.draft_for(FIRST, SECOND)
        self.reject("cross-target owner")
        draft = self.draft_for(FIRST)
        del draft["owners"][BASE]
        save(self.draft, draft)
        self.reject(BASE)

    def test_failed_or_inconsistent_build(self):
        status = self.folder / "status"
        status.write_text("1")
        self.reject("failed build")
        status.write_text("0")
        (self.folder / "archives").write_text(load(self.effective)["A"] + "\nextra.tar.gz\n")
        self.reject("conflicting compile archives")

    def test_unsafe_or_ambiguous(self):
        self.draft.write_text('{"packages": {}, "packages": {}}')
        self.reject("duplicate key")
        self.draft_for(FIRST)
        moved = self.root / "raw"
        self.record.rename(moved)
        self.record.symlink_to(moved)
        self.reject("regular file")

    def notice_review(self, stage, expected_status):
        result = subprocess.run(
            [
                sys.executable,
                "-B",
                DEBUG / "review_notices.py",
                "--captures",
                self.captures,
                "--sources",
                self.work,
                "--out",
                stage,
                "--recipes",
                self.out / "recipes.json",
                "--base-recipes",
                self.out / "base-recipes.json",
                "--evidence",
                self.out / "evidence.json",
            ],
            stdout=subprocess.PIPE,
        )
        self.assertEqual(result.returncode, expected_status)
        return json.loads(result.stdout)

    def verify_public_inputs(self, root):
        import extract05
        import pyarrow.parquet as pq
        import validate

        pilot = root / "part-01"
        sources, objects = root / "sources.parquet", root / "objects.parquet"
        counts = validate.validate(pilot, extract05.MANIFEST, sources, objects)
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        cases = validate.table(pilot, "invocations")
        self.assertTrue({r["cpv"] for r in cases}.isdisjoint(TARGETS))
        base = validate.index(load(pilot / "base-recipes.json"))[BASE]
        index = [r for r in pq.read_table(sources).to_pylist() if r["cpv"] in TARGETS]
        self.assertCountEqual(index, [{k: t[k] for k in index[0]} for t in TARGETS.values()])

        extract05.prepare(root / "cache", self.work)
        pinned = load(self.work / "owners.json")["owners"]
        for token in ("GPL-2", "GPL-3", "LGPL-2.1"):
            name = f"notices/{token}.txt"
            self.assertEqual(
                (pilot / name).read_bytes(), (self.work / "wave32part05" / name).read_bytes()
            )
        return pinned, base

    def bind_all(self, base, objects):
        # Exercise the actual reviewer CLIs on fixture links. Retain the public
        # base flags' missing RESTRICT. They cannot clear the shared owner.
        draft = self.root / "actual-draft.json"
        command = [
            sys.executable,
            "-B",
            DEBUG / "review_owners.py",
            "--captures",
            self.captures,
            "--out",
            draft,
            "--release-objects",
            objects,
        ]
        for cpv in TARGETS:
            folder = self.folder if cpv == FIRST else self.package(cpv)
            path = folder / "records/installed.json"
            installed = load(path)
            installed["packages"] = [dict(base["flags"], cpv=BASE)]
            save(path, installed)
            command.extend(["--cpv", cpv])
        subprocess.run(command, check=True)
        draft.replace(self.draft)
        rows = self.candidates(load(self.draft))
        self.select(rows)
        subprocess.run(
            [sys.executable, "-B", HERE / "bind_captures.py", *self.argv], check=True
        )
        return rows

    def check_evidence(self, rows, pinned):
        evidence = load(self.out / "evidence.json")
        gaps = load(self.out / "gaps.json")
        self.assertTrue(gaps["batch_snapshot_checked"])
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        for file in self.out.iterdir():
            self.assertEqual(file.stat().st_mode & 0o777, 0o600)
        self.assertTrue(evidence["review_required"])
        self.assertEqual(set(evidence["packages"]), TARGETS.keys())
        self.assertEqual(set(evidence["owners"]), TARGETS.keys() | {BASE})
        self.assertIsNone(evidence["owners"][BASE]["restrict"])
        self.assertNotIn("RESTRICT", load(self.out / "base-recipes.json")[0]["flags"])
        self.assertEqual(len(gaps["shared_owners"][BASE]["uses"]), 2 * len(TARGETS))
        for cpv, cid, digest, name, output in rows:
            self.assertEqual(
                gaps["targets"][cpv]["records"][digest],
                dict(case_id=cid, record=name, output=output),
            )
            owner = evidence["owners"][cpv]
            self.assertEqual(owner, dict(pinned[cpv], restrict="", redistributable=False))
            self.assertEqual(
                set(evidence["packages"][cpv]["approved"][digest]), {"input_owners"}
            )

    def check_notices(self, pinned):
        stage = self.root / "stage"
        report = self.notice_review(stage, 1)
        self.assertTrue(report["review_required"])
        self.assertIn(f"{BASE}: unknown RESTRICT", report["issues"])
        self.assertIn(f"{BASE}: missing upstream attribution", report["issues"])
        self.assertTrue(all(issue.startswith(BASE) for issue in report["issues"]))
        self.assertEqual(len(report["uncovered"][BASE]), 2 * len(TARGETS))
        for cpv, owner in report["owners"].items():
            self.assertIs(owner["redistributable"], False)
            if cpv == BASE:
                continue
            expected = [cpv.encode(), pinned[cpv]["license"].encode()]
            for item in pinned[cpv]["upstream"]:
                path = self.work / item["path"]
                expected.extend([path.name.encode(), path.read_bytes()])
            notice = stage / "notices" / (cpv.replace("/", "__") + ".txt")
            self.assertEqual(notice.read_bytes(), b"\n\n".join(expected))

    @unittest.skipUnless(os.getenv("BIND_05_INPUTS"), "needs public pilot and archive cache")
    def test_pinned_offline_pipeline(self):
        root = Path(os.environ["BIND_05_INPUTS"])
        pinned, base = self.verify_public_inputs(root)
        rows = self.bind_all(base, root / "objects.parquet")
        self.check_evidence(rows, pinned)
        self.check_notices(pinned)
        evidence = load(self.out / "evidence.json")
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            bind.main(self.argv)
        self.assertEqual(load(self.out / "evidence.json"), evidence)
        self.out.rename(self.root / "all")
        self.select(rows[:1])
        bind.main(self.argv)
        self.assertEqual(set(load(self.out / "evidence.json")["owners"]), {FIRST, BASE})
        self.out.rename(self.root / "one")
        rec = load(self.record)
        rec["inputs"].pop()
        rec["response_files"].pop()
        rec["args"].remove("@/usr/share/options")
        save(self.record, rec)
        save(self.effective, dict(load(self.effective), RESTRICT="test"))
        self.draft_for(FIRST)
        bind.main(self.argv)
        self.assertEqual(load(self.out / "base-recipes.json"), [])
        report = self.notice_review(self.root / "target-only", 0)
        self.assertFalse(report["issues"])
        self.assertIn(f"{FIRST}: RESTRICT test", report["warnings"])
        self.assertIs(report["owners"][FIRST]["redistributable"], False)
        self.out.rename(self.root / "local-only")
        for name in (
            "owners.json",
            "members.json",
            pinned[FIRST]["upstream"][0]["path"],
            pinned[FIRST]["texts"]["GPL-2"]["path"],
        ):
            path = self.work / name
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            self.reject("SHA-256 mismatch")
            path.write_bytes(raw)


if __name__ == "__main__":
    unittest.main()
