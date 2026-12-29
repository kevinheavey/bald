"""Offline tests. Set BIND06_CACHE for the pinned recipe and public pilot."""

import contextlib
import csv
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

import bind_captures as bind
from bind_captures import HERE, owners, parse, sha

TARGET = "app-text/psiconv-0.9.9"
SHARED = "sys-libs/glibc-2.43-r7"
SHARED_LICENSE = "LGPL-2.1+ BSD HPND ISC inner-net rc PCRE"
CACHE = os.getenv("BIND06_CACHE")


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2) + "\n")
    return path


def load(path):
    return parse(path.read_bytes())


def layout(root, cpv, flags, installed, record):
    package = root / cpv.replace("/", "__")
    save(package / "effective.json", flags)
    save(package / "records/installed.json", installed)
    return save(package / "records/links-bfd/1.json", record)


def fixture(root, cpv=TARGET, license="GPL-2", restrict="", archive="psiconv-0.9.9.tar.gz"):
    # Test-only captures. Do not relabel public links as private inputs.
    flags = {"LICENSE": license, "RESTRICT": restrict, "A": archive}
    installed = {
        "target": cpv,
        "packages": [{"cpv": SHARED, "LICENSE": SHARED_LICENSE}],
        "input_owners": {"/usr/lib64/libc.so": SHARED},
    }
    record = {
        "cwd": f"/var/tmp/portage/{cpv}/work",
        "env": {"CATEGORY": cpv.split("/")[0], "PF": cpv.split("/")[1]},
        "argv0": "ld",
        "args": ["-o", "demo,one", "@./flags"],
        "flavor": "bfd",
        "depfile": True,
        "exit": 0,
        "output": "demo,one",
        "output_kind": "exec",
        "output_size": 10,
        "output_sha256": "a" * 64,
        "inputs": [
            {"path": "local.o", "sha256": "b" * 64, "size": 3},
            {"path": "/lib64/libc.so", "real": "/usr/lib64/libc.so", "sha256": "c" * 64, "size": 4},
        ],
        "response_files": [{"path": "./flags", "sha256": "d" * 64, "size": 1}],
    }
    return layout(root, cpv, flags, installed, record)


def scan(root, *targets):
    draft, inventory = owners.scan(root, targets)
    draft["release_matches"] = []
    draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
    return draft


def candidate(cpv, path):
    raw = path.read_bytes()
    record = parse(raw)
    return [cpv, owners.dataset.case_id(record), sha(raw), path.name, record["output"]]


def csv_file(path, rows):
    with path.open("w", newline="") as stream:
        csv.writer(stream).writerows([bind.HEADER, *rows])
    return path


class Binding(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.captures = self.root / "recaptured"
        self.link = fixture(self.captures)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"
        self.csv = self.root / "candidates.csv"
        self.row = candidate(TARGET, self.link)
        self.draft = scan(self.captures, TARGET)

    def verify(self, draft=None, rows=None):
        csv_file(self.csv, rows or [self.row])
        selected, _ = bind.select(self.csv, {TARGET})
        return bind.verify(self.captures, draft or self.draft, selected)

    def test_subset(self):
        extra = "app-admin/fetchlog-1.6"
        foreign = fixture(self.captures, extra)
        other = self.link.with_name("2.json")
        save(other, dict(load(self.link), args=["-o", "two"], output="two"))
        draft = scan(self.captures, TARGET, extra)
        rows = [candidate(extra, foreign), self.row]
        shutil.rmtree(foreign.parents[2])
        packages, observations, _, audit = self.verify(draft, rows)
        self.assertFalse(audit["snapshot_checked"])
        self.assertEqual(audit["unresolved_paths"], [])
        self.assertEqual(set(observations), {TARGET, SHARED})
        self.assertIsNone(observations[SHARED][TARGET]["restrict"])
        paths = {"local.o": TARGET, "/lib64/libc.so": SHARED, "./flags": TARGET}
        selected = {self.row[2]: {"input_owners": paths}}
        self.assertEqual(packages, {TARGET: {"approved": selected}})

    def test_csv(self):
        for idx, value in [
            (1, "B" * 24),
            (2, "xyz"),
            (3, "../1.json"),
            (3, "/1.json"),
            (3, "a/b.json"),
            (4, ""),
            (0, "../bad-1"),
        ]:
            row = self.row.copy()
            row[idx] = value
            with self.subTest(value=value), self.assertRaises(ValueError):
                self.verify(rows=[row])
        for rows in [
            [],
            [self.row[:-1]],
            [self.row + ["more"]],
            [self.row, self.row],
            [["app-text/psiconv-0.9.8", *self.row[1:]]],
        ]:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                bind.select(csv_file(self.csv, rows), {TARGET})
        self.csv.write_text("cpv,case_id,record,capture_sha256,output\n")
        with self.assertRaisesRegex(ValueError, "header"):
            bind.select(self.csv, {TARGET})

    def test_csv_must_agree(self):
        for i, value in [(1, "0" * 24), (2, "0" * 64), (4, "two")]:
            row = self.row.copy()
            row[i] = value
            with self.subTest(i=i), self.assertRaises(ValueError):
                self.verify(rows=[row])
        self.link.rename(self.link.with_name("2.json"))
        self.row[3] = "2.json"
        with self.assertRaisesRegex(ValueError, "candidate"):
            self.verify()

    def test_exact_bytes(self):
        for path in [self.link, self.effective, self.installed]:
            data = path.read_bytes()
            path.write_bytes(data + b"\n")
            with self.subTest(name=path.name), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.verify()
            path.write_bytes(data)

    def test_bad_identity_even_with_fresh_draft(self):
        record = load(self.link)
        for patch in [
            {"env": {"PF": "wrong-1"}},
            {"cwd": "/var/tmp/portage/other/pkg-1/work"},
            {"case_id": "0" * 24},
            {"cpv": "app-text/other-1"},
            {"mode": "lld"},
            {"env": {"EBUILD_PHASE": "configure"}},
        ]:
            save(self.link, record | patch)
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                self.verify(scan(self.captures, TARGET), [candidate(TARGET, self.link)])

    def test_draft_mismatch(self):
        for field in [
            "case_id",
            "record",
            "output",
            "cwd",
            "inputs",
            "input_owners",
            "owners_reviewed",
            "role",
            "evidence",
        ]:
            draft = deepcopy(self.draft)
            case = draft["packages"][TARGET]["candidates"][self.row[2]]
            case[field] = "changed"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "candidate"):
                self.verify(draft)
        for field in ["license", "restrict", "blocked"]:
            draft = deepcopy(self.draft)
            draft["owners"][SHARED]["observations"][TARGET][field] = "changed"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "owner"):
                self.verify(draft)
        self.draft["snapshot"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.verify()

    def test_inconsistent_owners(self):
        draft = deepcopy(self.draft)
        case = draft["packages"][TARGET]["candidates"][self.row[2]]
        case["input_owners"].pop("./flags")
        with self.assertRaisesRegex(ValueError, "candidate"):
            self.verify(draft)
        inst = load(self.installed)
        inst["packages"].append({"cpv": TARGET, "LICENSE": "GPL-2", "RESTRICT": "mirror"})
        save(self.installed, inst)
        with self.assertRaisesRegex(ValueError, "installed and effective"):
            self.verify(scan(self.captures, TARGET))

    def test_installed_target_and_owner_decisions(self):
        for field in ["restrictions_reviewed", "notices_reviewed", "redistributable"]:
            draft = deepcopy(self.draft)
            draft["owners"][TARGET][field] = True
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "owner"):
                self.verify(draft)
        inst = load(self.installed)
        save(self.installed, dict(inst, target="app-text/other-1"))
        self.draft["packages"][TARGET]["installed_sha256"] = sha(self.installed.read_bytes())
        with self.assertRaisesRegex(ValueError, "installed target"):
            self.verify()

    def test_conflicting_raw_owner_or_size(self):
        record = load(self.link)
        for change in [{"owner": SHARED}, {"size": True}]:
            save(self.link, record | {"response_files": [record["response_files"][0] | change]})
            with (
                self.subTest(change=change),
                self.assertRaisesRegex(ValueError, "inconsistent input"),
            ):
                self.verify(scan(self.captures, TARGET), [candidate(TARGET, self.link)])

    def test_unsafe_files(self):
        copy = self.root / "outside.json"
        self.link.rename(copy)
        self.link.symlink_to(copy)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.verify()
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            bind.parse('{"path":"a","path":"b"}')


@unittest.skipUnless(CACHE, "set BIND06_CACHE to the local pinned cache")
class Offline(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        from extract_wave32part06 import prepare

        cls.cache = Path(CACHE)
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.work = Path(temp.name) / "extracted"
        prepare(cls.cache, cls.work)
        cls.targets = load(HERE / "targets.json")

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.captures = self.root / "recaptured"
        self.out = self.root / "bound"
        self.draft = self.root / "draft.json"
        self.csv = self.root / "candidates.csv"
        self.args = [
            "--work",
            self.work,
            "--captures",
            self.captures,
            "--draft",
            self.draft,
            "--candidates",
            self.csv,
            "--out",
            self.out,
        ]

    def run_bind(self, rows, work=None):
        csv_file(self.csv, rows)
        args = list(map(str, self.args))
        if work:
            args[1] = str(work)
        return bind.main(args)

    def reject(self, rows, message, work=None):
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr), self.assertRaises(SystemExit) as error:
            self.run_bind(rows, work)
        self.assertEqual(error.exception.code, 2)
        self.assertIn(message, stderr.getvalue())
        self.assertFalse(self.out.exists())

    def test_sources_and_all_targets(self):
        import validate

        fields = ("cpv", "file", "size", "sha256", "license")
        index = validate.release_rows(
            self.cache / "sources.parquet", "src/sources.parquet", list(fields)
        )
        published = {tuple(r[k] for k in fields) for r in index}
        rows = []
        for t in self.targets:
            self.assertIn(tuple(t[k] for k in fields), published)
            cpv = t["cpv"]
            path = fixture(self.captures, cpv, t["license"], "", Path(t["file"]).name)
            rows.append(candidate(cpv, path))
        save(self.draft, scan(self.captures, *(row[0] for row in rows)))
        self.assertEqual(self.run_bind(rows), 1)
        gaps = load(self.out / "gaps.json")
        report = load(self.out / "notice-draft.json")
        self.assertTrue(gaps["snapshot_checked"])
        self.assertEqual(gaps["shared_owners"], [SHARED])
        self.assertEqual(len(gaps["selected"]), 9)
        self.assertEqual(sum(map(len, gaps["unmarked_members"].values())), 96)
        self.assertEqual(set(report["uncovered"]), {SHARED})
        self.assertEqual(len(report["uncovered"][SHARED]), 9)
        self.assertIn(f"{SHARED}: unknown RESTRICT", report["issues"])
        self.assertIn(f"{SHARED}: missing upstream attribution", report["issues"])
        self.assertTrue(report["review_required"])
        self.assertTrue(all(o["redistributable"] is False for o in report["owners"].values()))
        bound = load(self.out / "notice-evidence.json")
        for cpv, info in load(self.work / "owners.json")["owners"].items():
            self.assertEqual(bound["owners"][cpv], dict(info, restrict=""))
            name = "notices/" + cpv.replace("/", "__") + ".txt"
            body = (self.out / "notice-stage" / name).read_bytes()
            self.assertEqual(report["files"][name], sha(body))
            for item in info["upstream"]:
                self.assertIn((self.work / item["path"]).read_bytes(), body)
        self.assertNotIn("restrict", bound["owners"][SHARED])
        self.assertEqual(
            load(self.out / "base-recipes.json"),
            [{"cpv": SHARED, "flags": {"LICENSE": SHARED_LICENSE}}],
        )
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        for path in self.out.rglob("*"):
            self.assertEqual(path.stat().st_mode & 0o077, 0)
        repeat = subprocess.run(
            [
                sys.executable,
                HERE.parents[1] / "review_notices.py",
                "--recipes",
                self.out / "recipes.json",
                "--base-recipes",
                self.out / "base-recipes.json",
                "--captures",
                self.captures,
                "--sources",
                self.work,
                "--evidence",
                self.out / "notice-evidence.json",
                "--out",
                self.root / "repeat",
            ],
            stdout=subprocess.PIPE,
            check=False,
        )
        self.assertEqual(repeat.returncode, 1)
        self.assertEqual(parse(repeat.stdout), report)

    def test_shared_disagreement(self):
        first = fixture(self.captures)
        second = fixture(self.captures, "net-misc/ndppd-0.2.6", "GPL-3+", "", "ndppd-0.2.6.tar.gz")
        installed = second.parents[1] / "installed.json"
        inst = load(installed)
        inst["packages"][0]["RESTRICT"] = "test"
        save(installed, inst)
        rows = [candidate(TARGET, first), candidate(inst["target"], second)]
        save(self.draft, scan(self.captures, TARGET, inst["target"]))
        self.reject(rows, "conflicting installed terms")

    def test_multiple_links_no_shared_owner(self):
        first = fixture(self.captures)
        record = load(first)
        record["inputs"] = record["inputs"][:1]
        save(first, record)
        second = save(first.with_name("2.json"), dict(record, args=["-o", "two"], output="two"))
        rows = [candidate(TARGET, p) for p in [first, second]]
        save(self.draft, scan(self.captures, TARGET))
        self.assertEqual(self.run_bind(rows), 0)
        report = load(self.out / "notice-draft.json")
        self.assertEqual(report["issues"], [])
        self.assertTrue(report["review_required"])
        self.assertIs(report["owners"][TARGET]["redistributable"], False)
        records = load(self.out / "notice-evidence.json")["packages"][TARGET]["approved"]
        self.assertEqual(set(records), {r[2] for r in rows})
        for item in records.values():
            self.assertEqual(item, {"input_owners": {"local.o": TARGET, "./flags": TARGET}})

    def test_public_layout_and_mixed_cli(self):
        import validate
        from extract_wave32part06 import MANIFEST

        pilot = self.cache / "public"
        objects = self.cache / "objects.parquet"
        self.assertEqual(
            validate.validate(pilot, MANIFEST, self.cache / "sources.parquet", objects),
            {"packages": 2, "cases": 2, "objects": 20, "direct": 2},
        )
        cases = validate.table(pilot, "invocations")
        restored = self.root / "restored"
        subprocess.run(
            [
                sys.executable,
                HERE.parents[2] / "fetch-case.py",
                "--base",
                pilot,
                "--out",
                restored,
                *(r["case_id"] for r in cases),
            ],
            check=True,
        )
        # The public part has replay records, not the original JSON or VDB.
        # Exercise the layout with its own CPVs and leave missing restrictions unknown.
        base = [{"cpv": r["cpv"], **r["flags"]} for r in load(pilot / "base-recipes.json")]
        flags = {r["cpv"]: r["effective"] for r in load(pilot / "recipes.json")}
        rows, expected = [], {}
        for r in cases:
            cpv = r["cpv"]
            record = load(restored / "cases" / (r["case_id"] + ".json"))
            for key in ("output_kind", "output_size", "output_build_id"):
                record[key] = r[key]
            paths = {i["path"]: i["owner"] for i in r["inputs"]}
            inst = {
                "target": cpv,
                "packages": base,
                "input_owners": {p: o for p, o in paths.items() if o != cpv},
            }
            path = layout(self.captures, cpv, flags[cpv], inst, record)
            rows.append(candidate(cpv, path))
            self.assertEqual(rows[-1][1], r["case_id"])
            expected[cpv] = paths
        rows.append(candidate(TARGET, fixture(self.captures)))
        cpvs = [arg for row in rows for arg in ("--cpv", row[0])]
        subprocess.run(
            [
                sys.executable,
                HERE.parents[1] / "review_owners.py",
                "--captures",
                self.captures,
                *cpvs,
                "--release-objects",
                objects,
                "--out",
                self.draft,
            ],
            check=True,
        )
        selected, ignored = bind.select(csv_file(self.csv, rows), flags)
        packages, observations, *_ = bind.verify(self.captures, load(self.draft), selected)
        self.assertEqual(ignored, 1)
        self.assertEqual(set(observations) - flags.keys(), {r["cpv"] for r in base})
        for cpv, paths in expected.items():
            (case,) = packages[cpv]["approved"].values()
            self.assertEqual(case["input_owners"], paths)
        # The adapter must never apply part 06 attribution to either pilot CPV.
        self.reject(rows[:-1], "no selected targets")
        csv_file(self.csv, rows)
        result = subprocess.run(
            [sys.executable, HERE / "bind_captures.py", *self.args], check=False
        )
        self.assertEqual(result.returncode, 1)
        gaps = load(self.out / "gaps.json")
        self.assertEqual(gaps["ignored_rows"], 2)
        self.assertEqual(set(gaps["selected"]), {TARGET})
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(set(load(self.out / "notice-evidence.json")["owners"]), {TARGET, SHARED})

    def test_source_and_capture_failures(self):
        link = fixture(self.captures)
        rows = [candidate(TARGET, link)]
        save(self.draft, scan(self.captures, TARGET))
        work = self.root / "bad"
        shutil.copytree(self.work, work)
        entry = load(work / "owners.json")["owners"][TARGET]["upstream"][0]
        (work / entry["path"]).write_bytes(b"substitute")
        self.reject(rows, "SHA-256 mismatch", work)
        (work / "owners.json").write_text("{}")
        self.reject(rows, "SHA-256 mismatch", work)
        for patch, reason in [
            ({"LICENSE": "GPL-2+"}, "LICENSE mismatch"),
            ({"A": "another.tar.xz"}, "archive mismatch"),
        ]:
            flags = link.parents[2] / "effective.json"
            save(flags, load(flags) | patch)
            save(self.draft, scan(self.captures, TARGET))
            self.reject(rows, reason)
            fixture(self.captures)

    def test_restrictions_and_unknown_path(self):
        link = fixture(self.captures, restrict="flag? ( bindist )")
        record = load(link)
        record["response_files"][0]["path"] = "/tmp/unknown"
        save(link, record)
        save(self.draft, scan(self.captures, TARGET))
        rows = [candidate(TARGET, link)]
        self.assertEqual(self.run_bind(rows), 1)
        gaps = load(self.out / "gaps.json")
        self.assertIn(f"{TARGET}: RESTRICT flag? ( bindist )", gaps["issues"])
        self.assertIn("uncovered response_files", str(gaps["issues"]))
        self.assertEqual(gaps["unresolved_paths"][0][2], "/tmp/unknown")
        self.assertFalse((self.out / "approval.json").exists())
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            self.run_bind(rows)
        self.assertEqual(load(self.out / "gaps.json"), gaps)


if __name__ == "__main__":
    unittest.main()
