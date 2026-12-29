"""Offline adapter checks. See binding.md for real source and public pilot tests."""

import csv
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

import bind_captures as adapter
from bind_captures import HERE, owners, sha

TARGET = "net-misc/balance-3.57-r1"
SECOND = "games-puzzle/lpairs-1.0.5"
BASE = "sys-libs/glibc-2.43-r7"
LIB = "/lib64/libc.so.6"
DEBUG = HERE.parents[1]
CACHE = os.environ.get("WAVE32PART02_CACHE")
PUBLIC = os.environ.get("WAVE32PART02_PUBLIC")


def read(path):
    return owners.parse(path.read_bytes())


def candidates(rows):
    with io.StringIO(newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(adapter.FIELDS)
        writer.writerows(rows)
        return stream.getvalue().encode()


def fixture(captures, target, *, shared=True):
    """Only test records. No real private captures are used by this suite."""
    cpv = target["cpv"]
    root = captures / cpv.replace("/", "__")
    folder = root / "records/links-bfd"
    folder.mkdir(parents=True)
    installed = {"target": cpv, "packages": [], "input_owners": {}}
    effective = {"LICENSE": target["license"], "RESTRICT": "", "A": Path(target["file"]).name}
    link = {
        "argv0": "ld",
        "args": ["-o", "fixture,bin", "local.o", "@./args"],
        "cwd": f"/var/tmp/portage/{cpv}/work",
        "env": dict(zip(("CATEGORY", "PF"), cpv.split("/"), strict=True)),
        "output": "fixture,bin",
        "output_kind": "dyn",
        "output_sha256": "0" * 64,
        "output_size": 12,
        "depfile": True,
        "exit": 0,
        "flavor": "bfd",
        "inputs": [{"path": "local.o", "sha256": "a" * 64, "size": 1}],
        "response_files": [{"path": "./args", "sha256": "b" * 64, "size": 2}],
    }
    if shared:
        installed["packages"].append({"cpv": BASE, "LICENSE": "LGPL-2.1+"})
        real = "/usr" + LIB
        installed["input_owners"][real] = BASE
        link["inputs"].append({"path": LIB, "real": real, "sha256": "c" * 64, "size": 3})
    adapter.write(root / "effective.json", effective)
    adapter.write(folder.parent / "installed.json", installed)
    adapter.write(folder / "1.json", link)
    adapter.write(folder / "probe.json", dict(link, output="conftest"))
    return folder / "1.json"


def ownership(captures, targets):
    draft, inventory = owners.scan(captures, targets)
    draft["release_matches"] = []
    draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
    return draft


def candidate(cpv, path):
    link = read(path)
    return [cpv, owners.dataset.case_id(link), sha(path.read_bytes()), path.name, link["output"]]


class Binding(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.captures = self.root / "recaptured"
        self.targets = {
            t["cpv"]: t for t in adapter.checked(HERE / "targets.json", adapter.TARGETS)
        }
        self.link = fixture(self.captures, self.targets[TARGET])
        self.effective = self.link.parents[2] / "effective.json"
        self.installed = self.link.parents[1] / "installed.json"
        self.draft = ownership(self.captures, [TARGET])
        self.row = candidate(TARGET, self.link)

    def bind(self, rows=None, draft=None):
        selected, _ = adapter.select(candidates(rows or [self.row]), self.targets)
        # Exercise the join in isolation with license values from the pinned recipe.
        licenses = {c: {"license": t["license"]} for c, t in self.targets.items()}
        return adapter.bind(self.captures, draft or self.draft, selected, self.targets, licenses)

    def test_mixed_subset(self):
        other = fixture(self.captures, self.targets[SECOND])
        second = self.link.with_name("2.json")
        adapter.write(second, dict(read(self.link), args=["other.o"], output="unselected"))
        draft = ownership(self.captures, [TARGET, SECOND])
        other.parents[2].rename(self.root / "elsewhere")
        unrelated = ["app-admin/fetchlog-1.6", "0" * 24, "1" * 64, "2.json", "fetchlog"]
        files = self.bind([unrelated, self.row], draft)
        evidence = files["evidence.json"]
        self.assertFalse(evidence["snapshot_checked"])
        self.assertEqual(set(evidence["owners"]), {TARGET, BASE})
        self.assertEqual(set(evidence["packages"]), {TARGET})
        choices = evidence["packages"][TARGET]["approved"]
        self.assertEqual(set(choices), {self.row[2]})
        self.assertEqual(
            choices[self.row[2]], {"input_owners": {"local.o": TARGET, "./args": TARGET, LIB: BASE}}
        )
        self.assertEqual(evidence["owners"][TARGET]["restrict"], "")
        self.assertNotIn("restrict", evidence["owners"][BASE])
        self.assertEqual(files["gaps.json"]["unknown_restrict"], [BASE])
        self.assertEqual(files["gaps.json"]["shared_owners"][BASE][0]["path"], LIB)

    def test_csv(self):
        data = candidates([self.row])
        for bad in (
            b"",
            data.replace(b"case_id", b"id"),
            candidates([]),
            candidates([self.row, self.row]),
            candidates([self.row[:-1]]),
            candidates([self.row + ["extra"]]),
            data.replace(b"1.json", b"../1.json"),
            data.replace(b"1.json", b"/abs.json"),
            data.replace(TARGET.encode(), b"x/y-1"),
        ):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                adapter.select(bad, self.targets)

    def test_csv_identity(self):
        for field, value in ((1, "a" * 24), (2, "f" * 64), (3, "probe.json"), (4, "different")):
            row = self.row.copy()
            row[field] = value
            with self.subTest(field=field), self.assertRaises((KeyError, ValueError)):
                self.bind([row])

    def test_snapshot_and_exact_bytes(self):
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.bind(draft=dict(self.draft, snapshot="0" * 64))
        for path in (self.link, self.installed, self.effective):
            data = path.read_bytes()
            path.write_bytes(data + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.bind()
            path.write_bytes(data)
        alias = self.link.with_name("copy")
        self.link.rename(alias)
        self.link.symlink_to(alias)
        with self.assertRaisesRegex(ValueError, "invalid capture"):
            self.bind()

    def test_stale_draft(self):
        for field, value in (
            ("case_id", "0" * 24),
            ("record", "else.json"),
            ("inputs", {}),
            ("evidence", {}),
            ("role", "test"),
            ("input_owners", {"local.o": TARGET, LIB: BASE}),
            ("input_owners", {"local.o": TARGET, "./args": BASE, LIB: BASE}),
        ):
            draft = deepcopy(self.draft)
            draft["packages"][TARGET]["candidates"][self.row[2]][field] = value
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "candidate"):
                self.bind(draft=draft)
        for owner in (TARGET, BASE):
            draft = deepcopy(self.draft)
            draft["owners"][owner]["observations"][TARGET]["restrict"] = "mirror"
            with self.assertRaisesRegex(ValueError, "inconsistent ownership"):
                self.bind(draft=draft)

    def test_link_identity(self):
        link = read(self.link)
        for change in (
            {"env": {"PF": "other-1"}},
            {"cpv": SECOND},
            {"cwd": f"/var/tmp/portage/{SECOND}/work"},
            {"case_id": "1" * 24},
        ):
            adapter.write(self.link, link | change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "identity"):
                self.bind([candidate(TARGET, self.link)], ownership(self.captures, [TARGET]))

    def test_terms_and_archive(self):
        flags = read(self.effective)
        for change in ({"LICENSE": "GPL-3"}, {"A": "wrong.tar"}):
            adapter.write(self.effective, flags | change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "mismatch"):
                self.bind(draft=ownership(self.captures, [TARGET]))
        adapter.write(self.effective, dict(flags, RESTRICT="test foo? ( fetch bindist mirror )"))
        files = self.bind(draft=ownership(self.captures, [TARGET]))
        self.assertEqual(files["gaps.json"]["blocked"][TARGET], ["bindist", "fetch", "mirror"])
        adapter.write(self.effective, {"LICENSE": flags["LICENSE"]})
        files = self.bind(draft=ownership(self.captures, [TARGET]))
        self.assertNotIn("RESTRICT", files["recipes.json"][0]["effective"])
        self.assertEqual(files["gaps.json"]["missing_archive_list"], [TARGET])
        self.assertIn(TARGET, files["gaps.json"]["unknown_restrict"])

    def test_conflicting_installed(self):
        other = fixture(self.captures, self.targets[SECOND])
        path = other.parents[1] / "installed.json"
        installed = read(path)
        installed["packages"][0]["RESTRICT"] = ""
        adapter.write(path, installed)
        with self.assertRaisesRegex(ValueError, "conflicting installed"):
            self.bind(
                [self.row, candidate(SECOND, other)], ownership(self.captures, [TARGET, SECOND])
            )
        installed["packages"].append({"cpv": SECOND, "LICENSE": "MIT", "RESTRICT": ""})
        adapter.write(path, installed)
        with self.assertRaisesRegex(ValueError, "installed terms conflict"):
            self.bind([candidate(SECOND, other)], ownership(self.captures, [SECOND]))

    def test_shared_owner_and_repeated_package(self):
        second = fixture(self.captures, self.targets[SECOND])
        next_link = self.link.with_name("next.json")
        link = read(self.link)
        link["args"].append("-shared")
        link["output"] = "fixture.so"
        adapter.write(next_link, link)
        rows = [candidate(SECOND, second), self.row, candidate(TARGET, next_link)]
        files = self.bind(rows, ownership(self.captures, [TARGET, SECOND]))
        self.assertEqual(len(files["recipes.json"]), 2)
        self.assertEqual(len(files["base-recipes.json"]), 1)
        self.assertEqual(len(files["evidence.json"]["packages"][TARGET]["approved"]), 2)
        details = files["gaps.json"]["shared_owners"][BASE]
        self.assertCountEqual([d["capture_sha256"] for d in details], [row[2] for row in rows])

    def test_malformed_installed_inventory(self):
        link = read(self.link)
        link["inputs"].pop()  # Only build-local paths remain.
        adapter.write(self.link, link)
        row = candidate(TARGET, self.link)
        local = {"target": TARGET, "packages": [], "input_owners": {}}
        for change in (
            {"packages": {}},
            {"input_owners": []},
            {"input_owners": "bogus"},
            {"target_elf": {}},
        ):
            adapter.write(self.installed, local | change)
            draft = ownership(self.captures, [TARGET])
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "inventory"):
                self.bind([row], draft)

    def test_owner_conflicts(self):
        installed = read(self.installed)
        for path, owner in ((LIB, TARGET), ("/usr" + LIB, "sys-libs/unknown-1")):
            bad = deepcopy(installed)
            bad["input_owners"][path] = owner
            adapter.write(self.installed, bad)
            with self.subTest(owner=owner), self.assertRaisesRegex(ValueError, "conflict|absent"):
                self.bind(draft=ownership(self.captures, [TARGET]))

    def test_no_attestations(self):
        for key in ("notices_reviewed", "restrictions_reviewed", "redistributable"):
            draft = deepcopy(self.draft)
            draft["owners"][BASE][key] = True
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "ownership"):
                self.bind(draft=draft)
        self.draft["packages"][TARGET]["approved"][self.row[2]] = {}
        with self.assertRaisesRegex(ValueError, "unedited"):
            self.bind()

    def test_unresolved_response(self):
        link = read(self.link)
        link["response_files"][0]["path"] = "/tmp/unknown"
        adapter.write(self.link, link)
        files = self.bind([candidate(TARGET, self.link)], ownership(self.captures, [TARGET]))
        (gap,) = files["gaps.json"]["unresolved_inputs"]
        self.assertEqual((gap["group"], gap["path"]), ("response_files", "/tmp/unknown"))
        self.assertEqual(gap["evidence"], {"issue": "unresolved"})


@unittest.skipUnless(CACHE, "set WAVE32PART02_CACHE for the nine real pinned archives")
class Pinned(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import extract_wave32part02 as extractor

        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "work"
        extractor.prepare(Path(CACHE), cls.work)
        cls.targets = {t["cpv"]: t for t in extractor.TARGETS}

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.captures = self.root / "recaptured"
        self.csv = self.root / "candidates.csv"
        self.draft = self.root / "ownership.json"
        self.out = self.root / "out"

    def run_cli(self, expected):
        result = subprocess.run(
            [
                sys.executable,
                "-B",
                HERE / "bind_captures.py",
                "--captures",
                self.captures,
                "--draft",
                self.draft,
                "--candidates",
                self.csv,
                "--work",
                self.work,
                "--out",
                self.out,
            ],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(result.returncode, expected, result.stderr)
        if expected == 2:
            self.assertFalse(result.stdout)
            return result.stderr
        return json.loads(result.stdout)

    def test_all_pinned(self):
        rows = [
            candidate(c, fixture(self.captures, t, shared=False)) for c, t in self.targets.items()
        ]
        self.csv.write_bytes(candidates(rows))
        adapter.write(self.draft, ownership(self.captures, self.targets))
        self.assertEqual(self.run_cli(0)["records"], 9)
        draft = read(self.out / "draft.json")
        evidence = read(self.out / "evidence.json")
        self.assertTrue(evidence["snapshot_checked"])
        self.assertEqual(draft["issues"], [])
        self.assertTrue(draft["review_required"])
        self.assertEqual(set(draft["owners"]), set(self.targets))
        self.assertEqual(read(self.out / "base-recipes.json"), [])
        for cpv, source in read(self.work / "owners.json")["owners"].items():
            self.assertFalse(draft["owners"][cpv]["redistributable"])
            self.assertEqual(
                evidence["owners"][cpv], dict(source, restrict="", redistributable=False)
            )
            path = "notices/" + cpv.replace("/", "__") + ".txt"
            self.assertIn(path, draft["files"])
            parts = [cpv.encode(), source["license"].encode()]
            for item in source["upstream"]:
                parts.extend(
                    [Path(item["path"]).name.encode(), (self.work / item["path"]).read_bytes()]
                )
            self.assertEqual((self.out / "notice-stage" / path).read_bytes(), b"\n\n".join(parts))
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        self.assertIn("destination exists", self.run_cli(2))

    def test_corrupt_evidence_leaves_no_output(self):
        path = fixture(self.captures, self.targets[TARGET])
        self.csv.write_bytes(candidates([candidate(TARGET, path)]))
        adapter.write(self.draft, ownership(self.captures, [TARGET]))
        first = read(self.work / "owners.json")["owners"][TARGET]["upstream"][0]
        for item in (
            self.work / "owners.json",
            self.work / "inventory.json",
            self.work / first["path"],
            path,
        ):
            original = item.read_bytes()
            try:
                item.write_bytes(original + b" ")
                self.assertIn("SHA-256", self.run_cli(2))
                self.assertFalse(self.out.exists())
            finally:
                item.write_bytes(original)
        path.with_name("duplicate.json").write_bytes(path.read_bytes())
        self.assertIn("duplicate record", self.run_cli(2))
        self.assertFalse(self.out.exists())

    @unittest.skipUnless(PUBLIC, "set WAVE32PART02_PUBLIC for the pinned part and release indexes")
    def test_public_mixed_batch(self):
        import validate

        public = Path(PUBLIC)
        part = public / "part-01"
        objects = public / "objects.parquet"
        manifest = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
        counts = validate.validate(part, manifest, public / "sources.parquet", objects)
        self.assertEqual(counts, {"packages": 2, "cases": 2, "objects": 20, "direct": 2})
        fields = ("cpv", "file", "size", "sha256", "license")
        self.assertEqual(
            [row for row in validate.table(public, "sources") if row["cpv"] in self.targets],
            [{k: t[k] for k in fields} for t in self.targets.values()],
        )
        published = validate.table(part, "invocations")
        restored = self.root / "restored"
        subprocess.run(
            [
                sys.executable,
                DEBUG.parent / "fetch-case.py",
                "--base",
                part,
                "--out",
                restored,
                *(r["case_id"] for r in published),
            ],
            check=True,
            capture_output=True,
        )
        # These are restored public links outside this part. Never relabel them.
        rows = []
        for row in published:
            path = restored / "cases" / (row["case_id"] + ".json")
            self.assertNotIn(row["cpv"], self.targets)
            restored_row = candidate(row["cpv"], path)
            self.assertEqual(restored_row[1], row["case_id"])
            rows.append(restored_row)
        path = fixture(self.captures, self.targets[TARGET])
        fixture(self.captures, self.targets[SECOND])
        subprocess.run(
            [
                sys.executable,
                DEBUG / "review_owners.py",
                "--captures",
                self.captures,
                "--cpv",
                TARGET,
                "--cpv",
                SECOND,
                "--release-objects",
                objects,
                "--out",
                self.draft,
            ],
            check=True,
        )
        self.csv.write_bytes(candidates(rows))
        self.assertIn("no wave32part02 candidates", self.run_cli(2))
        self.assertFalse(self.out.exists())
        rows.insert(1, candidate(TARGET, path))
        self.csv.write_bytes(candidates(rows))
        result = self.run_cli(1)
        self.assertEqual((result["records"], result["skipped"], result["shared_owners"]), (1, 2, 1))
        evidence = read(self.out / "evidence.json")
        self.assertEqual(set(evidence["owners"]), {TARGET, BASE})
        self.assertEqual(set(evidence["packages"]), {TARGET})
        self.assertFalse(evidence["snapshot_checked"])
        draft = read(self.out / "draft.json")
        self.assertIn(f"{BASE}: unknown RESTRICT", draft["issues"])
        self.assertIn(f"{BASE}: missing upstream attribution", draft["issues"])
        self.assertEqual(draft["uncovered"], {BASE: [[TARGET, rows[1][2], "inputs", LIB]]})
        self.assertFalse(any(v["redistributable"] for v in draft["owners"].values()))
        replay = subprocess.run(
            [
                sys.executable,
                DEBUG / "review_notices.py",
                "--recipes",
                self.out / "recipes.json",
                "--base-recipes",
                self.out / "base-recipes.json",
                "--captures",
                self.captures,
                "--sources",
                self.work,
                "--evidence",
                self.out / "evidence.json",
                "--out",
                self.root / "repeat",
            ],
            capture_output=True,
            check=False,
        )
        self.assertEqual(replay.returncode, 1, replay.stderr)
        self.assertEqual(json.loads(replay.stdout), draft)


if __name__ == "__main__":
    unittest.main()
