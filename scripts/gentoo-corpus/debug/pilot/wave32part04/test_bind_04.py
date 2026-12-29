"""Offline binding controls. See binding.md for the pinned integration inputs."""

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
import review_owners

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
TARGET = "app-text/bogosort-0.4.2-r1"
SECOND = "net-mail/isync-1.5.1"
BASE = "sys-libs/glibc-2.43-r7"
ARCHIVE = {"path": "distfiles/03/bogosort-0.4.2.tar.gz"}
FLAGS = {"A": "bogosort-0.4.2.tar.gz", "LICENSE": "GPL-2", "RESTRICT": ""}
CACHE = os.getenv("WAVE32PART04_CACHE")
PILOT = os.getenv("CAPTURE04_PILOT")
RELEASE = os.getenv("CAPTURE04_RELEASE")


def save(path, data):
    path.write_text(json.dumps(data, indent=2) + "\n")


def load(path):
    return bind.parse(path.read_bytes())


def csv_data(rows, header=bind.HEADER):
    text = io.StringIO(newline="")
    csv.writer(text).writerows([header, *rows])
    return text.getvalue().encode()


def fixture(root, cpv=TARGET, flags=FLAGS, base=None):
    """Test-only capture layout. These links do not represent Gentoo builds."""
    home = root / cpv.replace("/", "__")
    links = home / "records/links-bfd"
    links.mkdir(parents=True)
    save(home / "effective.json", flags)
    installed = {
        "target": cpv,
        "input_owners": {"/usr/lib64/libc.so": BASE} if base is None else {},
        "packages": [{"cpv": BASE, "LICENSE": "LGPL-2.1+"}] if base is None else base,
    }
    save(links.parent / "installed.json", installed)
    category, pf = cpv.split("/")
    record = {
        "argv0": "ld",
        "args": ["-o", "fixture,one", "@./args"],
        "env": {"CATEGORY": category, "PF": pf, "LD_RUN_PATH": "/test"},
        "cwd": f"/var/tmp/portage/{cpv}/work/example",
        "flavor": "bfd",
        "exit": 0,
        "output": "fixture,one",
        "output_sha256": "a" * 64,
        "output_size": 48,
        "output_kind": "dyn",
        "depfile": True,
        "inputs": [{"path": "main.o", "sha256": "b" * 64, "size": 32}],
        "response_files": [{"path": "./args", "sha256": "c" * 64, "size": 6}],
    }
    if base is None:
        record["inputs"].append(
            {"path": "/lib64/libc.so", "real": "/usr/lib64/libc.so", "sha256": "d" * 64, "size": 80}
        )
    save(links / "one.json", record)
    return home


def row(home, name="one.json"):
    raw = (home / "records/links-bfd" / name).read_bytes()
    rec = bind.parse(raw)
    return [
        home.name.replace("__", "/"),
        review_owners.dataset.case_id(rec),
        bind.sha(raw),
        name,
        rec["output"],
    ]


class Controls(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.home = fixture(self.root)
        self.link = self.home / "records/links-bfd/one.json"
        self.installed = self.home / "records/installed.json"
        self.draft, _ = review_owners.scan(self.root, [TARGET])
        self.package = self.draft["packages"][TARGET]
        self.row = row(self.home)

    def check(self):
        selected, _ = bind.selection(csv_data([self.row]), {TARGET})
        installed, _, inventory = bind.metadata(self.home, TARGET, self.package, ARCHIVE)
        return bind.records(self.home, TARGET, self.package, selected[TARGET], installed, inventory)

    def test_exact_inputs(self):
        cases, used = self.check()
        self.assertEqual(used, {TARGET, BASE})
        case = cases[self.row[2]]
        self.assertEqual(
            case["input_owners"],
            {
                "main.o": TARGET,
                "./args": TARGET,
                "/lib64/libc.so": BASE,
            },
        )
        self.assertEqual(case["inputs"]["./args"], "c" * 64)
        self.assertNotIn("role", case)

    def test_csv(self):
        for rows in ([], [self.row, self.row], [self.row[:-1]], [self.row + ["extra"]]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                bind.selection(csv_data(rows), {TARGET})
        with self.assertRaises(ValueError):
            bind.selection(csv_data([self.row], list(reversed(bind.HEADER))), {TARGET})
        for field, value in enumerate(("test/other-1", "e" * 24, "9" * 64, "../one.json", "old")):
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.row = row(self.home)
                self.row[field] = value
                self.check()

    def test_raw_bytes_and_symlinks(self):
        raw = self.link.read_bytes()
        self.link.write_bytes(raw + b"\n")
        with self.assertRaisesRegex(ValueError, "raw capture"):
            self.check()
        self.link.rename(self.root / "external")
        self.link.symlink_to(self.root / "external")
        with self.assertRaisesRegex(ValueError, "unsafe file"):
            self.check()

    def test_fresh_draft_cannot_fix_wrong_identity_or_unknown_owner(self):
        rec = load(self.link)
        for change in (
            {"cwd": rec["cwd"].replace("-r1", "-r10")},
            {"cpv": SECOND},
            {"env": {"PF": "other-1"}},
            {"env": {"EBUILD_PHASE": "configure"}},
            {"case_id": "e" * 24},
            {
                "args": ["@/tmp/unknown"],
                "response_files": [{"path": "/tmp/unknown", "sha256": "e" * 64, "size": 1}],
            },
        ):
            with self.subTest(change=change):
                save(self.link, rec | change)
                draft, _ = review_owners.scan(self.root, [TARGET])
                self.package = draft["packages"][TARGET]
                self.row = row(self.home)
                with self.assertRaises(ValueError):
                    self.check()

    def test_incomplete_record_with_matching_draft(self):
        rec = load(self.link)
        for change, reason in (
            ({"response_files": []}, "response files"),
            ({"args": ["@args"]}, "response files"),
            ({"inputs": [*rec["inputs"], rec["response_files"][0] | {"size": 1}]}, "input size"),
        ):
            with self.subTest(change=change):
                save(self.link, rec | change)
                self.row = row(self.home)
                draft, _ = review_owners.scan(self.root, [TARGET])
                self.package = draft["packages"][TARGET]
                self.assertIn(self.row[2], self.package["candidates"])
                with self.assertRaisesRegex(ValueError, reason):
                    self.check()

    def test_draft_candidate(self):
        case = self.package["candidates"][self.row[2]]
        for key, value in (
            ("inputs", {}),
            ("input_owners", {"main.o": TARGET}),
            ("input_owners", case["input_owners"] | {"./args": BASE}),
            ("evidence", {}),
            ("record", "other.json"),
            ("case_id", "a" * 24),
            ("role", "shipped"),
            ("owners_reviewed", True),
        ):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "stale draft"):
                self.package["candidates"][self.row[2]] = case | {key: value}
                self.check()

    def test_stale_metadata(self):
        for path in (self.home / "effective.json", self.installed):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.assertRaisesRegex(ValueError, "stale"):
                self.check()
            path.write_bytes(raw)
        for flags in ({"LICENSE": "GPL-2"}, FLAGS | {"A": "other.tar.gz"}):
            save(self.home / "effective.json", flags)
            self.package["effective_sha256"] = bind.sha((self.home / "effective.json").read_bytes())
            with self.assertRaises(ValueError):
                self.check()
        save(self.home / "effective.json", FLAGS)
        self.package["effective_sha256"] = bind.sha((self.home / "effective.json").read_bytes())
        inst = load(self.installed)
        for change in (
            {"target": SECOND},
            {"packages": inst["packages"] * 2},
            {"input_owners": []},
            {"packages": [{"cpv": TARGET, "LICENSE": "MIT", "RESTRICT": ""}]},
        ):
            save(self.installed, inst | change)
            self.package["installed_sha256"] = bind.sha(self.installed.read_bytes())
            with self.assertRaises(ValueError):
                self.check()

    def test_owner_evidence(self):
        original = self.draft["owners"][BASE]["observations"][TARGET]
        self.assertEqual(
            bind.owner_flags(self.draft, TARGET, BASE, original), {"LICENSE": "LGPL-2.1+"}
        )
        for key, value in (("license", "MIT"), ("restrict", "")):
            with self.assertRaises(ValueError):
                bind.owner_flags(self.draft, TARGET, BASE, original | {key: value})
        for value in ("fetch", "flag? ( mirror )", "bindist"):
            draft = deepcopy(self.draft)
            observed = bind.terms({"LICENSE": original["license"], "RESTRICT": value})
            draft["owners"][BASE]["observations"][TARGET] = observed
            with self.assertRaisesRegex(ValueError, "blocked"):
                bind.owner_flags(draft, TARGET, BASE, observed)
        self.draft["packages"][BASE] = {}
        with self.assertRaisesRegex(ValueError, "cross-target"):
            bind.owner_flags(self.draft, TARGET, BASE, original)

    def test_unpinned_work(self):
        save(self.root / "evidence.json", {"owners": {TARGET: {}}})
        out = self.root / "out"
        with self.assertRaisesRegex(ValueError, "extract04"):
            bind.bind(self.root, self.installed, self.link, self.root, out)
        self.assertFalse(out.exists())


@unittest.skipUnless(CACHE, "set WAVE32PART04_CACHE for offline extraction")
class Pinned(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        import extract04

        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.work = Path(temp.name) / "review"
        extract04.build(Path(CACHE), cls.work)
        cls.pinned = load(cls.work / "evidence.json")

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.captures = self.root / "recaptured"
        self.out = self.root / "out"
        self.draft = self.root / "draft.json"
        self.csv = self.root / "candidates.csv"

    def review(self, expected_exit):
        result = subprocess.run(
            [
                sys.executable,
                "-B",
                DEBUG / "review_notices.py",
                "--captures",
                self.captures,
                "--sources",
                self.out / "sources",
                "--recipes",
                self.out / "recipes.json",
                "--base-recipes",
                self.out / "base-recipes.json",
                "--evidence",
                self.out / "evidence.json",
                "--out",
                self.root / "stage",
            ],
            capture_output=True,
            check=False,
        )
        self.assertEqual(result.returncode, expected_exit, result.stderr)
        review = bind.parse(result.stdout)
        self.assertTrue(review["review_required"])
        for owner in review["owners"].values():
            self.assertIs(owner["redistributable"], False)
        return review

    def test_all_targets(self):
        rows = []
        for cpv, owner in self.pinned["owners"].items():
            archive = self.pinned["archives"][cpv]["path"]
            flags = {"A": Path(archive).name, "LICENSE": owner["license"], "RESTRICT": ""}
            rows.append(row(fixture(self.captures, cpv, flags, [])))
        save(self.draft, review_owners.scan(self.captures, self.pinned["owners"])[0])
        self.csv.write_bytes(csv_data(rows))
        bind.bind(self.captures, self.draft, self.csv, self.work, self.out)
        data = load(self.out / "evidence.json")
        self.assertEqual(len(data["packages"]), 9)
        self.assertEqual(sum(len(o["upstream"]) for o in data["owners"].values()), 368)
        self.assertEqual(data["archives"], self.pinned["archives"])
        self.assertEqual(self.review(0)["issues"], [])
        with self.assertRaises(FileExistsError):
            bind.bind(self.captures, self.draft, self.csv, self.work, self.out)

    def test_shared_owner_across_links(self):
        first = fixture(self.captures)
        second = fixture(self.captures, SECOND, {"LICENSE": "GPL-2", "RESTRICT": "test"})
        links = first / "records/links-bfd"
        record = load(links / "one.json")
        record.update(args=["-o", "fixture2", "@/lib64/libc.so"], output="fixture2")
        record["response_files"] = [record["inputs"].pop()]
        save(links / "two.json", record)
        selected = [row(second), row(first, "two.json"), row(first)]
        self.csv.write_bytes(csv_data(selected))

        def prepare():
            save(self.draft, review_owners.scan(self.captures, [TARGET, SECOND])[0])
            bind.bind(self.captures, self.draft, self.csv, self.work, self.out)

        def restrict(home, value):
            path = home / "records/installed.json"
            installed = load(path)
            installed["packages"][0]["RESTRICT"] = value
            save(path, installed)

        restrict(first, "")
        restrict(second, "test")
        with self.assertRaisesRegex(ValueError, "conflicting installed"):
            prepare()
        self.assertFalse(self.out.exists())
        restrict(second, "")
        prepare()
        gaps = load(self.out / "gaps.json")
        self.assertEqual(gaps["missing_capture_A"], [SECOND])
        self.assertEqual(gaps["unknown_restrict"], [])
        self.assertEqual(len(gaps["shared_owners"][BASE]), 3)
        self.assertIn(
            [TARGET, selected[1][2], "response_files", "/lib64/libc.so"],
            gaps["shared_owners"][BASE],
        )
        self.assertEqual(self.review(1)["uncovered"], gaps["shared_owners"])
        self.assertEqual(load(self.out / "evidence.json")["owners"][SECOND]["restrict"], "test")

    def test_duplicate_selected_bytes(self):
        home = fixture(self.captures)
        self.csv.write_bytes(csv_data([row(home)]))
        save(self.draft, review_owners.scan(self.captures, [TARGET])[0])
        link = home / "records/links-bfd/one.json"
        shutil.copyfile(link, link.with_name("alias.json"))
        with self.assertRaisesRegex(ValueError, "duplicate record"):
            bind.bind(self.captures, self.draft, self.csv, self.work, self.out)
        self.assertFalse(self.out.exists())

    def test_corruption(self):
        home = fixture(self.captures)
        self.csv.write_bytes(csv_data([row(home)]))
        for flags in (FLAGS | {"LICENSE": "GPL-2+"}, FLAGS | {"RESTRICT": "mirror"}):
            save(home / "effective.json", flags)
            save(self.draft, review_owners.scan(self.captures, [TARGET])[0])
            with self.assertRaises(ValueError):
                bind.bind(self.captures, self.draft, self.csv, self.work, self.out)
            self.assertFalse(self.out.exists())
        save(home / "effective.json", FLAGS)
        save(self.draft, review_owners.scan(self.captures, [TARGET])[0])
        copy = self.root / "damaged"
        shutil.copytree(self.work, copy)
        item = self.pinned["owners"][TARGET]["upstream"][0]
        (copy / "sources" / item["path"]).write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            bind.bind(self.captures, self.draft, self.csv, copy, self.out)
        self.assertFalse(self.out.exists())

    @unittest.skipUnless(PILOT and RELEASE, "set CAPTURE04_PILOT and CAPTURE04_RELEASE")
    def test_mixed_public_layout(self):
        import extract04
        import validate

        pilot, release = Path(PILOT), Path(RELEASE)
        objects = release / "objects.parquet"
        counts = validate.validate(pilot, extract04.PART_SUM, release / "sources.parquet", objects)
        self.assertEqual(counts, {"packages": 2, "cases": 2, "objects": 20, "direct": 2})
        actual = [
            r for r in validate.table(release, "sources") if r["cpv"] in self.pinned["owners"]
        ]
        self.assertCountEqual(
            actual,
            [
                {
                    "cpv": cpv,
                    "file": a["path"],
                    "size": a["size"],
                    "sha256": a["sha256"],
                    "license": self.pinned["owners"][cpv]["license"],
                }
                for cpv, a in self.pinned["archives"].items()
            ],
        )
        cases = validate.table(pilot, "invocations")
        self.assertTrue(all(c["cpv"] not in self.pinned["owners"] for c in cases))
        # Exercise the real public layouts as out-of-scope controls only.
        public = self.root / "restored"
        subprocess.run(
            [
                sys.executable,
                "-B",
                DEBUG.parent / "fetch-case.py",
                "--base",
                pilot,
                "--out",
                public,
                *(c["case_id"] for c in cases),
            ],
            check=True,
            capture_output=True,
        )
        rows = []
        for raw in (public / "cases").glob("*.json"):
            rec = load(raw)
            rows.append(
                [rec["cpv"], rec["case_id"], bind.sha(raw.read_bytes()), raw.name, rec["output"]]
            )
        self.assertEqual(len(rows), 2)
        with self.assertRaisesRegex(ValueError, "no wave32part04"):
            bind.selection(csv_data(rows), self.pinned["owners"])

        # Mirror the actual installed input paths in an isolated fixture.
        # The public base flags lack RESTRICT. No empty value may be inferred.
        base = [dict(cpv=r["cpv"], **r["flags"]) for r in load(pilot / "base-recipes.json")]
        home = fixture(self.captures, base=base)
        link = home / "records/links-bfd/one.json"
        rec = load(link)
        installed = load(home / "records/installed.json")
        for item in cases[0]["inputs"]:
            if item["owner"] != cases[0]["cpv"]:
                rec["inputs"].append({k: item[k] for k in ("path", "size", "sha256")})
                if not item["path"].startswith("/etc/ld.so.conf"):
                    installed["input_owners"][item["path"]] = item["owner"]
        save(home / "records/installed.json", installed)
        save(link, rec)
        save(link.with_name("unselected.json"), rec | {"output": "other", "args": ["other"]})
        rows.append(row(home))
        fixture(self.captures, SECOND, {"LICENSE": "GPL-2", "RESTRICT": ""}, [])
        subprocess.run(
            [
                sys.executable,
                "-B",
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
        self.csv.write_bytes(csv_data(rows))
        subprocess.run(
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
            check=True,
        )
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        evidence, gaps = load(self.out / "evidence.json"), load(self.out / "gaps.json")
        self.assertEqual(set(evidence["packages"]), {TARGET})
        self.assertEqual(set(evidence["packages"][TARGET]["approved"]), {rows[-1][2]})
        self.assertFalse(evidence["snapshot_checked"])
        self.assertEqual(gaps["ignored_rows"], 2)
        self.assertEqual(len(gaps["possible_generators"]), 2)
        self.assertEqual(set(gaps["shared_owners"]), {p["cpv"] for p in base})
        self.assertEqual(gaps["unknown_restrict"], sorted(gaps["shared_owners"]))
        self.assertNotIn(SECOND, evidence["owners"])
        self.assertFalse((self.out / "sources/wave32part04/isync-1.5.1").exists())
        review = self.review(1)
        self.assertEqual(review["uncovered"], gaps["shared_owners"])
        self.assertFalse(any(TARGET in issue for issue in review["issues"]))

        self.csv.write_bytes(csv_data([*rows, row(self.captures / SECOND.replace("/", "__"))]))
        full = self.root / "full"
        bind.bind(self.captures, self.draft, self.csv, self.work, full)
        self.assertTrue(load(full / "evidence.json")["snapshot_checked"])
        save(self.draft, load(self.draft) | {"snapshot": "0" * 64})
        with self.assertRaisesRegex(ValueError, "stale draft snapshot"):
            bind.bind(self.captures, self.draft, self.csv, self.work, self.root / "bad")


if __name__ == "__main__":
    unittest.main()
