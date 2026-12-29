"""Private-format fixtures and optional offline public integration. See binding.md."""

import csv
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import bind_captures as bind
import review_owners as owners

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
TARGET = "net-dns/ndu-0.4-r4"
SECOND = "net-mail/ytnef-2.1.2"
LIB = "sys-libs/glibc-2.43-r7"
GENERATOR = "sys-apps/portage-3.0.83-r1"
CACHE = os.environ.get("ATTR10_CACHE")
PILOT = os.environ.get("BIND10_PILOT")
OBJECTS = os.environ.get("BIND10_OBJECTS")


def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2) + "\n")


def load(path):
    return owners.parse(path.read_bytes())


def write_csv(path, rows, header=bind.FIELDS):
    with path.open("w", newline="") as stream:
        csv.writer(stream).writerows([header, *rows])


def draft_rows(captures, targets):
    draft, inventory = owners.scan(captures, targets)
    rows = [
        [cpv, case["case_id"], digest, case["record"], case["output"]]
        for cpv, package in draft["packages"].items()
        for digest, case in package["candidates"].items()
    ]
    draft["release_matches"] = []
    draft["snapshot"] = owners.sha(json.dumps([draft, inventory], sort_keys=True).encode())
    return draft, rows


class Fixture(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.captures = self.root / "recaptured"
        self.csv = self.root / "candidates.csv"
        self.draft = self.root / "draft.json"
        self.out = self.root / "bound"
        self.folder = self.captures / TARGET.replace("/", "__")
        self.link = self.folder / "records/links-bfd/1.json"
        self.flags = self.folder / "effective.json"
        self.installed = self.folder / "records/installed.json"
        self.fixture(TARGET, "GPL-2", "ndu-0.4.tar.gz")

    def fixture(self, cpv, license, archive):
        # Test data only. Include a real-path owner, a generator hint and a response.
        folder = self.captures / cpv.replace("/", "__")
        save(folder / "effective.json", {"LICENSE": license, "RESTRICT": "", "A": archive})
        save(folder / "records/installed.json", {
            "target": cpv,
            "packages": [
                {"cpv": LIB, "LICENSE": "LGPL-2.1+", "RESTRICT": "test"},
                {"cpv": GENERATOR, "LICENSE": "GPL-2"},
            ],
            "input_owners": {"/usr/lib64/libc.so": LIB},
        })
        record = {
            "argv0": "ld", "cwd": f"/var/tmp/portage/{cpv}/work",
            "args": ["@./args", "-o", "out,1"], "output": "out,1",
            "env": {"CATEGORY": cpv.split("/")[0], "PF": cpv.split("/")[1]},
            "flavor": "bfd", "depfile": True, "exit": 0, "output_kind": "exec",
            "output_sha256": "1" * 64, "output_size": 4,
            "inputs": [
                {"path": "obj.o", "size": 6, "sha256": "2" * 64},
                {"path": "/lib64/libc.so", "real": "/usr/lib64/libc.so",
                 "size": 8, "sha256": "3" * 64},
                {"path": "/etc/ld.so.conf", "size": 1, "sha256": "4" * 64},
            ],
            "response_files": [{"path": "./args", "size": 3, "sha256": "5" * 64}],
        }
        save(folder / "records/links-bfd/1.json", record)
        save(folder / "records/links-bfd/probe.json", dict(record, output="conftest"))

    def verify(self, targets=(TARGET,), edit=None):
        draft, rows = draft_rows(self.captures, targets)
        if edit:
            edit(draft, rows)
        write_csv(self.csv, rows)
        selected, _ = bind.selection(self.csv, targets)
        return bind.verify(self.captures, draft, selected)


class Checks(Fixture):
    def test_header_empty_and_duplicates(self):
        _, rows = draft_rows(self.captures, [TARGET])
        for records in ([], rows * 2, [rows[0][:-1]], [rows[0] + ["extra"]]):
            write_csv(self.csv, records)
            with self.assertRaises(ValueError):
                bind.selection(self.csv, [TARGET])
        write_csv(self.csv, rows, list(reversed(bind.FIELDS)))
        with self.assertRaisesRegex(ValueError, "header"):
            bind.selection(self.csv, [TARGET])

    def test_candidate_identity(self):
        for key, value in enumerate((SECOND, "a" * 24, "b" * 64, "../1.json", "out")):
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.verify(edit=lambda _, rows: rows[0].__setitem__(key, value))

    def test_raw_hash_and_metadata(self):
        for path in (self.link, self.flags, self.installed):
            with self.subTest(file=path.name), self.assertRaisesRegex(ValueError, "SHA-256|stale"):
                self.verify(edit=lambda *_: path.write_bytes(path.read_bytes() + b" "))

    def test_stale_or_approved_draft(self):
        def candidate(draft, rows):
            return draft["packages"][TARGET]["candidates"][rows[0][2]]

        for edit in (
            lambda d, rows: candidate(d, rows)["input_owners"].pop("./args"),
            lambda d, rows: candidate(d, rows)["input_owners"].update({"obj.o": LIB}),
            lambda d, rows: candidate(d, rows)["inputs"].update({"foreign": "6" * 64}),
            lambda d, rows: candidate(d, rows).update(record="other.json"),
            lambda d, rows: candidate(d, rows).update(owners_reviewed=True),
            lambda d, _: d["owners"][LIB]["observations"][TARGET].update(restrict=""),
            lambda d, _: d["owners"][LIB].update(redistributable=True),
            lambda d, _: d["packages"][TARGET].update(approved={"x": {}}),
            lambda d, _: d.update(snapshot="0" * 64),
        ):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                self.verify(edit=edit)

    def test_wrong_package_even_in_fresh_draft(self):
        record = load(self.link)
        for change in ({"cpv": SECOND}, {"env": {"PF": "wrong-1"}},
                       {"cwd": record["cwd"].replace(TARGET, SECOND)},
                       {"case_id": "a" * 24}, {"mode": "lld"}):
            save(self.link, dict(record, **change))
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.verify()

    def test_unresolved_response_or_unknown_owner(self):
        record = load(self.link)
        record["response_files"][0]["path"] = "/tmp/unknown"
        save(self.link, record)
        with self.assertRaisesRegex(ValueError, "owner"):
            self.verify()
        self.fixture(TARGET, "GPL-2", "ndu-0.4.tar.gz")
        inst = load(self.installed)
        inst["packages"].pop(0)
        save(self.installed, inst)
        with self.assertRaisesRegex(ValueError, "owner"):
            self.verify()

    def test_ambiguous_or_unsafe_record(self):
        other = self.link.with_name("duplicate.json")
        with self.assertRaisesRegex(ValueError, "duplicate record"):
            self.verify(edit=lambda *_: shutil.copyfile(self.link, other))
        other.unlink()
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.verify(edit=lambda *_: other.symlink_to(self.link))

    def test_build_and_compile_archive(self):
        (self.folder / "archives").write_text("ndu-0.4.tar.gz\ndifferent.tar.gz\n")
        with self.assertRaisesRegex(ValueError, "compile A"):
            self.verify()
        (self.folder / "archives").write_text("ndu-0.4.tar.gz\n")
        (self.folder / "status").write_text("1\n")
        with self.assertRaisesRegex(ValueError, "build failed"):
            self.verify()

    def test_duplicate_json_key(self):
        def corrupt(_, rows):
            data = self.link.read_bytes().replace(b'"exit": 0', b'"exit": 1, "exit": 0')
            self.link.write_bytes(data)
            rows[0][2] = owners.sha(data)

        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.verify(edit=corrupt)

    def test_terms(self):
        flags = load(self.flags)
        for value in (None, "bindist", "use? ( mirror )", "fetch"):
            save(self.flags, dict(flags, RESTRICT=value))
            with self.subTest(restrict=value), self.assertRaisesRegex(ValueError, "RESTRICT"):
                self.verify()
        save(self.flags, flags)
        inst = load(self.installed)
        inst["packages"].append({"cpv": TARGET, "LICENSE": "MIT", "RESTRICT": ""})
        save(self.installed, inst)
        with self.assertRaisesRegex(ValueError, "disagree"):
            self.verify()

    def test_shared_terms(self):
        self.fixture(SECOND, "GPL-2+", "ytnef-2.1.2.tar.gz")
        inst = load(self.installed)
        for value in ("fetch", ""):
            inst["packages"][0]["RESTRICT"] = value
            save(self.installed, inst)
            with self.assertRaisesRegex(ValueError, "blocked|inconsistent"):
                self.verify([TARGET, SECOND])


@unittest.skipUnless(CACHE, "set ATTR10_CACHE to the extractor's verified cache")
class Pinned(Fixture):
    def setUp(self):
        super().setUp()
        import extract10
        self.work = self.root / "work"
        extract10.build(Path(CACHE), self.work)
        self.prepare()

    def prepare(self):
        draft, rows = draft_rows(self.captures, [TARGET])
        save(self.draft, draft)
        write_csv(self.csv, rows)

    def run_bind(self):
        bind.bind(self.captures, self.draft, self.csv, self.work, self.out)

    def test_mixed_subset_to_reviewer(self):
        self.fixture(SECOND, "GPL-2+", "ytnef-2.1.2.tar.gz")
        # The second record has a distinct command and a repeated target.
        save(self.link.with_name("2.json"), dict(load(self.link), args=["other.o"]))
        draft, rows = draft_rows(self.captures, [TARGET, SECOND])
        save(self.draft, draft)
        foreign = ["app-admin/fetchlog-1.6", "a" * 24, "b" * 64, "1.json", "fetchlog"]
        write_csv(self.csv, [foreign, rows[0], rows[2]])
        subprocess.run([
            sys.executable, "-B", HERE / "bind_captures.py", "--captures", self.captures,
            "--draft", self.draft, "--candidates", self.csv, "--work", self.work,
            "--out", self.out,
        ], check=True)
        evidence = load(self.out / "evidence.json")
        gaps = load(self.out / "gaps.json")
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        for path in self.out.iterdir():
            self.assertEqual(path.stat().st_mode & 0o777, 0o600)
        self.assertEqual(gaps["skipped_other_rows"], 1)
        self.assertEqual(set(gaps["targets"]), {TARGET, SECOND})
        self.assertEqual(set(gaps["shared_owners"]), {LIB, GENERATOR})
        self.assertIn("installed RESTRICT", gaps["shared_owners"][GENERATOR]["missing"])
        generated = gaps["shared_owners"][GENERATOR]
        self.assertEqual(generated["generator_hints"], generated["uses"])
        self.assertFalse(gaps["shared_owners"][LIB]["generator_hints"])
        self.assertNotIn("restrict", evidence["owners"][GENERATOR])
        self.assertEqual(evidence["owners"][LIB]["restrict"], "test")
        for cpv, _, digest, _, _ in [rows[0], rows[2]]:
            self.assertEqual(evidence["owners"][cpv]["restrict"], "")
            selected = evidence["packages"][cpv]["approved"]
            self.assertEqual(list(selected), [digest])
            self.assertEqual(list(selected[digest]), ["input_owners"])
            self.assertEqual(selected[digest]["input_owners"]["./args"], cpv)
        self.assertTrue(all(not r["redistributable"] for r in evidence["owners"].values()))
        result = subprocess.run([
            sys.executable, "-B", DEBUG / "review_notices.py",
            "--recipes", self.out / "recipes.json", "--base-recipes", self.out / "base-recipes.json",
            "--sources", self.work / "sources", "--evidence", self.out / "evidence.json",
            "--captures", self.captures, "--out", self.root / "stage",
        ], stdout=subprocess.PIPE)
        self.assertEqual(result.returncode, 1)
        review = json.loads(result.stdout)
        self.assertEqual(set(review["uncovered"]), {LIB, GENERATOR})
        for owner, uses in review["uncovered"].items():
            self.assertEqual(uses, gaps["shared_owners"][owner]["uses"])
            self.assertEqual(len(uses), 2)
        self.assertTrue(review["review_required"])
        self.assertIn(f"{GENERATOR}: unknown RESTRICT", review["issues"])
        self.assertIn("notices/GPL-2.txt", review["files"])
        with self.assertRaises(FileExistsError):
            self.run_bind()

    @unittest.skipUnless(OBJECTS, "set BIND10_OBJECTS to the release objects.parquet")
    def test_owner_cli_and_partial_batch(self):
        self.fixture(SECOND, "GPL-2+", "ytnef-2.1.2.tar.gz")
        save(self.link.with_name("2.json"), dict(load(self.link), args=["-o", "two"], output="two"))
        original = self.root / "owners.json"
        subprocess.run([
            sys.executable, "-B", DEBUG / "review_owners.py", "--cpv", TARGET, "--cpv", SECOND,
            "--captures", self.captures, "--release-objects", OBJECTS, "--out", original,
        ], check=True)
        self.draft = original
        package = load(original)["packages"][TARGET]
        rows = [[TARGET, case["case_id"], digest, case["record"], case["output"]]
                for digest, case in package["candidates"].items()]
        self.assertEqual(len(rows), 2)
        # The other draft member need not be present in this local subset.
        (self.captures / SECOND.replace("/", "__")).rename(self.root / "unselected")
        write_csv(self.csv, rows)
        self.run_bind()
        first = self.out
        data = load(first / "evidence.json")
        self.assertEqual(set(data["packages"]), {TARGET})
        self.assertEqual(set(data["packages"][TARGET]["approved"]), {row[2] for row in rows})
        self.out = self.root / "repeat"
        write_csv(self.csv, reversed(rows))
        self.run_bind()
        for path in first.iterdir():
            self.assertEqual(path.read_bytes(), (self.out / path.name).read_bytes())

    def test_license_archive_and_extraction_mismatch(self):
        flags = load(self.flags)
        for change in ({"LICENSE": "GPL-2+"}, {"A": "other.tar.gz"}):
            save(self.flags, dict(flags, **change))
            self.prepare()
            with self.assertRaisesRegex(ValueError, "mismatch"):
                self.run_bind()
            self.assertFalse(self.out.exists())
        save(self.flags, flags)
        self.prepare()
        for name in ("sources/wave32part10/notices/GPL-2.txt", "evidence.json"):
            (self.work / name).write_bytes(b"changed")
            with self.assertRaises(ValueError):
                self.run_bind()
            self.assertFalse(self.out.exists())


@unittest.skipUnless(PILOT, "set BIND10_PILOT to the complete pinned public part-01")
class Public(unittest.TestCase):
    def test_public_records(self):
        import validate
        pilot = Path(PILOT)
        digest = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
        self.assertEqual(validate.validate(pilot, digest),
                         dict(packages=2, cases=2, objects=20, direct=2))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            captures = root / "recaptured"
            subprocess.run([sys.executable, "-B", DEBUG.parent / "fetch-case.py",
                            "--base", pilot, "--out", root / "fetch"], check=True)
            # Test-only projections. The part lacks private raw records and VDB RESTRICT.
            recipes = {r["cpv"]: r["effective"] for r in load(pilot / "recipes.json")}
            base = [dict(cpv=r["cpv"], **r["flags"]) for r in load(pilot / "base-recipes.json")]
            expected = {}
            for case in validate.table(pilot, "invocations"):
                cpv = case["cpv"]
                record = load(root / "fetch/cases" / (case["case_id"] + ".json"))
                record.pop("case_id")  # Publication ID is not a raw-record ID.
                for key in ("output_kind", "output_size", "output_build_id"):
                    record[key] = case[key]
                expected[cpv] = {i["path"]: i["owner"] for i in case["inputs"]}
                installed = {k: v for k, v in expected[cpv].items()
                             if v != cpv and not k.startswith("/etc/ld.so.conf")}
                folder = captures / cpv.replace("/", "__")
                save(folder / "effective.json", recipes[cpv])
                save(folder / "records/installed.json",
                     dict(target=cpv, packages=base, input_owners=installed))
                save(folder / "records/links-bfd/public.json", record)
            draft, rows = draft_rows(captures, recipes)
            csv_path = root / "pilot.csv"
            write_csv(csv_path, rows)
            selected, _ = bind.selection(csv_path, recipes)
            packages, flags, shared, _ = bind.verify(captures, draft, selected)
            self.assertEqual(flags, recipes)
            self.assertEqual(len(shared), 4)
            for cpv, _, digest, _, _ in rows:
                self.assertEqual(packages[cpv]["approved"][digest]["input_owners"], expected[cpv])
            self.assertEqual(sum(len(mapping) for mapping in expected.values()), 38)
            with self.assertRaisesRegex(ValueError, "no wave32part10"):
                bind.selection(csv_path, {TARGET, SECOND})


if __name__ == "__main__":
    unittest.main()
