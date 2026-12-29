"""Offline controls and optional pinned integration checks. See binding.md."""

import csv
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

MIRROR = os.getenv("WAVE32PART08_MIRROR")
PILOT = os.getenv("CAPTURE08_PILOT")
OBJECTS = os.getenv("CAPTURE08_OBJECTS")
TARGET = "net-misc/whatmask-1.2-r1"
BASE = "sys-libs/glibc-2.43-r7"
OTHER = "net-libs/libircclient-1.10-r1"
MANIFEST = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"


def write(path, obj):
    path.write_text(json.dumps(obj, indent=2) + "\n")


def read(path):
    return json.loads(path.read_bytes())


class Captures(unittest.TestCase):
    """Test-only link metadata. Neither pilot case is a wave32part08 capture."""

    @classmethod
    def setUpClass(cls):
        cls.targets = bind.pinned(bind.HERE / "targets.json", bind.TARGETS_SHA)
        if MIRROR:
            import extract

            tmp = tempfile.TemporaryDirectory()
            cls.addClassCleanup(tmp.cleanup)
            cls.work = Path(tmp.name) / "work"
            extract.prepare(cls.work, Path(MIRROR))

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.captures = self.root / "recaptured"
        self.draft = self.root / "draft.json"
        self.csv = self.root / "candidates.csv"
        self.out = self.root / "out"
        self.folder = self.capture(TARGET)
        self.links = self.folder / "records/links-bfd"
        self.raw = self.links / "link.json"
        self.scan([TARGET])
        self.digest = bind.sha(self.raw.read_bytes())
        self.package = self.data["packages"][TARGET]
        self.case = self.package["candidates"][self.digest]

    def capture(self, cpv, name="link.json", output="bin/one,two"):
        target = self.targets[cpv]
        root = self.captures / cpv.replace("/", "__")
        folder = root / "records/links-bfd"
        folder.mkdir(parents=True, exist_ok=True)
        (root / "status").write_text("0\n")
        write(root / "effective.json", {
            "LICENSE": target["license"], "RESTRICT": "",
            "A": Path(target["archive"]).name,
        })
        write(root / "records/installed.json", {
            "target": cpv,
            "packages": [{"cpv": BASE, "LICENSE": "LGPL-2.1+"}],
            "input_owners": {"/usr/lib64/libc.so.6": BASE},
        })
        category, pf = cpv.split("/")
        write(folder / name, {
            "argv0": "ld", "args": ["-o", output, "@./args", "local.o", "/tmp/cc123456.o"],
            "cwd": f"/var/tmp/portage/{cpv}/work/src", "flavor": "bfd", "mode": "bfd",
            "env": {"PF": pf, "CATEGORY": category, "EBUILD_PHASE": "compile"},
            "output": output, "output_kind": "exec", "exit": 0, "depfile": True,
            "output_size": 2, "output_sha256": "4" * 64,
            "inputs": [
                {"path": "local.o", "size": 3, "sha256": "1" * 64},
                {"path": "/lib64/libc.so.6", "real": "/usr/lib64/libc.so.6",
                 "size": 5, "sha256": "2" * 64},
            ],
            "response_files": [{"path": "./args", "size": 4, "sha256": "3" * 64}],
        })
        return root

    def scan(self, targets):
        data, self.inventory = review_owners.scan(self.captures, targets)
        data["release_matches"] = []
        data["snapshot"] = bind.sha(json.dumps([data, self.inventory], sort_keys=True).encode())
        self.data = data
        write(self.draft, data)
        self.rows = [
            [cpv, case["case_id"], digest, case["record"], case["output"]]
            for cpv, pkg in data["packages"].items()
            for digest, case in pkg["candidates"].items()
        ]
        self.select(self.rows)

    def select(self, rows, header=bind.HEADER):
        with self.csv.open("w", newline="") as stream:
            csv.writer(stream).writerows([header, *rows])

    def run_cli(self, error=None, work=None):
        result = subprocess.run([
            sys.executable, "-B", bind.__file__, "--captures", self.captures,
            "--candidates", self.csv, "--draft", self.draft,
            "--work", work or self.work, "--out", self.out,
        ], text=True, capture_output=True)
        if error is None:
            self.assertEqual(result.returncode, 0, result.stderr)
        else:
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn(error, result.stderr)
            self.assertFalse(self.out.exists())
        self.assertEqual(result.stdout, "")

    def test_csv(self):
        self.assertEqual(bind.selection(self.csv, self.targets)[TARGET][self.digest]["output"],
                         "bin/one,two")
        row = self.rows[0]
        for rows in ([], [row, row], [row[:-1]], [row + ["extra"]],
                     [row[:2] + ["X" * 64] + row[3:]],
                     [row[:3] + ["../link.json", row[4]]]):
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                self.select(rows)
                bind.selection(self.csv, self.targets)
        self.select([row], bind.HEADER[::-1])
        with self.assertRaisesRegex(ValueError, "header"):
            bind.selection(self.csv, self.targets)

    def test_capture_identity(self):
        row = bind.selection(self.csv, self.targets)[TARGET][self.digest]
        installed = read(self.folder / "records/installed.json")

        def check(selection, case):
            return bind.link(self.links, selection, case, installed, self.inventory[TARGET])

        self.assertEqual(check(row, self.case),
                         {"local.o": TARGET, "./args": TARGET, "/lib64/libc.so.6": BASE})
        for key, value in [("case_id", "0" * 24), ("output", "wrong")]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                check(dict(row, **{key: value}), self.case)
        for key, value in [
            ("cwd", "/"), ("record", "other.json"), ("inputs", {}), ("evidence", {}),
            ("input_owners", {"local.o": TARGET, "/lib64/libc.so.6": BASE}),
            ("input_owners", {**self.case["input_owners"], "./args": BASE}),
            ("input_owners", {**self.case["input_owners"], "extra": TARGET}),
            ("role", "shipped"), ("owners_reviewed", True),
        ]:
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "stale candidate"):
                check(row, dict(self.case, **{key: value}))
        original = read(self.raw)
        self.raw.write_bytes(self.raw.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "raw SHA-256"):
            check(row, self.case)
        for changes in [
            {"env": {"PF": "other-1"}}, {"cpv": OTHER}, {"flavor": "lld"},
            {"cwd": f"/var/tmp/portage/{OTHER}/work"}, {"depfile": False},
            {"output": "conftest"}, {"case_id": "1" * 24},
        ]:
            write(self.raw, original | changes)
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                check(dict(row, capture_sha256=bind.sha(self.raw.read_bytes())), self.case)

    def test_snapshot_files_and_terms(self):
        def check():
            return bind.metadata(self.folder, TARGET, self.package, self.targets[TARGET])

        for filename in ("effective.json", "records/installed.json"):
            path = self.folder / filename
            raw = path.read_bytes()
            path.write_bytes(raw + b"\n")
            with self.assertRaisesRegex(ValueError, "stale"):
                check()
            path.write_bytes(raw)
        effective = self.folder / "effective.json"
        original = read(effective)
        for change in [{"LICENSE": "MIT"}, {"RESTRICT": None}, {"A": "wrong.tar"}]:
            write(effective, original | change)
            self.package["effective_sha256"] = bind.sha(effective.read_bytes())
            with self.assertRaises(ValueError):
                check()
        write(effective, original)
        self.package["effective_sha256"] = bind.sha(effective.read_bytes())
        path = self.folder / "records/installed.json"
        info = read(path)
        for changed in [
            dict(info, target=OTHER),
            dict(info, packages=info["packages"] * 2),
            dict(info, packages=[{"cpv": TARGET, "LICENSE": "MIT"}]),
            dict(info, packages=[{"cpv": TARGET, "LICENSE": original["LICENSE"],
                                  "RESTRICT": "fetch"}]),
        ]:
            write(path, changed)
            self.package["installed_sha256"] = bind.sha(path.read_bytes())
            with self.assertRaises(ValueError):
                check()

    def test_owner_evidence(self):
        for value in ("mirror", "test? ( bindist )", "fetch"):
            data = deepcopy(self.data)
            info = review_owners.terms({"LICENSE": "LGPL-2.1+", "RESTRICT": value})
            data["owners"][BASE]["observations"][TARGET] = info
            with self.assertRaisesRegex(ValueError, "RESTRICT"):
                bind.check_owner(data, TARGET, BASE, info)
        terms = self.inventory[TARGET][BASE]
        for field, value in [("redistributable", True), ("license", "MIT"),
                             ("observations", {TARGET: dict(terms, restrict="")})]:
            data = deepcopy(self.data)
            data["owners"][BASE][field] = value
            with self.assertRaises(ValueError):
                bind.check_owner(data, TARGET, BASE, terms)

    def test_installed_restrictions(self):
        missing = review_owners.terms({"LICENSE": "MIT"})
        empty = review_owners.terms({"LICENSE": "MIT", "RESTRICT": ""})
        for observations, known in [({TARGET: empty}, True),
                                    ({TARGET: empty, OTHER: missing}, False)]:
            owners = {}
            recipe, = bind.shared_recipes({BASE: observations}, owners)
            self.assertEqual("RESTRICT" in recipe["flags"], known)
            self.assertEqual("restrict" in owners[BASE], known)
            self.assertIs(owners[BASE]["redistributable"], False)

    @unittest.skipUnless(MIRROR, "requires pinned offline mirror")
    def test_all_nine_sources(self):
        for cpv in self.targets:
            self.capture(cpv)
        self.scan(self.targets)
        self.run_cli()
        evidence = read(self.out / "evidence.json")
        draft = read(self.out / "notice-draft.json")
        gaps = read(self.out / "gaps.json")
        expected = read(self.work / "owners.json")["owners"]
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        self.assertEqual(evidence["packages"].keys(), expected.keys())
        self.assertEqual(len(expected), 9)
        self.assertTrue(gaps["snapshot_checked"])
        self.assertEqual(sum(len(row["member_gaps"]) for row in gaps["targets"].values()), 53)
        self.assertTrue(draft["review_required"])
        self.assertTrue(all(row["redistributable"] is False for row in draft["owners"].values()))
        self.assertEqual(draft["uncovered"].keys(), {BASE})
        self.assertIn(f"{BASE}: unknown RESTRICT", draft["issues"])
        self.assertIn(f"{BASE}: missing upstream attribution", draft["issues"])
        self.assertNotIn("restrict", evidence["owners"][BASE])
        self.assertEqual(len(gaps["shared_owners"][BASE]["uncovered"]), 9)
        self.assertIn("missing upstream attribution", gaps["shared_owners"][BASE]["issues"])
        for cpv, source in expected.items():
            self.assertEqual(evidence["owners"][cpv],
                             dict(source, restrict="", redistributable=False))
            name = f"notices/{cpv.replace('/', '__')}.txt"
            notice = (self.out / "notice-stage" / name).read_bytes()
            self.assertEqual(bind.sha(notice), draft["files"][name])
            for item in source["upstream"]:
                self.assertIn((self.work / "sources" / item["path"]).read_bytes(), notice)

    @unittest.skipUnless(MIRROR, "requires pinned offline mirror")
    def test_subset_and_multiple_records(self):
        self.capture(OTHER)
        self.capture(TARGET, "second.json", "other-output")
        self.capture(TARGET, "ignore.json", "unselected")
        self.scan([TARGET, OTHER])
        selected = [row for row in self.rows if row[0] == TARGET and row[3] != "ignore.json"]
        self.select(selected)
        (self.captures / OTHER.replace("/", "__")).rename(self.root / "outside")
        self.run_cli()
        evidence = read(self.out / "evidence.json")
        self.assertEqual(evidence["packages"].keys(), {TARGET})
        self.assertEqual(evidence["owners"].keys(), {TARGET, BASE})
        self.assertEqual(len(selected), 2)
        self.assertEqual(evidence["packages"][TARGET]["approved"], {
            row[2]: {"input_owners": self.case["input_owners"]} for row in selected
        })
        self.assertEqual(read(self.out / "base-recipes.json"),
                         [{"cpv": BASE, "flags": {"LICENSE": "LGPL-2.1+"}}])
        self.assertEqual(read(self.out / "recipes.json"),
                         [{"cpv": TARGET, "effective": read(self.folder / "effective.json")}])
        self.assertNotIn(OTHER, (self.out / "gaps.json").read_text())
        self.assertFalse(read(self.out / "gaps.json")["snapshot_checked"])

    @unittest.skipUnless(MIRROR, "requires pinned offline mirror")
    def test_conflicts_and_missing_evidence(self):
        other = self.capture(OTHER)
        for root, restrict in [(other, "test"), (self.folder, "")]:
            path = root / "records/installed.json"
            data = read(path)
            data["packages"][0]["RESTRICT"] = restrict
            write(path, data)
        self.scan([TARGET, OTHER])
        self.run_cli("conflicting RESTRICT")
        path = self.folder / "records/installed.json"
        data = read(path)
        data["input_owners"] = {}
        write(path, data)
        self.scan([TARGET])
        self.run_cli("unresolved owner")
        self.capture(TARGET)
        path = self.folder / "effective.json"
        write(path, dict(read(path), RESTRICT="foo? ( mirror )"))
        self.scan([TARGET])
        self.run_cli("blocked")

    @unittest.skipUnless(MIRROR, "requires pinned offline mirror")
    def test_tampered_or_ambiguous_inputs_leave_no_stage(self):
        bad = self.root / "bad"
        shutil.copytree(self.work, bad)
        path = bad / "owners.json"
        path.write_bytes(path.read_bytes() + b"\n")
        self.run_cli("untrusted owners.json", bad)
        shutil.copyfile(self.work / "owners.json", path)
        path = bad / "members.json"
        write(path, {TARGET: {}})
        self.run_cli("member inventory mismatch", bad)
        shutil.copyfile(self.work / "members.json", path)
        (bad / "sources/gentoo/licenses/GPL-2").write_text("changed")
        self.run_cli("SHA-256 mismatch", bad)
        duplicate = self.links / "copy.json"
        shutil.copyfile(self.raw, duplicate)
        self.run_cli("duplicate record")
        duplicate.unlink()
        duplicate.symlink_to(self.raw)
        self.run_cli("unsafe file")
        duplicate.unlink()
        write(self.draft, dict(self.data, snapshot="f" * 64))
        self.run_cli("stale ownership snapshot")
        self.draft.write_text('{"packages": {}, "packages": {}}')
        self.run_cli("duplicate key")
        self.out.symlink_to(self.root / "missing")
        self.run_cli("destination exists")
        self.assertTrue(self.out.is_symlink())

    @unittest.skipUnless(MIRROR and PILOT and OBJECTS, "requires mirror, pilot and release index")
    def test_both_reviewer_clis(self):
        import validate

        self.assertEqual(validate.file_hash(Path(OBJECTS)),
                         validate.PINS["release_files"]["objects.parquet"])
        # Exercise all four real base LICENSE expressions and missing restrictions.
        # The target and its link remain a local test fixture.
        base = read(Path(PILOT) / "base-recipes.json")
        path = self.folder / "records/installed.json"
        inst = read(path)
        inst["packages"] = [dict(row["flags"], cpv=row["cpv"]) for row in base]
        inst["input_owners"]["/usr/lib/gcc/link.rsp"] = "sys-devel/gcc-16.2.1_p20260926"
        write(path, inst)
        record = read(self.raw)
        record["inputs"].extend([
            {"path": "/etc/ld.so.conf", "sha256": "5" * 64, "size": 1},
            {"path": "/etc/ld.so.conf.d/05gcc-x86_64-pc-linux-gnu.conf",
             "sha256": "6" * 64, "size": 1},
        ])
        record["args"].append("@/usr/lib/gcc/link.rsp")
        record["response_files"].append(
            {"path": "/usr/lib/gcc/link.rsp", "sha256": "7" * 64, "size": 1}
        )
        write(self.raw, record)
        self.draft = self.root / "from-cli.json"
        subprocess.run([sys.executable, "-B", review_owners.__file__, "--captures", self.captures,
                        "--cpv", TARGET, "--release-objects", OBJECTS, "--out", self.draft],
                       check=True)
        digest = bind.sha(self.raw.read_bytes())
        case = read(self.draft)["packages"][TARGET]["candidates"][digest]
        self.select([[TARGET, case["case_id"], digest, self.raw.name, record["output"]]])
        self.run_cli()
        gaps = read(self.out / "gaps.json")
        self.assertEqual(len(gaps["targets"][TARGET]["possible_generators"]), 2)
        self.assertEqual(gaps["shared_owners"].keys(), {r["cpv"] for r in base})
        for row in gaps["shared_owners"].values():
            self.assertEqual(row["missing_restrict"], [TARGET])
        self.assertEqual(gaps["shared_owners"]["sys-devel/gcc-16.2.1_p20260926"]["uncovered"],
                         [[TARGET, digest, "response_files", "/usr/lib/gcc/link.rsp"]])
        result = subprocess.run([
            sys.executable, "-B", bind.review_notices.__file__,
            "--recipes", self.out / "recipes.json", "--base-recipes", self.out / "base-recipes.json",
            "--captures", self.captures, "--sources", self.work / "sources",
            "--evidence", self.out / "evidence.json", "--out", self.root / "second-stage",
        ], text=True, capture_output=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertEqual(json.loads(result.stdout), read(self.out / "notice-draft.json"))

    @unittest.skipUnless(MIRROR and PILOT, "requires mirror and complete public pilot")
    def test_public_pilot_is_foreign(self):
        import validate

        pilot = Path(PILOT)
        index = Path(MIRROR) / "sources.parquet"
        self.assertEqual(validate.validate(pilot, MANIFEST, index),
                         dict(packages=2, cases=2, objects=20, direct=2))
        fields = ["cpv", "file", "sha256", "size", "license"]
        sources = validate.release_rows(index, "src/sources.parquet", fields)
        self.assertCountEqual(
            [row for row in sources if row["cpv"] in self.targets],
            [dict(cpv=cpv, file=t["archive"], sha256=t["sha256"], license=t["license"],
                  size=(Path(MIRROR) / t["archive"]).stat().st_size)
             for cpv, t in self.targets.items()],
        )
        cases = validate.table(pilot, "invocations")
        self.assertTrue(self.targets.keys().isdisjoint(case["cpv"] for case in cases))
        restored = self.root / "restored"
        fetch = bind.HERE.parents[2] / "fetch-case.py"
        subprocess.run([sys.executable, "-B", fetch, "--base", pilot, "--out", restored,
                        *(case["case_id"] for case in cases)], check=True, capture_output=True)
        foreign = []
        for case in cases:
            path = restored / "cases" / (case["case_id"] + ".json")
            record = read(path)
            self.assertEqual(record["cpv"], case["cpv"])
            foreign.append([case["cpv"], case["case_id"], bind.sha(path.read_bytes()),
                            path.name, case["output"]])
        self.select(foreign)
        self.run_cli("no wave32part08")
        self.select([foreign[0], self.rows[0], foreign[1]])
        self.run_cli()
        self.assertEqual(read(self.out / "evidence.json")["packages"].keys(), {TARGET})
        license_root = self.work / "sources/gentoo/licenses"
        overlap = {p.name for p in license_root.iterdir()
                   if (pilot / "notices" / (p.name + ".txt")).exists()}
        self.assertEqual(overlap, {"BSD", "GPL-2", "GPL-3", "LGPL-2.1", "LGPL-3"})
        for key in overlap:
            self.assertEqual((license_root / key).read_bytes(),
                             (pilot / "notices" / (key + ".txt")).read_bytes())


if __name__ == "__main__":
    unittest.main()
