"""Offline binding checks. See binding.md for the pinned integration inputs."""

import contextlib
import csv
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.wave32part07 import bind_captures as bind
import review_owners as owners
from review_owners import parse, sha

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
TARGET = "net-misc/netmask-2.5.0"
OTHER = "net-misc/vconfig-1.9"
BASE = "sys-libs/glibc-2.43-r7"


def save(path, value):
    path.write_text(json.dumps(value, indent=1) + "\n")
    return path


def load(path):
    return parse(path.read_bytes())


class Fixture(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.captures = self.root / "recaptured"
        self.draft = self.root / "draft.json"
        self.csv = self.root / "candidates.csv"
        self.out = self.root / "bound"
        self.link = self.fixture(TARGET)
        self.refresh(TARGET)

    def folder(self, cpv):
        return self.captures / cpv.replace("/", "__")

    def fixture(self, cpv, license="GPL-2", archive=None):
        # Local wire-format fixtures only. Nothing here is a campaign capture.
        directory = self.folder(cpv)
        links = directory / "records/links-bfd"
        links.mkdir(parents=True)
        fields = dict(LICENSE=license, RESTRICT="")
        if archive:
            fields["A"] = archive
        save(directory / "effective.json", fields)
        save(
            links.parent / "installed.json",
            {
                "target": cpv,
                "packages": [dict(cpv=BASE, LICENSE="LGPL-2.1+", RESTRICT="test")],
                "input_owners": {"/usr/lib64/libc.so": BASE},
            },
        )
        return save(
            links / "123-456.json",
            {
                "argv0": "ld",
                "args": ["-o", "demo,one", "@args"],
                "cwd": f"/var/tmp/portage/{cpv}/work/src",
                "env": dict(zip(("CATEGORY", "PF"), cpv.split("/"))),
                "flavor": "bfd",
                "depfile": True,
                "exit": 0,
                "output": "demo,one",
                "output_kind": "dyn",
                "output_size": 12,
                "output_sha256": "a" * 64,
                "inputs": [
                    dict(path="demo.o", sha256="b" * 64, size=2),
                    dict(path="/lib64/libc.so", real="/usr/lib64/libc.so", sha256="c" * 64, size=3),
                ],
                "response_files": [dict(path="./args", sha256="d" * 64, size=4)],
            },
        )

    def refresh(self, *cpvs):
        draft, inventory = owners.scan(self.captures, cpvs)
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.draft, draft)
        self.select(draft)

    def select(self, draft):
        self.rows = [
            [cpv, case["case_id"], key, case["record"], case["output"]]
            for cpv, package in draft["packages"].items()
            for key, case in package["candidates"].items()
        ]
        self.write_csv(self.rows)

    def write_csv(self, rows):
        with self.csv.open("w", newline="") as f:
            csv.writer(f).writerows([bind.HEADER, *rows])


class Records(Fixture):
    def check(self):
        package = load(self.draft)["packages"][TARGET]
        _, cid, digest, name, out = self.rows[0]
        return bind.check_link(
            TARGET,
            digest,
            (cid, name, out),
            package["candidates"][digest],
            *bind.read_package(self.captures, TARGET, package),
        )

    def test_matching_paths(self):
        self.assertEqual(
            self.check()["input_owners"],
            {
                "demo.o": TARGET,
                "/lib64/libc.so": BASE,
                "./args": TARGET,
            },
        )
        self.link.write_bytes(self.link.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "raw capture"):
            self.check()

    def test_identity_and_owners(self):
        saved = load(self.draft)
        case = saved["packages"][TARGET]["candidates"][self.rows[0][2]]
        for key, value in (
            ("case_id", "1" * 24),
            ("output", "other"),
            ("record", "wrong.json"),
            ("role", "shipped"),
            ("inputs", {}),
            ("evidence", {}),
            ("owners_reviewed", True),
            ("input_owners", {"demo.o": TARGET}),
        ):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "stale candidate"):
                saved["packages"][TARGET]["candidates"][self.rows[0][2]] = {**case, key: value}
                save(self.draft, saved)
                self.check()

    def test_bad_raw_identity_even_with_fresh_draft(self):
        original = load(self.link)
        for change in (
            {"cpv": OTHER},
            {"env": {"PF": "netmask-2.5.0-r1"}},
            {"cwd": "/var/tmp/portage/" + TARGET + "-r1/work"},
            {"case_id": "1" * 24},
            {"mode": "test-bfd"},
            {"response_files": [dict(path="/unknown", sha256="c" * 64, size=3)]},
        ):
            with self.subTest(change=change):
                save(self.link, original | change)
                self.refresh(TARGET)
                with self.assertRaises(ValueError):
                    self.check()

    def test_selection(self):
        (row,) = self.rows
        for bad in (
            [],
            [row, row],
            [row[:-1]],
            [row + ["extra"]],
            [[OTHER, *row[1:]]],
            [[TARGET, "X" * 24, *row[2:]]],
            [[*row[:2], "A" * 64, *row[3:]]],
            [[*row[:3], "../link.json", row[4]]],
        ):
            with self.subTest(rows=bad), self.assertRaises(ValueError):
                self.write_csv(bad)
                bind.selection(self.csv.read_bytes(), {TARGET})
        with self.assertRaises(ValueError):
            bind.selection(b"cpv,capture_sha256,case_id,record,output\n", {TARGET})

    def test_snapshot_files(self):
        for path in (
            self.folder(TARGET) / "effective.json",
            self.link.parents[1] / "installed.json",
        ):
            with self.subTest(path=path):
                raw = path.read_bytes()
                path.write_bytes(raw + b"\n")
                with self.assertRaisesRegex(ValueError, "stale effective or installed"):
                    self.check()
                path.write_bytes(raw)
        self.link.rename(self.root / "outside")
        self.link.symlink_to(self.root / "outside")
        with self.assertRaisesRegex(ValueError, "unsafe file"):
            self.check()

    def test_installed_target_and_failed_build(self):
        status = self.folder(TARGET) / "status"
        status.write_text("1\n")
        with self.assertRaisesRegex(ValueError, "failed build"):
            self.check()
        status.write_text("0\n")
        path = self.folder(TARGET) / "records/installed.json"
        save(path, dict(load(path), target=OTHER))
        draft = load(self.draft)
        draft["packages"][TARGET]["installed_sha256"] = sha(path.read_bytes())
        save(self.draft, draft)
        with self.assertRaisesRegex(ValueError, "invalid installed target"):
            self.check()


@unittest.skipUnless(os.getenv("ATTR07_CACHE"), "requires pinned ATTR07_CACHE")
class Pinned(Fixture):
    @classmethod
    def setUpClass(cls):
        from pilot.wave32part07 import extract07

        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "extracted"
        extract07.build(Path(os.environ["ATTR07_CACHE"]), cls.work)

    def args(self, work=None):
        return [
            "--captures",
            str(self.captures),
            "--draft",
            str(self.draft),
            "--candidates",
            str(self.csv),
            "--work",
            str(work or self.work),
            "--out",
            str(self.out),
        ]

    def reject(self, message, work=None):
        err = io.StringIO()
        with contextlib.redirect_stderr(err), self.assertRaises(SystemExit) as exit:
            bind.main(self.args(work))
        self.assertEqual(exit.exception.code, 2)
        self.assertIn(message, err.getvalue())
        self.assertFalse(self.out.exists())

    def run_cli(self):
        proc = subprocess.run(
            [sys.executable, "-B", HERE / "bind_captures.py", *self.args()],
            text=True,
            capture_output=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        self.assertEqual((self.out / "evidence.json").stat().st_mode & 0o077, 0)
        return parse(proc.stdout)

    def test_pinned_sources_and_notice_reviewer(self):
        source = load(self.work / "evidence.json")
        archives = load(self.work / "archives.json")
        for cpv, info in source["owners"].items():
            if cpv == TARGET:
                save(
                    self.folder(cpv) / "effective.json",
                    dict(LICENSE=info["license"], RESTRICT="", A=archives[cpv]["file"]),
                )
            else:
                self.fixture(cpv, info["license"], archives[cpv]["file"])
        self.refresh(*archives)
        self.assertEqual(
            self.run_cli(), dict(targets=9, captures=9, shared_owners=1, review_required=True)
        )
        evidence = load(self.out / "evidence.json")
        draft = load(self.out / "notice-draft.json")
        gaps = load(self.out / "gaps.json")
        self.assertEqual(set(evidence["packages"]), set(archives))
        self.assertTrue(gaps["whole_snapshot_checked"])
        for cpv, expected in source["owners"].items():
            self.assertEqual(
                evidence["owners"][cpv], dict(expected, restrict="", redistributable=False)
            )
            self.assertFalse(gaps["targets"][cpv]["missing_compile_A"])
        self.assertEqual(sum(len(t["no_notice_ranges"]) for t in gaps["targets"].values()), 423)
        self.assertEqual(len(draft["files"]), 17)
        self.assertTrue(draft["review_required"])
        self.assertTrue(all(v["redistributable"] is False for v in draft["owners"].values()))
        self.assertEqual(set(draft["uncovered"]), {BASE})
        self.assertEqual(len(draft["uncovered"][BASE]), 9)
        self.assertEqual(
            draft["issues"],
            [f"{BASE}: missing upstream attribution", f"{BASE}: missing license text LGPL-2.1"],
        )
        self.assertEqual(evidence["owners"][BASE]["restrict"], "test")
        self.assertEqual(set(gaps["shared_owners"]), {BASE})
        self.assertTrue((self.out / "notice-stage/notices/net-misc__netmask-2.5.0.txt").is_file())
        # The staged inputs must also work directly with the offline reviewer.
        check = subprocess.run(
            [
                sys.executable,
                "-B",
                DEBUG / "review_notices.py",
                "--recipes",
                self.out / "recipes.json",
                "--base-recipes",
                self.out / "base-recipes.json",
                "--captures",
                self.captures,
                "--evidence",
                self.out / "evidence.json",
                "--sources",
                self.work / "sources",
                "--out",
                self.root / "recheck",
            ],
            capture_output=True,
        )
        self.assertEqual(check.returncode, 1, check.stderr)
        self.assertEqual(check.stdout, (self.out / "notice-draft.json").read_bytes())
        original = (self.out / "evidence.json").read_bytes()
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            bind.main(self.args())
        self.assertEqual(original, (self.out / "evidence.json").read_bytes())

    def test_subset_and_missing_restrict(self):
        self.fixture(OTHER)
        inst = self.folder(OTHER) / "records/installed.json"
        raw = load(inst)
        del raw["packages"][0]["RESTRICT"]
        save(inst, raw)
        record = load(self.link)
        save(self.link.with_name("another.json"), dict(record, args=["-lsomething"]))
        save(self.link.with_name("unused.json"), dict(record, args=["-lunused"]))
        self.refresh(TARGET, OTHER)
        chosen = [r for r in self.rows if r[3] != "unused.json"]
        self.write_csv(chosen)
        self.assertEqual(self.run_cli()["captures"], 3)
        evidence = load(self.out / "evidence.json")
        self.assertNotIn("restrict", evidence["owners"][BASE])
        self.assertNotIn("RESTRICT", load(self.out / "base-recipes.json")[0]["flags"])
        for cpv, cid, digest, record, output in chosen:
            selection = evidence["packages"][cpv]["approved"][digest]
            self.assertEqual(
                selection,
                dict(
                    case_id=cid,
                    record=record,
                    output=output,
                    input_owners={"demo.o": cpv, "/lib64/libc.so": BASE, "./args": cpv},
                ),
            )
        gaps = load(self.out / "gaps.json")
        self.assertEqual(gaps["shared_owners"][BASE]["missing_restrict_for"], [OTHER])
        self.assertIn(f"{BASE}: unknown RESTRICT", load(self.out / "notice-draft.json")["issues"])

    def test_target_only(self):
        record = load(self.link)
        record["inputs"].pop()
        save(self.link, record)
        self.refresh(TARGET)
        self.assertEqual(self.run_cli()["shared_owners"], 0)
        self.assertEqual(load(self.out / "base-recipes.json"), [])
        draft = load(self.out / "notice-draft.json")
        self.assertEqual(draft["issues"], [])
        self.assertIs(draft["owners"][TARGET]["redistributable"], False)
        self.assertTrue(load(self.out / "gaps.json")["targets"][TARGET]["missing_compile_A"])

    def test_generated_owner_suggestion(self):
        portage = "sys-apps/portage-3.0.83-r1"
        record = load(self.link)
        record["inputs"].append(dict(path="/etc/ld.so.conf", sha256="e" * 64, size=1))
        save(self.link, record)
        path = self.folder(TARGET) / "records/installed.json"
        inst = load(path)
        inst["packages"].append(dict(cpv=portage, LICENSE="GPL-2"))
        save(path, inst)
        self.refresh(TARGET)
        self.assertEqual(self.run_cli()["shared_owners"], 2)
        gaps = load(self.out / "gaps.json")
        self.assertEqual(
            gaps["targets"][TARGET]["possible_generators"], {"/etc/ld.so.conf": [portage]}
        )
        self.assertEqual(gaps["shared_owners"][portage]["missing_restrict_for"], [TARGET])

    def test_corrupt_or_edited_draft(self):
        original = load(self.draft)
        save(self.draft, dict(original, snapshot="0" * 64))
        self.reject("snapshot mismatch")
        package = original["packages"][TARGET]
        package["approved"] = package["candidates"]
        save(self.draft, original)
        self.reject("original package draft")
        package["approved"] = {}
        original["owners"][BASE]["redistributable"] = True
        save(self.draft, original)
        self.reject("unedited owner draft")

    def test_cross_target(self):
        self.fixture(OTHER)
        path = self.folder(TARGET) / "records/installed.json"
        inst = load(path)
        inst["packages"].append(dict(cpv=OTHER, LICENSE="GPL-2", RESTRICT=""))
        inst["input_owners"]["/usr/lib64/libc.so"] = OTHER
        save(path, inst)
        self.refresh(TARGET, OTHER)
        self.reject("cross-target owner")

    def test_tampered_evidence(self):
        for name in ("evidence.json", "archives.json"):
            bad = self.root / name
            bad.mkdir()
            save(bad / name, {})
            if name == "archives.json":
                shutil.copyfile(self.work / "evidence.json", bad / "evidence.json")
            with self.subTest(name=name):
                self.reject("SHA-256 mismatch", bad)
        bad = self.root / "bad"
        bad.mkdir()
        for name in ("evidence.json", "archives.json"):
            shutil.copyfile(self.work / name, bad / name)
        path = load(self.work / "evidence.json")["owners"][TARGET]["upstream"][0]["path"]
        altered = bad / "sources" / path
        altered.parent.mkdir(parents=True)
        altered.write_text("replacement")
        self.reject("SHA-256 mismatch", bad)

    def test_wrong_case_output_or_duplicate_bytes(self):
        row = self.rows[0].copy()
        row[2] = "0" * 64
        self.write_csv([row])
        self.reject("capture absent from draft")
        for col, value in ((1, "1" * 24), (4, "wrong")):
            row = self.rows[0].copy()
            row[col] = value
            self.write_csv([row])
            self.reject("case identity or output mismatch")
        self.write_csv(self.rows)
        shutil.copyfile(self.link, self.link.with_name("copy.json"))
        self.reject("duplicate record")

    def test_terms(self):
        fields = self.folder(TARGET) / "effective.json"
        for flags, reason in (
            (dict(LICENSE="MIT", RESTRICT=""), "effective LICENSE"),
            (dict(LICENSE="GPL-2"), "RESTRICT"),
            (dict(LICENSE="GPL-2", RESTRICT="foo? ( mirror )"), "RESTRICT"),
            (dict(LICENSE="GPL-2", RESTRICT="", A="wrong.tar"), "compile A"),
        ):
            save(fields, flags)
            self.refresh(TARGET)
            self.reject(reason)

    def test_installed_and_observed_terms(self):
        doc = load(self.draft)
        doc["owners"][BASE]["observations"][TARGET]["restrict"] = ""
        save(self.draft, doc)
        self.reject("observation")
        self.fixture(OTHER)
        path = self.folder(OTHER) / "records/installed.json"
        inst = load(path)
        for restriction in ("fetch", "bindist", ""):
            inst["packages"][0]["RESTRICT"] = restriction
            save(path, inst)
            self.refresh(TARGET, OTHER)
            self.reject("RESTRICT")
        inst["packages"].append(dict(cpv=OTHER, LICENSE="MIT", RESTRICT=""))
        save(path, inst)
        self.refresh(OTHER)
        self.reject("conflicting installed LICENSE")

    @unittest.skipUnless(
        os.getenv("BIND07_PILOT") and os.getenv("BIND07_OBJECTS"),
        "requires the public pilot and release objects index",
    )
    def test_public_mixed_batch(self):
        from pilot.wave32part07 import extract07
        import validate

        pilot = Path(os.environ["BIND07_PILOT"])
        objects = Path(os.environ["BIND07_OBJECTS"])
        index = Path(os.environ["ATTR07_CACHE"]) / extract07.sources.REV / "sources.parquet"
        self.assertEqual(
            validate.validate(pilot, extract07.SUM, index, objects),
            dict(packages=2, cases=2, objects=20, direct=2),
        )
        public = validate.index(load(pilot / "recipes.json"))
        cases = validate.index(validate.table(pilot, "invocations"))
        base = load(pilot / "base-recipes.json")
        # Restore public cases with their own CPVs. The private installed.json
        # isn't published. Project only recorded flags and paths into test rows.
        restored = self.root / "restored"
        subprocess.run(
            [
                sys.executable,
                "-B",
                DEBUG.parent / "fetch-case.py",
                "--base",
                pilot,
                "--out",
                restored,
                *[c["case_id"] for c in cases.values()],
            ],
            check=True,
            capture_output=True,
        )
        cmd = [
            sys.executable,
            "-B",
            DEBUG / "review_owners.py",
            "--captures",
            self.captures,
            "--release-objects",
            objects,
            "--out",
            self.root / "mixed.json",
            "--cpv",
            TARGET,
        ]
        for cpv, row in cases.items():
            cmd.extend(["--cpv", cpv])
            folder = self.folder(cpv)
            links = folder / "records/links-bfd"
            links.mkdir(parents=True)
            save(folder / "effective.json", public[cpv]["effective"])
            save(
                links.parent / "installed.json",
                {
                    "target": cpv,
                    "packages": [dict(cpv=r["cpv"], **r["flags"]) for r in base],
                    "input_owners": {
                        i["path"]: i["owner"] for i in row["inputs"] if i["owner"] != cpv
                    },
                },
            )
            name = row["case_id"] + ".json"
            record = load(restored / "cases" / name)
            save(
                links / name,
                dict(record, output_size=row["output_size"], output_kind=row["output_kind"]),
            )
        # A shortened fixture LICENSE conflicts with the public glibc expression.
        self.refresh(TARGET, *public)
        self.reject("inconsistent LICENSE")
        path = self.folder(TARGET) / "records/installed.json"
        installed = load(path)
        installed["packages"] = [dict(cpv=BASE, **validate.index(base)[BASE]["flags"])]
        save(path, installed)
        subprocess.run(cmd, check=True)
        self.draft = self.root / "mixed.json"
        mixed = load(self.draft)
        self.select(mixed)
        self.assertEqual(
            {r[1] for r in self.rows if r[0] in public}, {row["case_id"] for row in cases.values()}
        )
        for cpv, cid, digest, name, output in self.rows:
            if cpv not in public:
                continue
            package = mixed["packages"][cpv]
            actual = bind.check_link(
                cpv,
                digest,
                (cid, name, output),
                package["candidates"][digest],
                *bind.read_package(self.captures, cpv, package),
            )
            self.assertEqual(
                actual["input_owners"], {i["path"]: i["owner"] for i in cases[cpv]["inputs"]}
            )
            self.folder(cpv).rename(self.root / self.folder(cpv).name)
        self.write_csv([r for r in self.rows if r[0] in public])
        self.reject("no wave32part07 candidates")
        self.write_csv(self.rows)
        self.assertEqual(self.run_cli()["captures"], 1)
        self.assertEqual(load(self.out / "gaps.json")["skipped_cpvs"], sorted(public))
        self.assertFalse(load(self.out / "gaps.json")["whole_snapshot_checked"])
        self.assertEqual(set(load(self.out / "evidence.json")["packages"]), {TARGET})


if __name__ == "__main__":
    unittest.main()
