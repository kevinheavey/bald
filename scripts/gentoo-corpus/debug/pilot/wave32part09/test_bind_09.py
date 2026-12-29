"""Offline checks. Constructed link records are test fixtures only. See binding.md."""

import csv
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from argparse import Namespace
from copy import deepcopy
from pathlib import Path

import bind_captures as bind
import review_notices
import review_owners

HERE = Path(__file__).resolve().parent
TARGET = "net-dns/mdns-repeater-1.11"
SECOND = "mail-filter/procmail-3.24-r1"
SHARED = "test/shared-1"
OTHER = "test/other-2"
LINK = "123-456.json"


def save(path, value):
    path.write_text(json.dumps(value, indent=1) + "\n")


def candidates(*rows):
    out = io.StringIO()
    csv.writer(out).writerows([bind.HEADER, *rows])
    return out.getvalue().encode()


def pick(draft, cpv, name=LINK):
    cases = draft["packages"][cpv]["candidates"]
    (digest,) = [digest for digest, c in cases.items() if c["record"] == name]
    return [cpv, cases[digest]["case_id"], digest, name, cases[digest]["output"]]


class Fixture(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.captures = self.root / "recaptured"
        self.folder = self.make_capture(TARGET)
        self.link = self.folder / "records/links-bfd" / LINK
        self.installed = self.folder / "records/installed.json"
        self.flags = self.folder / "effective.json"

    def make_capture(self, cpv):
        folder = self.captures / cpv.replace("/", "__")
        links = folder / "records/links-bfd"
        links.mkdir(parents=True)
        (folder / "status").write_text("0\n")
        flags = {"LICENSE": "GPL-2+", "RESTRICT": "", "A": "mdns-repeater-1.11.tar.gz"}
        if cpv == SECOND:
            flags.update(LICENSE="|| ( Artistic GPL-2 )", A="procmail-3.24.gh.tar.gz")
        save(folder / "effective.json", flags)
        save(
            folder / "records/installed.json",
            {
                "target": cpv,
                "packages": [
                    {"cpv": SHARED, "LICENSE": "MIT"},
                    {"cpv": "test/unused-1", "LICENSE": "ISC"},
                ],
                "input_owners": {"/usr/lib64/libx.so": SHARED, "/etc/link.rsp": SHARED},
            },
        )
        category, pf = cpv.split("/")
        rec = {
            "argv0": "ld",
            "args": ["-o", "a,b", "main.o", "/lib64/libx.so", "@/etc/link.rsp"],
            "cwd": f"/var/tmp/portage/{cpv}/work",
            "env": {"CATEGORY": category, "PF": pf, "LD_RUN_PATH": "/lib64"},
            "inputs": [
                {"path": "main.o", "sha256": "1" * 64, "size": 2},
                {
                    "path": "/lib64/libx.so",
                    "real": "/usr/lib64/libx.so",
                    "sha256": "2" * 64,
                    "size": 3,
                },
            ],
            "response_files": [
                {"path": "/etc/link.rsp", "sha256": "3" * 64, "size": 4}
            ],
            "flavor": "bfd",
            "exit": 0,
            "depfile": True,
            "output": "a,b",
            "output_kind": "exec",
            "output_size": 99,
            "output_sha256": "4" * 64,
        }
        save(links / LINK, rec)
        save(links / "probe.json", dict(rec, output="conftest"))
        # A different capture with the same normalized case_id.
        save(links / "again.json", dict(rec, seconds=1))
        return folder

    def scan(self, *targets):
        draft, inventory = review_owners.scan(self.captures, targets or [TARGET])
        draft["release_matches"] = []
        draft["snapshot"] = bind.sha(
            json.dumps([draft, inventory], sort_keys=True).encode()
        )
        return draft

    def capture(self, draft, row=None):
        rows = bind.selection(candidates(row or pick(draft, TARGET)), {TARGET})
        gaps = {
            "issues": [],
            "unresolved": [],
            "shared_owners": {},
            "generator_hints": [],
        }
        return bind.capture(self.captures, TARGET, rows[TARGET], draft, gaps)


class Checks(Fixture):
    def test_csv(self):
        row = pick(self.scan(), TARGET)
        self.assertEqual(row[-1], "a,b")
        self.assertIn(row[2], bind.selection(candidates(row), {TARGET})[TARGET])
        for data in (
            b"",
            candidates(),
            candidates(row).replace(b"case_id", b"case"),
            candidates(row[:-1]),
            candidates([*row, "extra"]),
            candidates(row, row),
            candidates([OTHER, *row[1:]]),
            candidates([TARGET, "0" * 23, *row[2:]]),
            candidates([*row[:2], "A" * 64, *row[3:]]),
            candidates([*row[:3], "../" + LINK, row[-1]]),
            candidates([*row[:3], "/tmp/x.json", row[-1]]),
        ):
            with self.subTest(data=data), self.assertRaises(ValueError):
                bind.selection(data, {TARGET})

    def test_multiple_records(self):
        data = json.loads(self.link.read_bytes())
        data.update(output="second", args=["-o", "second", *data["args"][2:]])
        save(self.link.with_name("second.json"), data)
        draft = self.scan()
        rows = candidates(pick(draft, TARGET), pick(draft, TARGET, "second.json"))
        selected = bind.selection(rows, {TARGET})[TARGET]
        gaps = {"shared_owners": {}}
        package, _, _ = bind.capture(self.captures, TARGET, selected, draft, gaps)
        self.assertEqual(package["approved"].keys(), selected.keys())
        self.assertEqual(len(gaps["shared_owners"][SHARED]), 4)
        repeated = candidates(pick(draft, TARGET), pick(draft, TARGET, "again.json"))
        with self.assertRaisesRegex(ValueError, "duplicate selection"):
            bind.selection(repeated, {TARGET})

    def test_identity(self):
        draft = self.scan()
        for column, value in [
            (1, "0" * 24),
            (2, "0" * 64),
            (3, "again.json"),
            (4, "other"),
        ]:
            row = pick(draft, TARGET)
            row[column] = value
            with self.subTest(column=column), self.assertRaises(ValueError):
                self.capture(draft, row)
        case = draft["packages"][TARGET]["candidates"][pick(draft, TARGET)[2]]
        case["case_id"] = "0" * 24  # even if the CSV agrees
        with self.assertRaisesRegex(ValueError, "identity mismatch"):
            self.capture(draft)

    def test_exact_bytes(self):
        draft = self.scan()
        for path in (self.flags, self.installed, self.link):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.capture(draft)
            path.write_bytes(raw)
        self.link.with_name("copy.json").write_bytes(self.link.read_bytes())
        with self.assertRaisesRegex(ValueError, "duplicate capture"):
            self.capture(draft)

    def test_symlink(self):
        draft = self.scan()
        outside = self.root / "other"
        self.link.rename(outside)
        self.link.symlink_to(outside)
        with self.assertRaisesRegex(ValueError, "unsafe file"):
            self.capture(draft)

    def test_target_and_link(self):
        original = json.loads(self.link.read_bytes())
        for patch in (
            {"cwd": f"/var/tmp/portage/{TARGET}-r1/work"},
            {"cpv": OTHER},
            {"env": {"PF": "other-2"}},
            {"env": {"EBUILD_PHASE": "configure"}},
            {"mode": "lld"},
        ):
            save(self.link, original | patch)
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                self.capture(self.scan())
        save(self.link, original)
        (self.folder / "status").write_text("1\n")
        with self.assertRaisesRegex(ValueError, "failed build"):
            self.capture(self.scan())

    def test_stale_owners_or_decisions(self):
        draft = self.scan()
        digest = pick(draft, TARGET)[2]
        for section, key, value in [
            ("input_owners", "main.o", SHARED),
            ("input_owners", "/etc/link.rsp", None),
            ("inputs", "/etc/link.rsp", "0" * 64),
            ("candidate", "role", "shipped"),
            ("candidate", "owners_reviewed", True),
            ("package", "approved", {digest: {}}),
            ("owner", "license", "GPL-3"),
            ("owner", "redistributable", True),
            ("observation", "restrict", ""),
            ("observation", "blocked", ["fetch"]),
        ]:
            changed = deepcopy(draft)
            package = changed["packages"][TARGET]
            case = package["candidates"][digest]
            owner = changed["owners"][SHARED]
            parts = dict(
                case,
                package=package,
                candidate=case,
                owner=owner,
                observation=owner["observations"][TARGET],
            )
            parts[section][key] = value
            with self.subTest(section=section, key=key), self.assertRaises(ValueError):
                self.capture(changed)

    def test_installed_conflicts(self):
        original = json.loads(self.installed.read_bytes())
        for key, value in [("LICENSE", "BSD"), ("RESTRICT", "bindist")]:
            inst = deepcopy(original)
            inst["packages"].append({"cpv": TARGET, key: value})
            save(self.installed, inst)
            with (
                self.subTest(key=key),
                self.assertRaisesRegex(ValueError, "conflicting " + key),
            ):
                self.capture(self.scan())
        original["input_owners"]["/lib64/libx.so"] = TARGET
        save(self.installed, original)
        with self.assertRaisesRegex(ValueError, "conflict"):
            self.capture(self.scan())

    def test_uninstalled_and_cross_target(self):
        data = json.loads(self.installed.read_bytes())
        data["packages"] = []
        save(self.installed, data)
        with self.assertRaisesRegex(ValueError, "absent from installed packages"):
            self.capture(self.scan())
        self.make_capture(SHARED)
        data["packages"] = [{"cpv": SHARED, "LICENSE": "GPL-2+", "RESTRICT": ""}]
        save(self.installed, data)
        with self.assertRaisesRegex(ValueError, "cross-target"):
            self.capture(self.scan(TARGET, SHARED))

    def test_wrong_installed_target(self):
        draft = self.scan()
        save(self.installed, {"target": OTHER})
        draft["packages"][TARGET]["installed_sha256"] = bind.sha(
            self.installed.read_bytes()
        )
        with self.assertRaisesRegex(ValueError, "installed target"):
            self.capture(draft)


@unittest.skipUnless(os.getenv("WAVE32PART09_CACHE"), "needs pinned source cache")
class Integration(Fixture):
    @classmethod
    def setUpClass(cls):
        import extract09

        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "review"
        extract09.build(Path(os.environ["WAVE32PART09_CACHE"]), cls.work)
        raw = (cls.work / "evidence.json").read_bytes()
        if bind.sha(raw) != bind.EXTRACT_SHA256:
            raise ValueError("unexpected pinned extractor result")
        cls.source = json.loads(raw)

    def setUp(self):
        super().setUp()
        self.out = self.root / "private"
        self.args = Namespace(
            captures=self.captures,
            draft=self.root / "owners.json",
            candidates=self.root / "candidates.csv",
            work=self.work,
            out=self.out,
        )

    def select(self, draft, *targets):
        save(self.args.draft, draft)
        self.args.candidates.write_bytes(
            candidates(*(pick(draft, t) for t in targets or [TARGET]))
        )

    def read(self, name):
        return json.loads((self.out / f"{name}.json").read_bytes())

    def stage(self):
        return review_notices.review(
            Namespace(
                recipes=self.out / "recipes.json",
                base_recipes=self.out / "base-recipes.json",
                captures=self.captures,
                sources=self.out / "sources",
                evidence=self.out / "evidence.json",
                public_part=None,
                out=self.root / "stage",
            )
        )

    def reject(self, message):
        with self.assertRaisesRegex(ValueError, message):
            bind.bind(self.args)
        self.assertFalse(self.out.exists())

    def test_mixed_subset(self):
        other = self.make_capture(OTHER)
        self.make_capture(SECOND)
        draft = self.scan(OTHER, SECOND, TARGET)
        self.select(draft, SECOND, OTHER, TARGET)
        other.rename(self.root / "unavailable")
        bind.bind(self.args)
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        evidence = self.read("evidence")
        self.assertTrue(evidence["review_required"])
        self.assertEqual(set(evidence["packages"]), {TARGET, SECOND})
        self.assertEqual(set(evidence["owners"]), {TARGET, SECOND, SHARED})
        self.assertEqual(set(evidence["archives"]), {TARGET, SECOND})
        for info in evidence["owners"].values():
            self.assertIs(info["redistributable"], False)
        self.assertNotIn(OTHER, json.dumps(evidence))
        self.assertNotIn("test/unused-1", json.dumps(evidence))
        for cpv in (TARGET, SECOND):
            digest = pick(draft, cpv)[2]
            package = evidence["packages"][cpv]
            self.assertEqual(set(package["records"]), {digest})
            self.assertEqual(package["records"][digest]["record"], LINK)
            self.assertEqual(
                package["approved"],
                {
                    digest: {
                        "input_owners": {
                            "/etc/link.rsp": SHARED,
                            "/lib64/libx.so": SHARED,
                            "main.o": cpv,
                        }
                    }
                },
            )
            self.assertEqual(
                evidence["owners"][cpv]["upstream"],
                self.source["owners"][cpv]["upstream"],
            )
            self.assertEqual(evidence["owners"][cpv]["restrict"], "")
        self.assertNotIn("restrict", evidence["owners"][SHARED])
        self.assertEqual(
            self.read("base-recipes"), [{"cpv": SHARED, "flags": {"LICENSE": "MIT"}}]
        )
        self.assertEqual(len(self.read("recipes")), 2)
        gaps = self.read("gaps")
        self.assertIn(f"{SHARED}: unknown RESTRICT", gaps["issues"])
        self.assertIn("Mixed draft: whole-batch snapshot not checked", gaps["issues"])
        self.assertIn("check grant", gaps["source_review"][SECOND]["member_gaps"])
        self.assertEqual(len(gaps["shared_owners"][SHARED]), 4)
        self.assertFalse(
            (self.out / "sources/wave32part09/qore-release-1.19.2").exists()
        )
        result = self.stage()
        self.assertEqual(result["uncovered"], gaps["shared_owners"])
        self.assertTrue(all(i.startswith(SHARED) for i in result["issues"]))
        for owner in result["owners"].values():
            self.assertIs(owner["redistributable"], False)
        self.assertIn("notices/Artistic.txt", result["files"])
        self.assertIn("notices/GPL-2.txt", result["files"])
        with self.assertRaisesRegex(ValueError, "destination exists"):
            bind.bind(self.args)
        self.assertEqual(evidence, self.read("evidence"))

    def test_unresolved_and_restricted(self):
        inst = json.loads(self.installed.read_bytes())
        del inst["input_owners"]["/etc/link.rsp"]
        inst["packages"][0]["RESTRICT"] = "test? ( fetch )"
        save(self.installed, inst)
        save(self.flags, {"LICENSE": "GPL-2+"})
        draft = self.scan()
        self.select(draft)
        bind.bind(self.args)
        gaps = self.read("gaps")
        self.assertIn(f"{TARGET}: unknown RESTRICT", gaps["issues"])
        self.assertIn(f"{SHARED}: blocked RESTRICT test? ( fetch )", gaps["issues"])
        self.assertEqual(
            gaps["unresolved"],
            [[TARGET, pick(draft, TARGET)[2], "response_files", "/etc/link.rsp"]],
        )
        self.assertNotIn("restrict", self.read("evidence")["owners"][TARGET])
        issues = self.stage()["issues"]
        for text in ("uncovered response_files", "unknown RESTRICT", "fetch"):
            self.assertIn(text, str(issues))

    def test_generated_owner_stays_a_hint(self):
        cpv = "sys-apps/portage-3.0.83-r1"
        inst = json.loads(self.installed.read_bytes())
        inst["packages"].append({"cpv": cpv, "LICENSE": "GPL-2"})
        save(self.installed, inst)
        raw = json.loads(self.link.read_bytes())
        raw["inputs"].append({"path": "/etc/ld.so.conf", "sha256": "5" * 64, "size": 5})
        save(self.link, raw)
        draft = self.scan()
        self.select(draft)
        bind.bind(self.args)
        gaps = self.read("gaps")
        self.assertEqual(gaps["generator_hints"], gaps["shared_owners"][cpv])
        self.assertEqual(gaps["generator_hints"][0][-1], "/etc/ld.so.conf")
        self.assertNotIn("upstream", self.read("evidence")["owners"][cpv])
        self.assertIn(cpv, self.stage()["uncovered"])

    def test_fresh_terms_and_archive(self):
        original = json.loads(self.flags.read_bytes())
        for key, value, error in [
            ("LICENSE", "GPL-2", "LICENSE mismatch"),
            ("A", "wrong.tar.gz", "archive mismatch"),
        ]:
            save(self.flags, original | {key: value})
            self.select(self.scan())
            self.reject(error)
        save(self.flags, original)
        inst = self.make_capture(SECOND) / "records/installed.json"
        data = json.loads(inst.read_bytes())
        data["packages"][0]["RESTRICT"] = ""
        save(inst, data)
        self.select(self.scan(TARGET, SECOND), TARGET, SECOND)
        self.reject("conflicting installed terms")

    def test_pins_and_atomic_output(self):
        self.select(dict(self.scan(), snapshot="0" * 64))
        self.reject("snapshot mismatch")
        self.select(self.scan())
        self.args.work = work = self.root / "bad"
        work.mkdir()
        source = work / "evidence.json"
        source.write_text("{}")
        self.reject("SHA-256 mismatch")
        source.write_bytes((self.work / "evidence.json").read_bytes())
        for item in self.source["owners"][TARGET]["upstream"]:
            dest = work / "sources" / item["path"]
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes((self.work / "sources" / item["path"]).read_bytes())
        generic = work / "sources/wave32part09/part/notices/GPL-2.txt"
        generic.parent.mkdir(parents=True)
        generic.write_bytes(b"modified")
        self.reject("SHA-256 mismatch")
        self.args.draft.write_text('{"owners":{},"owners":{}}')
        self.reject("duplicate key")

    @unittest.skipUnless(
        os.getenv("WAVE32PART09_PUBLIC"), "needs verified public pilot layout"
    )
    def test_public_pilot_and_cli(self):
        import validate

        public_root = Path(os.environ["WAVE32PART09_PUBLIC"])
        pilot = public_root / "pilot"
        sources = public_root / "sources.parquet"
        objects = public_root / "objects.parquet"
        manifest = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"
        self.assertEqual(
            validate.validate(pilot, manifest, sources, objects),
            {"packages": 2, "cases": 2, "objects": 20, "direct": 2},
        )
        rows = validate.table(public_root, "sources")
        terms = self.source["owners"]
        self.assertCountEqual(
            [r for r in rows if r["cpv"] in terms],
            [
                {
                    "cpv": cpv,
                    "file": a["path"],
                    "sha256": a["sha256"],
                    "size": a["size"],
                    "license": terms[cpv]["license"],
                }
                for cpv, a in self.source["archives"].items()
            ],
        )
        public = {r["cpv"] for r in validate.table(pilot, "invocations")}
        self.assertEqual(public, {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        self.assertTrue(public.isdisjoint(self.source["owners"]))
        # Only generic terms overlap. Never relabel a public case as a private one.
        for name in ("BSD", "GPL-2", "LGPL-2.1"):
            relative = f"notices/{name}.txt"
            self.assertEqual(
                (pilot / relative).read_bytes(),
                (self.work / "sources/wave32part09/part" / relative).read_bytes(),
            )

        python = [sys.executable, "-B"]
        subprocess.run(
            [
                *python,
                review_owners.__file__,
                "--captures",
                self.captures,
                "--cpv",
                TARGET,
                "--release-objects",
                objects,
                "--out",
                self.args.draft,
            ],
            check=True,
        )
        draft = json.loads(self.args.draft.read_bytes())
        self.args.candidates.write_bytes(candidates(pick(draft, TARGET)))
        command = [*python, HERE / "bind_captures.py"]
        for key, value in vars(self.args).items():
            command.extend(["--" + key, value])
        # The public replay evidence is not a source notice extraction.
        self.args.work = pilot
        self.reject("SHA-256 mismatch")
        self.args.work = self.work
        subprocess.run(command, check=True)
        self.assertEqual((self.out / "evidence.json").stat().st_mode & 0o777, 0o600)
        stage = subprocess.run(
            [
                *python,
                review_notices.__file__,
                "--captures",
                self.captures,
                "--recipes",
                self.out / "recipes.json",
                "--base-recipes",
                self.out / "base-recipes.json",
                "--sources",
                self.out / "sources",
                "--evidence",
                self.out / "evidence.json",
                "--out",
                self.root / "stage",
            ],
            check=False,
            capture_output=True,
        )
        self.assertEqual(stage.returncode, 1, stage.stderr)
        result = json.loads(stage.stdout)
        self.assertNotIn(TARGET, result["uncovered"])
        self.assertIn(SHARED, result["uncovered"])
        self.assertEqual(
            result["files"]["notices/GPL-2.txt"],
            bind.sha((pilot / "notices/GPL-2.txt").read_bytes()),
        )


if __name__ == "__main__":
    unittest.main()
