"""Offline controls for the ncurses supplement. See binding35.md for real inputs."""

import csv
import io
import json
import os
import subprocess
import sys
import tempfile
import unittest
from argparse import Namespace
from contextlib import redirect_stderr
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

import bind35 as bind
import zstandard
from bind35 import NC, owners, parse, sha

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
TARGET = "app-test/example-1.2-r3"
PUBLIC = os.getenv("BIND35_TERMINALBASE")


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()
    path.write_bytes(data)
    return sha(data)


def select(path, draft, targets):
    with path.open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(bind.HEADER)
        for cpv in targets:
            for digest, row in draft["packages"][cpv]["candidates"].items():
                writer.writerow(
                    [cpv, row["case_id"], digest, row["record"], row["output"]]
                )


class Fixture(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name)
        self.work = root / "stage"
        self.captures = root / "recaptured"
        self.draft = root / "draft.json"
        self.csv = root / "candidates.csv"
        self.out = root / "out"

    def argv(self, *extra):
        args = [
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
            *extra,
        ]
        return list(map(str, args))

    def run_join(self, status, *extra):
        self.out = self.root / f"result-{len(list(self.root.iterdir()))}"
        self.assertEqual(bind.main(self.argv(*extra)), status)
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        for path in self.out.iterdir():
            self.assertEqual(path.stat().st_mode & 0o777, 0o600)
        evidence = parse((self.out / "evidence.json").read_bytes())
        self.assertEqual(set(evidence), {"owners", "review_required"})
        self.assertIs(evidence["review_required"], True)
        self.assertEqual(set(evidence["owners"]), {NC} if status == 0 else set())
        for key in ("approved", "redistributable", "role", "owners_reviewed"):
            self.assertNotIn('"' + key + '"', json.dumps(evidence))
        report = parse((self.out / "gaps.json").read_bytes())
        self.assertEqual(bool(report["issues"]), bool(status))
        self.assertTrue(report["gaps"])
        return evidence, report

    def reject(self, text, *extra):
        errors = io.StringIO()
        with redirect_stderr(errors), self.assertRaises(SystemExit) as error:
            bind.main(self.argv(*extra))
        self.assertEqual(error.exception.code, 2)
        self.assertIn(text, errors.getvalue())
        self.assertFalse(self.out.exists())


class Binding(Fixture):
    def setUp(self):
        super().setUp()
        data = (HERE / "evidence.json").read_bytes()
        self.assertEqual(sha(data), bind.EVIDENCE)
        source = parse(data)
        self.info = info = source["owners"][NC]
        # Use the real path tuples and small local stand-ins for untracked texts
        # and recipes. Replace only the outer pin, only within these controls.
        flags = {
            "LICENSE": "MIT",
            "USE": "amd64 tinfo",
            "CFLAGS": "-O2 -pipe",
            "CXXFLAGS": "-O2 -pipe",
            "INHERITED": "multilib",
            "BINPKGMD5": "5" * 32,
        }
        recipe = {
            "cpv": NC,
            "location": "var/db/pkg/" + NC,
            "flags": flags,
            "ebuild_sha256": info["ebuild_sha256"],
            "build_environment_sha256": info["build_environment_sha256"],
        }
        source["base_recipes_sha256"] = save(self.work / "base-recipes.json", [recipe])
        for item in [info["texts"]["MIT"], *info["upstream"]]:
            path = self.work / item["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(path.name.encode())
            item["sha256"] = sha(path.read_bytes())
        pin = save(self.work / "base-evidence.json", source)
        self.enterContext(patch.object(bind, "EVIDENCE", pin))
        self.package = dict(flags, cpv=NC, RESTRICT="test test", **bind.BUILD)
        self.folder = self.captures / TARGET.replace("/", "__")
        self.link = self.folder / "records/links-bfd/link.json"
        self.items = [
            {
                "path": i["path"],
                "real": i["real_path"],
                "size": i["size"],
                "symlinks": i["symlinks"],
                "sha256": i["sha256"],
            }
            for i in source["pool_inputs"]
            if i["owner"] == NC
        ]
        self.record = {
            "argv0": "ld",
            "args": ["example.o", "-o", "out,put"],
            "cwd": f"/var/tmp/portage/{TARGET}/work",
            "output": "out,put",
            "flavor": "bfd",
            "depfile": True,
            "exit": 0,
            "output_kind": "dyn",
            "output_sha256": "b" * 64,
            "output_size": 120,
            "inputs": [
                {"path": "example.o", "size": 1, "sha256": "a" * 64},
                *self.items,
            ],
        }
        self.inst = {
            "target": TARGET,
            "packages": [self.package],
            "input_owners": {i["real"]: NC for i in self.items},
        }
        save(
            self.folder / "effective.json",
            {"LICENSE": "GPL-2+", "USE": "", "RESTRICT": ""},
        )
        self.prepare()

    def prepare(self):
        save(self.folder / "records/installed.json", self.inst)
        self.digest = save(self.link, self.record)
        draft, inventory = owners.scan(self.captures, [TARGET])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.draft, draft)
        select(self.csv, draft, [TARGET])
        return draft

    def test_selected_only(self):
        save(
            self.link.with_name("ignored.json"),
            dict(self.record, output="other", inputs=[dict(self.items[0], size=0)]),
        )
        self.prepare()
        with self.csv.open(newline="") as stream:
            rows = list(csv.reader(stream))
        with self.csv.open("w", newline="") as stream:
            csv.writer(stream).writerows(
                [rows[0], next(r for r in rows if r[2] == self.digest)]
            )
        evidence, report = self.run_join(0)
        self.assertEqual(evidence["owners"][NC], self.info)
        self.assertEqual(
            [r["input"] for r in report["matches"]],
            [
                [TARGET, self.digest, "inputs", n, i["path"]]
                for n, i in enumerate(self.items, 1)
            ],
        )
        self.assertTrue(report["snapshot_checked"])
        self.assertIn("Missing private store", str(report["gaps"]))
        self.assertEqual(report["uncovered"][TARGET][0][-1], "example.o")
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            bind.main(self.argv())
        self.assertEqual(parse((self.out / "evidence.json").read_bytes()), evidence)

    def test_supplement_with_complete_fixture_target(self):
        evidence, _ = self.run_join(0)
        draft = parse(self.draft.read_bytes())
        case = draft["packages"][TARGET]["candidates"][self.digest]
        evidence["packages"] = {
            TARGET: {"approved": {self.digest: {"input_owners": case["input_owners"]}}}
        }
        flags = parse((self.folder / "effective.json").read_bytes())
        (self.work / "fixture").write_bytes(b"Fixture terms")
        text = {"path": "fixture", "sha256": sha(b"Fixture terms")}
        evidence["owners"][TARGET] = {
            "license": flags["LICENSE"],
            "upstream": [text],
            "texts": {"GPL-2": text},
        }
        save(self.root / "merged.json", evidence)
        save(self.root / "recipes.json", [{"cpv": TARGET, "effective": flags}])
        review = bind.notices.review(
            Namespace(
                recipes=self.root / "recipes.json",
                base_recipes=self.work / "base-recipes.json",
                evidence=self.root / "merged.json",
                sources=self.work,
                captures=self.captures,
                public_part=None,
                out=self.root / "notices",
            )
        )
        self.assertFalse(review["issues"])
        self.assertFalse(review["owners"][NC]["redistributable"])

    def test_same_case_different_capture_bytes(self):
        other = save(self.link.with_name("again.json"), dict(self.record, seconds=1.0))
        self.prepare()
        _, report = self.run_join(0)
        self.assertEqual(
            {m["input"][1] for m in report["matches"]}, {other, self.digest}
        )
        self.assertIn("share a case ID", str(report["gaps"]))

    def test_response_occurrence_and_conflicting_repeat(self):
        self.record["response_files"] = [deepcopy(self.items[0])]
        self.record["args"].append("@" + self.items[0]["path"])
        self.prepare()
        _, report = self.run_join(0)
        self.assertEqual(report["matches"][-1]["input"][2:4], ["response_files", 0])
        self.record["response_files"][0]["size"] += 1
        self.prepare()
        self.out = self.root / "bad-repeat"
        self.reject("inconsistent input")

    def test_pins_and_symlinks(self):
        for name in (
            "base-evidence.json",
            "base-recipes.json",
            "notices/MIT.txt",
            "upstream/ncurses-6.5/COPYING",
        ):
            with self.subTest(name=name):
                path = self.work / name
                data = path.read_bytes()
                path.write_bytes(data + b" ")
                self.reject("SHA-256")
                path.write_bytes(data)
        self.reject("wrong base.tar", "--base-tar", self.csv)
        other = self.root / "other"
        self.link.rename(other)
        self.link.symlink_to(other)
        self.reject("unsafe file")

    def test_metadata_and_raw_bytes(self):
        for path in (
            self.link,
            self.folder / "effective.json",
            self.folder / "records/installed.json",
        ):
            with self.subTest(file=path.name):
                data = path.read_bytes()
                path.write_bytes(data + b" ")
                self.reject("SHA-256")
                path.write_bytes(data)
        self.record["env"] = {"PF": "example-1.2-r30"}
        self.prepare()
        self.reject("CPV mismatch")

    def test_link_consistency(self):
        status = self.folder / "status"
        status.write_text("1")
        self.reject("unsuccessful build")
        status.write_text("0\n")
        original = self.record.copy()
        for fields, reason in [
            ({"output": "wrong"}, "output argument"),
            ({"input_owners": {}}, "conflicting raw ownership"),
            ({"args": ["@missing", "-o", "out,put"]}, "response files"),
            ({"cwd": f"/var/tmp/portage/{TARGET}0/work"}, "outside exact CPV"),
        ]:
            with self.subTest(fields=fields):
                self.record = dict(original, **fields)
                self.prepare()
                self.reject(reason)

    def test_installed_snapshot(self):
        self.inst["base_tar_sha256"] = "0" * 64
        draft = self.prepare()
        _, gaps = self.run_join(1)
        self.assertIn("base.tar", str(gaps["issues"]))
        self.inst["packages"].append(self.package)
        digest = save(self.folder / "records/installed.json", self.inst)
        draft["packages"][TARGET]["installed_sha256"] = digest
        save(self.draft, draft)
        self.out = self.root / "bad-installed"
        self.reject("duplicate key")

    def test_draft_and_selection(self):
        draft = self.prepare()
        for key, value in (
            ("role", "shipped"),
            ("owners_reviewed", True),
            ("input_owners", {}),
            ("inputs", {}),
            ("evidence", {}),
        ):
            changed = deepcopy(draft)
            changed["packages"][TARGET]["candidates"][self.digest][key] = value
            save(self.draft, changed)
            self.reject("edited candidate")
        for key in ("notices_reviewed", "redistributable", "restrictions_reviewed"):
            changed = deepcopy(draft)
            changed["owners"][NC][key] = True
            save(self.draft, changed)
            self.reject("observation")
        save(self.draft, dict(draft, snapshot="0" * 64))
        self.reject("snapshot")
        self.draft.write_text('{"packages":{}, "packages":{}}')
        self.reject("duplicate key")
        self.prepare()
        data = self.csv.read_text()
        self.csv.write_text(data + data.splitlines()[1] + "\n")
        self.reject("duplicate selection")
        self.csv.write_text(data.replace("link.json", "../link.json"))
        self.reject("record basename")
        self.csv.write_text(data.replace("out,put", "other"))
        self.reject("identity mismatch")

    def test_build_and_terms(self):
        original = self.package.copy()
        for field in (
            "BINPKGMD5",
            "CFLAGS",
            "CXXFLAGS",
            "INHERITED",
            "USE",
            "LICENSE",
            "RESTRICT",
        ):
            with self.subTest(missing=field):
                self.package.pop(field)
                self.prepare()
                _, gaps = self.run_join(1)
                self.assertIn(field, gaps["targets"][TARGET]["build"]["missing"])
                self.package.update(original)
        for field, value in (
            ("USE", "amd64"),
            ("LICENSE", "MIT BSD"),
            ("RESTRICT", "test"),
            ("RESTRICT", "test bindist"),
            ("RESTRICT", ""),
            ("CFLAGS", "-O0 -g"),
            ("BINPKGMD5", "6" * 32),
            ("BUILD_ID", "5"),
            ("BUILD_TIME", "1"),
            ("ebuild_sha256", "1" * 64),
            ("build_environment_sha256", "2" * 64),
            ("contents_sha256", "3" * 64),
        ):
            with self.subTest(field=field, value=value):
                self.package[field] = value
                self.prepare()
                _, gaps = self.run_join(1)
                self.assertIn(field, gaps["targets"][TARGET]["build"]["different"])
                self.package.clear()
                self.package.update(original)

    def test_no_owner_wrong_version_and_conflict(self):
        self.record["inputs"] = self.record["inputs"][:1]
        self.prepare()
        self.run_join(1)
        self.record["inputs"].extend(self.items)
        self.package["cpv"] = NC + "-r1"
        self.inst["input_owners"] = {i["path"]: self.package["cpv"] for i in self.items}
        self.prepare()
        self.run_join(1)
        self.package["cpv"] = NC
        self.inst["input_owners"] = {i["path"]: NC for i in self.items}
        self.inst["input_owners"][self.items[0]["symlinks"][1]["link"]] = TARGET
        self.prepare()
        _, gaps = self.run_join(1)
        self.assertIn("conflicting installed", str(gaps["issues"]))

    def test_one_bad_path_withholds_owner(self):
        item = self.items[0]
        original = deepcopy(item)
        self.inst["input_owners"][item["path"]] = NC
        for key, value in (
            ("path", "/tmp/libncurses.so"),
            ("real", "/usr/lib64/other"),
            ("symlinks", item["symlinks"][::-1]),
            ("symlinks", []),
            ("size", item["size"] + 1),
            ("sha256", self.items[1]["sha256"]),
        ):
            with self.subTest(key=key):
                item[key] = value
                self.prepare()
                _, gaps = self.run_join(1)
                self.assertEqual(len(gaps["matches"]), 1)
                self.assertEqual(gaps["issues"][0][0][-1], item["path"])
                item.update(original)

    def test_store(self):
        digest = self.items[0]["sha256"]
        path = self.folder / "store" / digest[:2] / (digest + ".zst")
        path.parent.mkdir(parents=True)
        path.write_bytes(zstandard.ZstdCompressor().compress(b"other"))
        self.reject("store object mismatch")
        path.write_bytes(path.read_bytes()[:-1])
        self.reject("truncated frame")


@unittest.skipUnless(PUBLIC, "set BIND35_TERMINALBASE for the pinned offline fixtures")
class Public(Fixture):
    def installed_fields(self, base_tar, source, recipe, examples):
        with bind.installed_base(base_tar, source["base_tar_sha256"]) as base:
            # Reconstruct only recorded VDB fields. Independently check the
            # optional build identifiers and a library outside the sibling.
            vdb = {}
            for key in [*bind.BUILD, *recipe["flags"], "RESTRICT"]:
                member = base.members["/var/db/pkg/" + NC + "/" + key]
                vdb[key] = base.archive.extractfile(member).read().decode().strip()
            self.assertEqual(
                vdb, dict(recipe["flags"], **bind.BUILD, RESTRICT="test test")
            )
            wide = base.inspect("/usr/lib64/libncursesw.so")
            self.assertEqual(wide["base_owner"], NC)
            item = {
                "path": wide["path"],
                "real": wide["real"],
                "symlinks": wide["symlinks"],
                "size": wide["base"]["size"],
                "sha256": wide["base"]["sha256"],
            }
            contents = next(iter(examples.values()))["contents_sha256"]
            self.assertIsNone(
                bind.path_proof(item, "/", {NC}, examples, base, contents)
            )
            self.assertTrue(bind.path_proof(item, "/", {NC}, examples, None, contents))
            item["symlinks"] = []
            self.assertTrue(bind.path_proof(item, "/", {NC}, examples, base, contents))
            return vdb

    def test_verified_parts(self):
        public = Path(PUBLIC).resolve()
        self.work = public / "stage"
        source, recipe, examples = bind.pinned(self.work)
        objects = public / "objects.parquet"
        base_tar = public / "base.tar"
        vdb = self.installed_fields(base_tar, source, recipe, examples)
        targets, installed, pilot = {}, {}, []
        for name, pin in (
            ("pilot", "pilot_manifest_sha256"),
            ("pool", "manifest_sha256"),
        ):
            part = public / name
            bind.validate.validate(
                part, source[pin], public / "root/sources.parquet", objects
            )
            cases = bind.validate.table(part, "invocations")
            if name == "pool":
                self.assertEqual(len(cases), 11)
                self.assertEqual(
                    {
                        c["case_id"]
                        for c in cases
                        if any(i["owner"] == NC for i in c["inputs"])
                    },
                    {"3b662ed19110aa06fa522e85"},
                )
            else:
                pilot = [c["cpv"] for c in cases]
                self.assertEqual(len(pilot), 2)
                self.assertFalse(
                    any(i["owner"] == NC for c in cases for i in c["inputs"])
                )
            restored = self.root / name
            subprocess.run(
                [
                    sys.executable,
                    "-B",
                    DEBUG.parent / "fetch-case.py",
                    "--base",
                    part,
                    "--out",
                    restored,
                ],
                check=True,
                capture_output=True,
            )
            recipes = bind.validate.index(parse((part / "recipes.json").read_bytes()))
            rows = bind.validate.index(parse((part / "base-recipes.json").read_bytes()))
            for case in cases:
                target = case["cpv"]
                targets[target] = recipes[target]
                folder = self.captures / target.replace("/", "__")
                save(folder / "effective.json", recipes[target]["effective"])
                # Public replay JSON isn't an original capture. Use its own
                # new raw digest and recompute the local canonical case ID.
                record = parse(
                    (restored / "cases" / (case["case_id"] + ".json")).read_bytes()
                )
                record.pop("case_id")
                record.pop("role")
                record.update(
                    output_size=case["output_size"], output_kind=case["output_kind"]
                )
                save(folder / "records/links-bfd/link.json", record)
                paths = {
                    i["path"]: i["owner"]
                    for i in case["inputs"]
                    if i["owner"] != target
                }
                packages = []
                for cpv in sorted(set(paths.values())):
                    installed[cpv] = rows[cpv]
                    packages.append(
                        dict(cpv=cpv, **(vdb if cpv == NC else rows[cpv]["flags"]))
                    )
                save(
                    folder / "records/installed.json",
                    {"target": target, "packages": packages, "input_owners": paths},
                )

        subprocess.run(
            [
                sys.executable,
                "-B",
                DEBUG / "review_owners.py",
                "--captures",
                self.captures,
                "--release-objects",
                objects,
                "--out",
                self.draft,
                *(a for t in targets for a in ("--cpv", t)),
            ],
            check=True,
        )
        draft = parse(self.draft.read_bytes())
        self.assertEqual(len(draft["packages"]), 13)
        self.assertTrue(
            all(len(p["candidates"]) == 1 for p in draft["packages"].values())
        )
        select(self.csv, draft, pilot)
        _, negative = self.run_join(1)
        self.assertFalse(negative["matches"])
        self.assertFalse(negative["snapshot_checked"])
        select(self.csv, draft, ["media-libs/leptonica-1.87.0"])
        _, zlib = self.run_join(1)
        self.assertEqual(len(zlib["uncovered"]["sys-libs/zlib-1.4"]), 1)
        select(self.csv, draft, targets)
        evidence, report = self.run_join(0, "--store", self.root / "pool/store")
        self.assertTrue(report["snapshot_checked"])
        self.assertEqual(sum(map(len, report["uncovered"].values())), 1325)
        self.assertEqual(
            {m["input"][0] for m in report["matches"]}, {"media-sound/aylet-0.5"}
        )
        self.assertEqual([m["input"][-1] for m in report["matches"]], list(examples))
        self.assertTrue(all(m["store_checked"] for m in report["matches"]))
        self.assertEqual(evidence["owners"][NC], source["owners"][NC])
        with_base, checked = self.run_join(
            0, "--store", self.root / "pool/store", "--base-tar", base_tar
        )
        self.assertEqual(with_base, evidence)
        self.assertEqual(checked["matches"], report["matches"])
        self.check_notices(draft, evidence, targets, installed, source)

    def check_notices(self, draft, evidence, targets, installed, source):
        # Only the notice reader needs this lookup. Supply it independently
        # for the temporary reserialized records. Leave all other owners open.
        evidence["packages"] = {
            t: {
                "approved": {
                    h: {"input_owners": c["input_owners"]}
                    for h, c in p["candidates"].items()
                }
            }
            for t, p in draft["packages"].items()
        }
        stage = self.root / "notice-stage"
        save(self.root / "merged.json", evidence)
        save(self.root / "recipes.json", list(targets.values()))
        save(self.root / "base.json", list(installed.values()))
        result = subprocess.run(
            [
                sys.executable,
                "-B",
                DEBUG / "review_notices.py",
                "--recipes",
                self.root / "recipes.json",
                "--base-recipes",
                self.root / "base.json",
                "--sources",
                self.work,
                "--captures",
                self.captures,
                "--evidence",
                self.root / "merged.json",
                "--out",
                stage,
            ],
            check=False,
            capture_output=True,
        )
        self.assertEqual(result.returncode, 1, result.stderr)
        review = parse(result.stdout)
        self.assertNotIn(NC, review["uncovered"])
        self.assertFalse(any(NC in issue for issue in review["issues"]))
        self.assertTrue(review["uncovered"])
        self.assertTrue(
            all(not r["redistributable"] for r in review["owners"].values())
        )
        self.assertEqual(
            review["files"]["notices/MIT.txt"],
            source["owners"][NC]["texts"]["MIT"]["sha256"],
        )
        self.assertIn(
            (self.work / "upstream/ncurses-6.5/COPYING").read_bytes(),
            (stage / "notices/sys-libs__ncurses-6.5_p20251220.txt").read_bytes(),
        )


if __name__ == "__main__":
    unittest.main()
