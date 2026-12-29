"""Offline adapter tests. See binding.md for the pinned integration inputs."""

import argparse
import csv
from copy import deepcopy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import bind_captures as binding
from bind_captures import parse, review_owners, sha

TARGET = "app-editors/shed-1.16"
SECOND = "net-misc/axel-2.17.14"
OTHER = "test/elsewhere-1"
SHARED = "sys-libs/glibc-2.43-r7"
PILOT = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"


def save(path, data):
    path.write_text(json.dumps(data, sort_keys=True) + "\n")


def read(path):
    return parse(path.read_bytes())


class Fixtures(unittest.TestCase):
    """Small link protocol fixtures only. No package was built or reviewed."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name)
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", out=root / "bound")
        self.rows = []
        self.link = self.add(TARGET, "GPL-2+")
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, license, *, shared=False, name="link", **flags):
        package = self.args.captures / cpv.replace("/", "__")
        links = package / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (package / "effective.json").exists():
            save(package / "effective.json", dict(LICENSE=license, RESTRICT="", **flags))
            save(links.parent / "installed.json", dict(
                target=cpv, packages=[dict(cpv=SHARED, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so": SHARED},
            ))
        inputs = [dict(path="local.o", sha256="a" * 64, size=3)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so", real="/usr/lib64/libc.so",
                               sha256="b" * 64, size=8))
        output = "bin/" + name + ",out"
        record = dict(
            argv0="ld", args=["-o", output, "@./args"], cwd=f"/var/tmp/portage/{cpv}/work",
            env=dict(CATEGORY=cpv.split("/")[0], PF=cpv.split("/")[1], EBUILD_PHASE="compile"),
            output=output, output_kind="dyn", output_sha256="f" * 64, output_size=1,
            depfile=True, exit=0, flavor="bfd", inputs=inputs,
            response_files=[dict(path="./args", sha256="c" * 64, size=7)],
        )
        path = links / (name + ".json")
        save(path, record)
        return path

    def scan(self, *targets):
        draft, inventory = review_owners.scan(self.args.captures, targets or [TARGET])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.rows = [[cpv, c["case_id"], digest, c["record"], c["output"]]
                     for cpv, p in draft["packages"].items()
                     for digest, c in p["candidates"].items()]
        self.csv(self.rows)
        return draft

    def csv(self, rows, header=binding.HEADER):
        with self.args.candidates.open("w", newline="") as stream:
            csv.writer(stream).writerows([header, *rows])

    def select(self):
        return binding.selection(self.args.candidates, {TARGET, SECOND})[0]

    def verify(self):
        package = read(self.args.draft)["packages"][TARGET]
        root = self.link.parents[2]
        installed, _, inventory = binding.metadata(root, TARGET, package)
        return binding.links(root, TARGET, self.select()[TARGET], package, installed, inventory)


class Captures(Fixtures):
    def test_csv(self):
        self.scan()
        row, = self.rows
        self.assertEqual(self.select()[TARGET]["link.json"][2], "bin/link,out")
        for header, rows in [
            (binding.HEADER[::-1], [row]), (binding.HEADER, []), (binding.HEADER, [row[:-1]]),
            (binding.HEADER, [row, row]), (binding.HEADER, [[OTHER] + row[1:]]),
            (binding.HEADER, [row[:3] + ["../link.json", row[4]]]),
            (binding.HEADER, [row[:2] + ["0" * 63] + row[3:]]),
        ]:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                self.csv(rows, header)
                self.select()

    def test_identity(self):
        self.scan()
        self.verify()
        for i, value in enumerate([SECOND, "e" * 24, "3" * 64, "other.json", "elsewhere"]):
            row = self.rows[0].copy()
            row[i] = value
            self.csv([row])
            with self.subTest(column=i), self.assertRaises((ValueError, OSError, KeyError)):
                self.verify()
        self.csv(self.rows)
        for path in (self.link, self.effective, self.installed):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(path=path), self.assertRaises(ValueError):
                self.verify()
            path.write_bytes(raw)

    def test_same_case_different_raw_records(self):
        save(self.link.with_name("again.json"), dict(read(self.link), seconds=2.5))
        self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        with self.assertRaisesRegex(ValueError, "duplicate selection"):
            self.select()
        self.csv([second])
        self.assertEqual(set(self.verify()), {second[2]})

    def test_edited_draft(self):
        draft = self.scan()
        for field, value in [
            ("input_owners", {"local.o": SHARED, "./args": TARGET}),
            ("inputs", {"local.o": "a" * 64}), ("record", "unselected.json"),
            ("evidence", {}), ("case_id", "0" * 24), ("owners_reviewed", True),
            ("role", "shipped"),
        ]:
            edited = deepcopy(draft)
            edited["packages"][TARGET]["candidates"][self.rows[0][2]][field] = value
            save(self.args.draft, edited)
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "edited"):
                self.verify()

    def test_inconsistent_link_in_fresh_draft(self):
        record = read(self.link)
        for changes in [
            dict(cpv=SECOND), dict(cwd=f"/var/tmp/portage/{TARGET}0/work"),
            dict(env={"PF": "other-1"}), dict(env={"EBUILD_PHASE": "configure"}),
            dict(case_id="1" * 24), dict(mode="lld"), dict(response_files=[]),
            dict(inputs=2 * record["inputs"]),
            dict(inputs=[dict(record["inputs"][0], path="/tmp/unowned.o")]),
            dict(inputs=[dict(record["inputs"][0], owner=SHARED)]),
            dict(response_files=[dict(record["response_files"][0], owner=SHARED)]),
            dict(args=["-o", "some-other-file", "local.o"], response_files=[]),
            dict(argv0=None), dict(args="ld"), dict(env={"LD_RUN_PATH": False}),
            dict(output_size=True), dict(inputs=[dict(record["inputs"][0], size=False)]),
            dict(inputs=[dict(record["inputs"][0], path="a\0o")]),
        ]:
            save(self.link, {**record, **changes})
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()

    def test_unsafe_sibling(self):
        self.scan()
        self.link.with_name("sibling.json").symlink_to(self.link)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.verify()

    def test_ambiguous_evidence(self):
        self.add(TARGET, "GPL-2+", shared=True)
        installed = read(self.installed)
        installed["input_owners"]["/lib64/libc.so"] = TARGET
        save(self.installed, installed)
        self.scan()
        with self.assertRaisesRegex(ValueError, "unresolved owner"):
            self.verify()
        raw = self.link.read_bytes()
        self.link.write_bytes(b'{"cwd":"other",' + raw[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.verify()

    def test_unverified_terms(self):
        draft = self.scan()
        info = draft["owners"][TARGET]["observations"][TARGET]
        for changed in [dict(license="MIT"), dict(restrict="test"), dict(blocked=["fetch"])]:
            with self.subTest(changed=changed), self.assertRaises(ValueError):
                binding.owner_terms(draft, TARGET, TARGET, {**info, **changed})
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=TARGET, LICENSE="MIT", RESTRICT=""))
        save(self.installed, installed)
        self.scan()
        with self.assertRaisesRegex(ValueError, "terms differ"):
            self.verify()


@unittest.skipUnless(os.getenv("BIND01_CACHE"), "requires offline sources.py cache")
class Pinned(Fixtures):
    @classmethod
    def setUpClass(cls):
        from pilot.wave32part01 import extract

        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.work = Path(temp.name) / "extracted"
        cls.cache = Path(os.environ["BIND01_CACHE"])
        cls.owners = extract.prepare(cls.cache, cls.work)["owners"]
        cls.members = read(cls.work / "members.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def run_cli(self, status):
        cmd = [sys.executable, "-B", binding.__file__]
        for key, value in vars(self.args).items():
            cmd.extend(["--" + key, str(value)])
        result = subprocess.run(cmd, capture_output=True, text=True)
        self.assertEqual(result.returncode, status, result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertNotIn("Traceback", result.stderr)
        if status == 1:
            self.assertIn("gaps.json", result.stderr)

    def test_all_nine(self):
        direct = read(self.link)
        direct.pop("response_files")
        direct["args"] = ["--output=" + direct["output"], "local.o"]
        save(self.link, direct)
        for cpv, info in self.owners.items():
            flags = dict(A=Path(self.members[cpv]["archive"]).name, USE=self.members[cpv]["use"])
            if cpv == TARGET:
                save(self.effective, dict(LICENSE=info["license"], RESTRICT="test", **flags))
            else:
                self.add(cpv, info["license"], **flags)
        self.scan(*self.owners)
        self.run_cli(0)
        out = self.args.out
        self.assertEqual(out.stat().st_mode & 0o777, 0o700)
        evidence = read(out / "evidence.json")
        result = read(out / "gaps.json")
        self.assertEqual(len(evidence["packages"]), 9)
        for name, digest in evidence["extractor_sha256"].items():
            self.assertEqual(sha((self.work / name).read_bytes()), digest)
        self.assertEqual(evidence["owners"][TARGET]["restrict"], "test")
        self.assertEqual(result["issues"], [])
        self.assertEqual(result["shared_owners"], [])
        self.assertTrue(result["review_required"])
        for cpv, entry in self.owners.items():
            self.assertFalse(result["owners"][cpv]["redistributable"])
            for key, value in entry.items():
                self.assertEqual(evidence["owners"][cpv][key], value)
        self.run_cli(2)
        self.assertEqual(result, read(out / "gaps.json"))

    def test_mixed_subset_and_shared_gaps(self):
        self.add(TARGET, "GPL-2+", name="second", shared=True)
        self.add(TARGET, "GPL-2+", name="unselected")
        self.add(SECOND, "GPL-2+", shared=True)
        other = self.add(OTHER, "MIT")
        self.scan(TARGET, SECOND, OTHER)
        self.csv([r for r in self.rows if r[3] != "unselected.json"])
        other.parents[2].rename(self.root / "not-local")
        self.run_cli(1)
        out = self.args.out
        result = read(out / "gaps.json")
        evidence = read(out / "evidence.json")
        self.assertEqual(result["outside_part_rows"], 1)
        self.assertIn("Global snapshot", " ".join(result["warnings"]))
        self.assertEqual(result["shared_owners"], [SHARED])
        self.assertEqual({t for t, _, _, _ in result["uncovered"][SHARED]}, {TARGET, SECOND})
        self.assertIn(f"{SHARED}: unknown RESTRICT", result["issues"])
        self.assertIn(f"{SHARED}: missing upstream attribution", result["issues"])
        self.assertNotIn("restrict", evidence["owners"][SHARED])
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        self.assertEqual(set(evidence["owners"]), {TARGET, SECOND, SHARED})
        self.assertEqual(set(evidence["packages"]), {TARGET, SECOND})
        selected = evidence["packages"][TARGET]["approved"]
        self.assertEqual(len(selected), 2)
        for digest, row in selected.items():
            self.assertNotIn("role", row)
            self.assertEqual(row["input_owners"]["./args"], TARGET)
            self.assertEqual(digest, sha(self.link.with_name(row["record"]).read_bytes()))
        self.assertFalse(any(o["redistributable"] for o in evidence["owners"].values()))

    def reject(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            binding.stage(self.args)
        self.assertFalse(self.args.out.exists())

    def test_bad_flags_and_stale_snapshot(self):
        flags = read(self.effective)
        for values, reason in [
            ({"LICENSE": "MIT"}, "LICENSE"), ({"RESTRICT": None}, "RESTRICT"),
            ({"A": "other.tar.gz"}, "source A"), ({"USE": "foo"}, "source USE"),
            *[({"RESTRICT": f"flag? ( {token} )"}, "blocked")
              for token in ("fetch", "mirror", "bindist")],
        ]:
            save(self.effective, {**flags, **values})
            self.scan()
            with self.subTest(values=values):
                self.reject(reason)
        save(self.effective, flags)
        save(self.args.draft, dict(self.scan(), snapshot="f" * 64))
        self.reject("snapshot")

    def test_shared_conflict(self):
        self.add(TARGET, "GPL-2+", name="shared", shared=True)
        other = self.add(SECOND, "GPL-2+", shared=True)
        installed = other.parents[1] / "installed.json"
        data = read(installed)
        data["packages"][0]["RESTRICT"] = ""
        save(installed, data)
        self.scan(TARGET, SECOND)
        self.reject("conflicting installed terms")

    def test_shared_response_file(self):
        path = "/etc/example.args"
        record = read(self.link)
        record["args"][-1] = "@" + path
        record["response_files"][0]["path"] = path
        save(self.link, record)
        installed = read(self.installed)
        installed["input_owners"][path] = SHARED
        installed["packages"][0]["RESTRICT"] = ""
        save(self.installed, installed)
        self.scan()
        self.assertEqual(binding.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["uncovered"][SHARED],
                         [[TARGET, self.rows[0][2], "response_files", path]])
        self.assertNotIn(f"{SHARED}: unknown RESTRICT", gaps["issues"])

    def test_mixed_draft_still_checks_selected_observations(self):
        self.add(OTHER, "MIT")
        draft = self.scan(TARGET, OTHER)
        draft["owners"][TARGET]["observations"][TARGET]["restrict"] = "test"
        save(self.args.draft, draft)
        self.reject("inconsistent terms")
        self.run_cli(2)
        self.assertFalse(self.args.out.exists())

    def test_pinned_outputs_and_source_bytes(self):
        self.scan()
        work = self.args.work = self.root / "copy"
        shutil.copytree(self.work, work)
        text = self.owners[TARGET]["upstream"][0]["path"]
        for name in ["owners.json", "members.json", "sources/" + text]:
            path = work / name
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(name=name):
                self.reject("SHA-256 mismatch")
            path.write_bytes(original)
        self.link.with_name("copy.json").write_bytes(self.link.read_bytes())
        self.reject("duplicate record")

    @unittest.skipUnless(os.getenv("BIND01_OBJECTS"), "requires release objects.parquet")
    def test_reviewer_clis(self):
        import validate

        index = Path(os.environ["BIND01_OBJECTS"])
        self.assertEqual(validate.file_hash(index),
                         validate.PINS["release_files"]["objects.parquet"])
        generator = "sys-apps/portage-3.0.83-r1"
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=generator, LICENSE="GPL-2", RESTRICT="test"))
        save(self.installed, installed)
        link = read(self.link)
        link["inputs"].append(dict(path="/etc/ld.so.conf", sha256="2" * 64, size=17))
        save(self.link, link)
        args = self.args
        debug = Path(binding.__file__).resolve().parents[2]
        subprocess.run([sys.executable, "-B", debug / "review_owners.py",
                        "--captures", args.captures, "--cpv", TARGET,
                        "--release-objects", index, "--out", args.draft], check=True)
        draft = read(args.draft)
        (digest, row), = draft["packages"][TARGET]["candidates"].items()
        self.csv([[TARGET, row["case_id"], digest, row["record"], row["output"]]])
        self.run_cli(1)
        result = read(args.out / "gaps.json")
        self.assertIn("verify generator", " ".join(result["warnings"]))
        self.assertEqual(result["uncovered"][generator],
                         [[TARGET, digest, "inputs", "/etc/ld.so.conf"]])
        self.assertNotIn(f"{generator}: unknown RESTRICT", result["issues"])
        proc = subprocess.run([sys.executable, "-B", debug / "review_notices.py",
                               "--captures", args.captures, "--sources", self.work / "sources",
                               "--recipes", args.out / "recipes.json",
                               "--base-recipes", args.out / "base-recipes.json",
                               "--evidence", args.out / "evidence.json",
                               "--out", self.root / "repeat"], capture_output=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        repeated = parse(proc.stdout)
        for key in ("issues", "uncovered", "owners", "files", "review_required"):
            self.assertEqual(repeated[key], result[key])

    @unittest.skipUnless(os.getenv("BIND01_PART"), "requires complete pinned public pilot")
    def test_public_layout(self):
        import sources
        import validate

        part = Path(os.environ["BIND01_PART"])
        counts = validate.validate(part, PILOT, self.cache / sources.REV / "sources.parquet")
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        targets = {row["cpv"] for row in read(part / "recipes.json")}
        self.assertEqual(targets, {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        self.assertTrue(targets.isdisjoint(self.owners))
        base = {r["cpv"]: r["flags"] for r in read(part / "base-recipes.json")}
        self.assertEqual(len(base), 4)
        for row in validate.table(part, "invocations"):
            row["env"] = parse(row["env"])
            self.assertEqual(review_owners.dataset.case_id(row), row["case_id"])
            self.assertEqual(binding.output_path(row["args"]), row["output"])
            self.assertEqual({i["owner"] for i in row["inputs"]}, {row["cpv"], *base})
        self.assertTrue(all(review_owners.terms(r)["restrict"] is None for r in base.values()))
        for token in ("GPL-2", "GPL-3", "LGPL-2.1"):
            extracted = self.work / "sources/wave32part01/gentoo/licenses" / token
            self.assertEqual(extracted.read_bytes(), (part / f"notices/{token}.txt").read_bytes())


if __name__ == "__main__":
    unittest.main()
