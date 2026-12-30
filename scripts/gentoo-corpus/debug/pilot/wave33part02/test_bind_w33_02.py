"""Offline private-layout fixtures and optional pinned wave 33 part 02 integration."""

import argparse
from copy import deepcopy
import csv
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
from pilot.wave33part02 import bind_captures as binder, extract_wave33part02 as wave
import review_owners
from review_owners import parse, sha

TARGET = "app-admin/gam-server-0.1.10-r3"
SECOND = "games-strategy/julius-1.7.0"
OTHER = "app-admin/fetchlog-1.6"
SHARED = "sys-libs/glibc-2.43-r7"


def save(path, obj):
    path.write_bytes((json.dumps(obj, sort_keys=True) + "\n").encode())


def read(path):
    return parse(path.read_bytes())


class Batch(unittest.TestCase):
    """Small test records. No Gentoo package was built or approved."""

    def setUp(self):
        self.root = root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.args = argparse.Namespace(
            captures=root / "recaptured", draft=root / "draft.json", candidates=root / "candidates.csv",
            work=root / "extracted", out=root / "bound",
        )
        self.link = self.add(TARGET)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="one", shared=False):
        root = self.args.captures / cpv.replace("/", "__")
        links = root / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (root / "effective.json").exists():
            spec = wave.TARGETS.get(cpv, dict(license="GPL-2+", archives=[]))
            names = [Path(a["file"]).name for a in spec["archives"]]
            save(root / "effective.json", dict(
                LICENSE=spec["license"], RESTRICT="", A=" ".join(reversed(names)),
                USE=binder.USE.get(cpv, (binder.COMMON,))[-1], CFLAGS="-O0 -g -pipe",
            ))
            save(root / "records/installed.json", dict(
                target=cpv, packages=[dict(cpv=SHARED, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so.6": SHARED}, target_elf=[],
            ))
            (root / "status").write_bytes(b"0\n")
        inputs = [dict(path="./local.o", size=7, sha256="a" * 64)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so.6", real="/usr/lib64/libc.so.6",
                               size=8, sha256="b" * 64))
        category, pf = cpv.split("/")
        output = "bin/" + name + ",out"
        path = links / (name + ".json")
        save(path, dict(
            argv0="ld.bfd", args=["-o", output, "./local.o", "@./flags.rsp"],
            cwd=f"/var/tmp/portage/{cpv}/work", flavor="bfd", mode="bfd", exit=0,
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile"), inputs=inputs,
            response_files=[dict(path="./flags.rsp", size=10, sha256="c" * 64)],
            depfile=True, output=output, output_kind="dyn", output_size=11, output_sha256="d" * 64,
        ))
        return path

    def scan(self, *targets):
        draft, inventory = review_owners.scan(self.args.captures, targets or [TARGET])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.rows = [
            [cpv, c["case_id"], digest, c["record"], c["output"]]
            for cpv, package in draft["packages"].items()
            for digest, c in package["candidates"].items()
        ]
        self.csv(self.rows)
        return draft

    def csv(self, rows, header=("cpv", "case_id", "capture_sha256", "record", "output")):
        with self.args.candidates.open("w", newline="", encoding="utf-8") as stream:
            csv.writer(stream).writerows([header, *rows])

    def reject(self, message):
        with self.assertRaisesRegex(ValueError, message):
            binder.stage(self.args)
        self.assertFalse(os.path.lexists(self.args.out))

    def cli(self, status):
        command = [sys.executable, "-B", binder.__file__]
        for name, path in vars(self.args).items():
            command.extend(["--" + name, path])
        result = subprocess.run(command, capture_output=True, text=True, umask=0)
        self.assertEqual(result.returncode, status, result.stderr)
        self.assertFalse(result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        if status == 1:
            self.assertIn("gaps.json", result.stderr)


class Fixtures(Batch):
    def setUp(self):
        super().setUp()
        # Only these tiny synthetic inputs use substitute pins. The integration
        # class below always uses the original, unmodified extractor and CLI.
        work = self.args.work
        (work / "sources").mkdir(parents=True)
        owners, targets = {}, {}
        for cpv in (TARGET, SECOND):
            spec = wave.TARGETS[cpv]
            token = spec["license"]
            path = work / "sources" / token
            path.write_bytes(token.encode())
            ref = dict(path=token, sha256=sha(path.read_bytes()))
            owners[cpv] = dict(license=token, upstream=[ref], texts={token: ref})
            targets[cpv] = dict(archives={a["file"]: dict(sha256=a["sha256"], size=a["size"],
                                                        unselected_code=["test.c"])
                                          for a in spec["archives"]})
        save(work / "owners.json", dict(owners=owners, packages={}))
        save(work / "provenance.json", dict(targets=targets, source="test", public="test", part="test"))
        pins = {name: sha((work / name).read_bytes()) for name in binder.EXTRACTOR}
        self.enterContext(patch.dict(binder.EXTRACTOR, pins))

    def test_exact_selection(self):
        self.scan()
        row, = self.rows
        self.assertEqual(row[-1], "bin/one,out")
        for header, rows in [
            (binder.HEADER[::-1], [row]), (binder.HEADER, []), (binder.HEADER, [row[:-1]]),
            (binder.HEADER, [row + ["extra"]]), (binder.HEADER, [row, row]),
            (binder.HEADER, [[TARGET[:-1] + "4", *row[1:]]]),
        ]:
            with self.subTest(header=header, rows=rows):
                self.csv(rows, header)
                self.reject("expected|incomplete|duplicate|no wave")
        for col, value in [
            (0, "app-admin/gam-server"), (1, "A" * 24), (1, "0" * 24), (2, "a" * 63),
            (2, "1" * 64), (3, "../one.json"), (3, "sub\\one.json"), (4, "one,out"),
        ]:
            with self.subTest(field=col, value=value):
                changed = row.copy()
                changed[col] = value
                self.csv([changed])
                self.reject("invalid|mismatch")
        self.link.rename(self.link.with_name("two.json"))
        self.csv([[*row[:3], "two.json", row[4]]])
        self.reject("edited candidate")

    def test_same_case_different_bytes(self):
        save(self.link.with_name("two.json"), dict(read(self.link), seconds=0.125))
        self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        self.reject("duplicate selection")
        self.csv([second])
        self.assertEqual(binder.stage(self.args), 0)
        selected = read(self.args.out / "evidence.json")["packages"][TARGET]["approved"]
        self.assertEqual(list(selected), [second[2]])
        self.assertEqual(selected[second[2]]["record"], "two.json")

    def test_raw_bytes_duplicate_keys_and_snapshot(self):
        draft = self.scan()
        for path in (self.effective, self.installed, self.link):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(path=path):
                self.reject("SHA-256 mismatch")
            path.write_bytes(raw)
        save(self.args.draft, dict(draft, snapshot="f" * 64))
        self.reject("stale ownership snapshot")
        self.args.draft.write_bytes(b'{"owners": {},' + self.args.draft.read_bytes()[1:])
        self.reject("duplicate key")
        save(self.args.draft, draft)
        self.link.write_bytes(b'{"exit": 1,' + self.link.read_bytes()[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        self.reject("duplicate key")

    def test_mixed_draft_still_validates_selected_evidence(self):
        other = self.add(OTHER)
        draft = self.scan(TARGET, OTHER)
        other.parents[2].rename(self.root / "unavailable")
        digest = sha(self.link.read_bytes())
        for field, value in [
            ("candidate", dict(role="shipped")), ("candidate", dict(owners_reviewed=True)),
            ("candidate", dict(inputs={"./local.o": "a" * 64})),
            ("candidate", dict(input_owners={"./local.o": TARGET, "./flags.rsp": SHARED})),
            ("candidate", dict(evidence={})), ("package", dict(approved={digest: {}})),
            ("owner", dict(observations={TARGET: dict(license="LGPL-2", restrict="test", blocked=[])})),
            ("owner", dict(redistributable=True)), ("owner", dict(missing_restrict={TARGET: ""})),
        ]:
            with self.subTest(field=field, value=value):
                edited = deepcopy(draft)
                package = edited["packages"][TARGET]
                row = {"candidate": package["candidates"][digest], "package": package,
                       "owner": edited["owners"][TARGET]}[field]
                row.update(value)
                save(self.args.draft, edited)
                self.reject("draft|edited|inconsistent|unreviewed")
        save(self.args.draft, draft)
        self.assertEqual(binder.stage(self.args), 0)
        gaps = read(self.args.out / "gaps.json")
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertEqual(gaps["unselected_targets"], [SECOND])

    def test_probes_even_with_matching_output_arguments(self):
        record = read(self.link)
        for change in [
            dict(output="conftest"), dict(output="cmTC_ABCD"), dict(output="/dev/null"),
            dict(output="build/meson-private/probe"), dict(env={"EBUILD_PHASE": "configure"}),
            dict(role="configure-probe"), dict(output="/dev/./null"),
            dict(cwd=record["cwd"] + "/CMakeFiles/CMakeScratch", output="/tmp/program"),
        ]:
            with self.subTest(change=change):
                link = {**record, **change}
                link["args"] = ["-o", link["output"], "./local.o", "@./flags.rsp"]
                save(self.link, link)
                self.scan()
                self.csv([[TARGET, review_owners.dataset.case_id(link), sha(self.link.read_bytes()),
                           self.link.name, link["output"]]])
                self.reject("configure probe")

    def test_inconsistent_records(self):
        record = read(self.link)
        for change in [
            dict(exit=2), dict(exit=False), dict(output_kind="rel"), dict(depfile=False),
            dict(cwd=f"/var/tmp/portage/{TARGET}0/work"), dict(env={"PF": "other-1"}),
            dict(cpv=SECOND), dict(cp="app-admin/other"), dict(case_id="1" * 24), dict(record="other.json"),
            dict(mode="lld"), dict(output_error="failed"), dict(output_size=True),
            dict(args=["--output=other", "@./flags.rsp"]), dict(response_files=[]),
            dict(inputs=record["inputs"] * 2), dict(input_owners={}),
            dict(inputs=[dict(record["inputs"][0], owner=SHARED)]),
            dict(response_files=[dict(record["response_files"][0], owner=SHARED)]),
            dict(inputs=[dict(record["inputs"][0], size=False)]),
            dict(inputs=[dict(record["inputs"][0], path="/unresolved.o")]),
        ]:
            with self.subTest(change=change):
                save(self.link, {**record, **change})
                self.scan()
                if not self.rows:
                    # Attempt to select even records the draft producer excluded.
                    self.csv([[TARGET, "0" * 24, sha(self.link.read_bytes()), self.link.name,
                               change.get("output", record["output"])]])
                self.reject("link|relocatable|invalid|mismatch|CPV|identity|GNU|response|duplicate|owner|output")

    def test_response_only_output_and_order(self):
        raw = read(self.link)
        raw["response_files"].append(dict(path="objects.rsp", sha256="7" * 64, size=32))
        raw["args"] = ["@objects.rsp", "@./flags.rsp"]
        save(self.link, raw)
        self.scan()
        self.reject("response order")
        raw["response_files"].reverse()
        save(self.link, raw)
        self.scan()
        self.assertEqual(binder.stage(self.args), 0)
        selected = read(self.args.out / "evidence.json")["packages"][TARGET]["approved"]
        self.assertEqual(selected[self.rows[0][2]]["response_files"], ["objects.rsp", "./flags.rsp"])
        self.assertIn("verify response", " ".join(read(self.args.out / "gaps.json")["warnings"]))

    def test_metadata_and_restrictions(self):
        flags = read(self.effective)
        for change, reason in [
            (dict(LICENSE="MIT"), "LICENSE"), (dict(PF="wrong-1"), "identity"),
            (dict(USE="unexpected"), "USE"), (dict(A=flags["A"].split()[0]), "source A"),
            (dict(A=flags["A"] + " extra.tar.gz"), "source A"),
            (dict(RESTRICT=None), "invalid RESTRICT"), (dict(RESTRICT=" "), "invalid RESTRICT"),
            *[(dict(RESTRICT=f"flag? ( {token} )"), "blocked") for token in ("mirror", "fetch", "bindist")],
        ]:
            with self.subTest(change=change):
                save(self.effective, {**flags, **change})
                self.scan()
                self.reject(reason)
        save(self.effective, flags)
        inst = read(self.installed)
        for previous in [dict(LICENSE="MIT"), dict(LICENSE=flags["LICENSE"], RESTRICT="test")]:
            save(self.installed, dict(inst, packages=[dict(cpv=TARGET, **previous)]))
            self.scan()
            self.reject("conflicting installed")
        save(self.installed, inst)
        draft = self.scan()
        save(self.installed, dict(inst, target=SECOND))
        draft["packages"][TARGET]["installed_sha256"] = sha(self.installed.read_bytes())
        save(self.args.draft, draft)
        self.reject("installed target")

    def test_inconsistent_size_across_candidates(self):
        other = self.add(TARGET, "two")
        raw = read(other)
        raw["response_files"][0]["size"] += 1
        save(other, raw)
        self.scan()
        self.reject("invalid input")

    def test_unknown_target_restrict_cannot_use_previous_install(self):
        inst = read(self.installed)
        inst["packages"].append(dict(cpv=TARGET, LICENSE="LGPL-2", RESTRICT=""))
        save(self.installed, inst)
        save(self.effective, dict(LICENSE="LGPL-2"))
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        out = self.args.out
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {TARGET: [TARGET]})
        self.assertEqual(gaps["issues"], [f"{TARGET}: unknown RESTRICT"])
        self.assertNotIn("restrict", read(out / "evidence.json")["owners"][TARGET])
        self.assertNotIn("RESTRICT", read(out / "recipes.json")[0]["effective"])
        self.assertIn("no captured A", " ".join(gaps["warnings"]))
        self.assertIn("no captured USE", " ".join(gaps["warnings"]))

    def test_shared_unknown_and_known(self):
        self.add(TARGET, name="two", shared=True)
        other = self.add(SECOND, shared=True)
        second = other.parents[1] / "installed.json"
        for path, restrict in [(second, ""), (self.installed, "test")]:
            inst = read(path)
            inst["packages"][0]["RESTRICT"] = restrict
            save(path, inst)
        self.scan(TARGET, SECOND)
        self.reject("conflicting installed RESTRICT")
        inst = read(self.installed)
        inst["packages"][0]["RESTRICT"] = "fetch"
        save(self.installed, inst)
        self.scan(TARGET, SECOND)
        self.reject("blocked")
        del inst["packages"][0]["RESTRICT"]
        save(self.installed, inst)
        self.scan(TARGET, SECOND)
        self.assertEqual(binder.stage(self.args), 1)
        out = self.args.out
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {SHARED: [TARGET]})
        self.assertEqual(gaps["shared_owners"], [SHARED])
        self.assertIn(f"{SHARED}: unknown RESTRICT", gaps["issues"])
        self.assertEqual({row[0] for row in gaps["uncovered"][SHARED]}, {TARGET, SECOND})
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        evidence = read(out / "evidence.json")
        self.assertNotIn("restrict", evidence["owners"][SHARED])
        self.assertEqual(evidence["owners"][TARGET]["restrict"], "")
        self.assertEqual(evidence["packages"][SECOND]["observations"][SHARED]["restrict"], "")
        self.assertIsNone(evidence["packages"][TARGET]["observations"][SHARED]["restrict"])

    def test_shared_response_and_ambiguous_ownership(self):
        inst = read(self.installed)
        path = "/etc/example.rsp"
        inst["input_owners"][path] = SHARED
        inst["packages"][0]["RESTRICT"] = ""
        save(self.installed, inst)
        record = read(self.link)
        record["args"][-1] = "@" + path
        record["response_files"][0]["path"] = path
        save(self.link, record)
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["uncovered"][SHARED], [[TARGET, self.rows[0][2], "response_files", path]])
        self.assertEqual(gaps["unknown_restrict"], {})
        self.args.out = self.root / "ambiguous"
        inst["input_owners"]["/lib64/libc.so.6"] = TARGET
        save(self.installed, inst)
        self.add(TARGET, shared=True)
        self.scan()
        self.reject("conflicting owner")

    def test_failed_build_symlinks_and_duplicates(self):
        self.scan()
        status = self.effective.with_name("status")
        status.write_bytes(b"1\n")
        self.reject("failed build")
        status.unlink()
        sibling = self.link.with_name("copy.json")
        sibling.symlink_to(self.link)
        self.reject("unsafe")
        sibling.unlink()
        sibling.write_bytes(self.link.read_bytes())
        self.reject("duplicate record")
        self.args.out.symlink_to(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "must be new"):
            binder.stage(self.args)
        self.assertTrue(self.args.out.is_symlink())


@unittest.skipUnless(os.getenv("WAVE33PART02_CACHE"), "set WAVE33PART02_CACHE")
class Pinned(Batch):
    @classmethod
    def setUpClass(cls):
        cls.cache = Path(os.environ["WAVE33PART02_CACHE"])
        cls.work = Path(cls.enterClassContext(tempfile.TemporaryDirectory())) / "extracted"
        wave.build(cls.cache, cls.work)
        cls.owners = read(cls.work / "owners.json")["owners"]
        cls.provenance = read(cls.work / "provenance.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def test_configuration_projection(self):
        import pyarrow.parquet as pq

        index = self.cache / "source/configurations.parquet"
        self.assertEqual(sha(index.read_bytes()), self.provenance["indexes"][index.name])
        actual = pq.read_table(index, filters=[("cpv", "in", list(self.owners))]).to_pylist()
        self.assertCountEqual(
            [(row["cpv"], sorted(row["use"].split()), row["files"]) for row in actual],
            [(cpv, sorted(use.split()), list(self.provenance["targets"][cpv]["archives"]))
             for cpv in self.owners for use in binder.USE[cpv]],
        )
        self.assertEqual(len(actual), 10)

    def test_all_seven_targets(self):
        record = read(self.link)
        record.pop("response_files")
        record["args"] = ["--output=" + record["output"], "./local.o"]
        save(self.link, record)
        for cpv in self.owners.keys() - {TARGET}:
            self.add(cpv)
        probe = self.add(TARGET, "probe")
        save(probe, dict(read(probe), output="conftest", args=["-o", "conftest", "@./flags.rsp"]))
        self.scan(*self.owners)
        self.assertEqual(len(self.rows), 7)
        self.cli(0)
        out = self.args.out
        for path in [out, *out.rglob("*")]:
            self.assertEqual(path.stat().st_mode & 0o777, 0o700 if path.is_dir() else 0o600)
        evidence = read(out / "evidence.json")
        gaps = read(out / "gaps.json")
        self.assertTrue(gaps["review_required"] and evidence["review_required"] and gaps["snapshot_checked"])
        self.assertEqual(gaps["issues"], [])
        self.assertEqual(len(gaps["files"]), 23)
        self.assertEqual(sum(len(names) for archives in gaps["unselected_code"].values()
                             for names in archives.values()), 900)
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        self.assertEqual(evidence["extractor_sha256"], binder.EXTRACTOR)
        self.assertEqual(evidence["packages"].keys(), self.owners.keys())
        for cpv, cid, digest, name, output in self.rows:
            owner = evidence["owners"][cpv]
            self.assertIs(owner["redistributable"], False)
            self.assertIs(gaps["owners"][cpv]["redistributable"], False)
            for key, value in self.owners[cpv].items():
                self.assertEqual(owner[key], value)
            package = evidence["packages"][cpv]
            case = package["approved"][digest]
            self.assertEqual((case["case_id"], case["record"], case["output"]), (cid, name, output))
            self.assertNotIn("role", case)
            self.assertNotIn("owners_reviewed", case)
            self.assertEqual(case["input_owners"]["./local.o"], cpv)
            if cpv != TARGET:
                self.assertEqual(case["input_owners"]["./flags.rsp"], cpv)
            self.assertEqual(package["archives"].keys(), self.provenance["targets"][cpv]["archives"].keys())
        for name, digest in gaps["files"].items():
            self.assertEqual(sha((out / "notice-stage" / name).read_bytes()), digest)
        self.cli(2)
        self.assertEqual(gaps, read(out / "gaps.json"))

    def test_tampered_extraction(self):
        self.scan()
        copy = self.args.work = self.root / "copy"
        shutil.copytree(self.work, copy)
        target = self.owners[TARGET]
        for name in [*binder.EXTRACTOR, "sources/" + target["upstream"][0]["path"],
                     "sources/" + target["texts"]["LGPL-2"]["path"]]:
            path = copy / name
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(file=name):
                self.reject("SHA-256 mismatch")
            path.write_bytes(original)

    @unittest.skipUnless(os.getenv("WAVE33PART02_PUBLIC"), "set WAVE33PART02_PUBLIC")
    def test_pilot_shared_inputs_and_reviewer_clis(self):
        import validate

        public = Path(os.environ["WAVE33PART02_PUBLIC"])
        part, objects = public / "part-01", public / "objects.parquet"
        counts = validate.validate(part, wave.PART_SUM, self.cache / "source/sources.parquet", objects)
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        rows = validate.table(part, "invocations")
        self.assertEqual({r["cpv"] for r in rows}, {OTHER, "app-admin/genromfs-0.5.7"})
        for row in rows:
            self.assertNotIn(row["cpv"], self.owners)
            row["env"] = parse(row["env"])
            self.assertEqual(review_owners.dataset.case_id(row), row["case_id"])
            self.assertEqual(binder.output_path(row["args"]), row["output"])
        for token in ("BSD", "GPL-2", "GPL-3", "ISC", "LGPL-2.1", "LGPL-3"):
            name = f"notices/{token}.txt"
            extracted = self.work / "sources/wave33part02" / name
            self.assertEqual((part / name).read_bytes(), extracted.read_bytes())

        # Keep the pilot case and build product separate. Use only its shared
        # file metadata and installed terms in a new, synthetic link.
        base = read(part / "base-recipes.json")
        installed = [dict(cpv=b["cpv"], **b["flags"]) for b in base]
        self.assertTrue(all("RESTRICT" not in b for b in installed))
        shared = {b["cpv"] for b in installed}
        record = read(self.link)
        claims, expected = {}, {}
        for item in rows[0]["inputs"]:
            if item["owner"] not in shared:
                continue
            path = item["path"]
            expected[path] = item["owner"]
            raw = {key: item[key] for key in ("path", "sha256", "size")}
            if item["real_path"]:
                raw["real"] = item["real_path"]
            if not path.startswith("/etc/"):
                claims[raw.get("real", path)] = item["owner"]
            record["inputs"].append(raw)
        save(self.link, record)
        save(self.installed, dict(target=TARGET, packages=installed, input_owners=claims))
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py",
                        "--captures", args.captures, "--cpv", TARGET,
                        "--release-objects", objects, "--out", args.draft], check=True)
        draft = read(args.draft)
        (digest, case), = draft["packages"][TARGET]["candidates"].items()
        self.assertEqual(digest, sha(self.link.read_bytes()))
        self.csv([[TARGET, case["case_id"], digest, case["record"], case["output"]]])
        self.cli(1)
        gaps = read(args.out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {cpv: [TARGET] for cpv in shared})
        self.assertEqual(gaps["shared_owners"], sorted(shared))
        self.assertEqual(len(expected), 18)
        self.assertEqual({path: owner for owner, uses in gaps["uncovered"].items()
                          for cpv, h, group, path in uses if (cpv, h, group) == (TARGET, digest, "inputs")},
                         expected)
        self.assertEqual(sum("verify generator" in w for w in gaps["warnings"]), 2)
        proc = subprocess.run([
            sys.executable, "-B", DEBUG / "review_notices.py", "--captures", args.captures,
            "--recipes", args.out / "recipes.json", "--base-recipes", args.out / "base-recipes.json",
            "--sources", self.work / "sources", "--evidence", args.out / "evidence.json",
            "--out", self.root / "repeat",
        ], capture_output=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        for key, value in parse(proc.stdout).items():
            if key == "warnings":
                self.assertTrue(set(value) <= set(gaps[key]))
            else:
                self.assertEqual(gaps[key], value)


if __name__ == "__main__":
    unittest.main()
