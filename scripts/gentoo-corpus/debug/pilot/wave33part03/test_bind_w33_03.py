"""Offline wave 33 part 03 binding tests. See binding.md for the public cache."""

import argparse
from copy import deepcopy
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
from pilot.wave33part03 import bind_captures as bind
from pilot.wave33part03 import extract_wave33part03 as extractor
import review_owners

FIRST = "media-gfx/fbida-2.14_p20241216-r1"
SECOND = "app-admin/hddtemp-0.3_beta15-r29"
OTHER = "test/other-1"
LIB = "sys-libs/glibc-2.43-r7"
GENERATOR = "sys-apps/portage-3.0.83-r1"
CACHE = os.getenv("WAVE33PART03_CACHE")
PILOT = os.getenv("WAVE33PART03_PILOT")
OBJECTS = os.getenv("WAVE33PART03_OBJECTS")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def save(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n", encoding="utf-8")


def read(path):
    return json.loads(path.read_bytes())


def csv_data(rows, header=bind.HEADER):
    data = io.StringIO(newline="")
    csv.writer(data).writerows([header, *rows])
    return data.getvalue().encode()


def candidate_rows(draft):
    return [[cpv, row["case_id"], sha, row["record"], row["output"]]
            for cpv, package in draft["packages"].items()
            for sha, row in package["candidates"].items()]


class Fixtures(unittest.TestCase):
    """Only the directory layout and record protocol are simulated."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name).resolve()
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", out=root / "bound")
        self.link = self.add(FIRST)
        self.installed = self.link.parents[1] / "installed.json"
        self.flags = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="one", shared=False):
        root = self.args.captures / cpv.replace("/", "__")
        links = root / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (root / "effective.json").exists():
            flags = {"LICENSE": "MIT", "RESTRICT": ""}
            if cpv in extractor.TARGETS:
                target = extractor.TARGETS[cpv]
                flags.update(LICENSE=target["license"],
                             A=" ".join(Path(p).name for p in reversed(target["files"])),
                             USE=" ".join(bind.COMMON + bind.VARIANTS[cpv][-1].split()))
            save(root / "effective.json", flags)
            (root / "status").write_text("0\n")
            save(root / "records/installed.json", dict(
                target=cpv, packages=[dict(cpv=LIB, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so": LIB}, target_elf=[{"output_build_id": "id"}],
            ))
        inputs = [dict(path="obj/../main.o", size=12, sha256="a" * 64)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so", real="/usr/lib64/libc.so",
                               size=42, sha256="b" * 64))
        category, pf = cpv.split("/")
        output = f"./bin/{name},out"
        link = links / (name + ".json")
        save(link, dict(
            cwd=f"/var/tmp/portage/{cpv}/work/build", argv0="ld", flavor="bfd", mode="bfd",
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile", LD_RUN_PATH="/lib64"),
            args=["-o", output, "@./file.rsp", "obj/../main.o"], inputs=inputs,
            response_files=[dict(path="./file.rsp", sha256="c" * 64, size=8)],
            output=output, exit=0, depfile=True, output_build_id="id", output_kind="dyn",
            output_size=123, output_sha256="d" * 64, stderr="private fixture diagnostics",
        ))
        return link

    def scan(self, *targets):
        draft, inventory = review_owners.scan(self.args.captures, targets or [FIRST])
        draft["release_matches"] = []
        draft["snapshot"] = digest(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.rows = candidate_rows(draft)
        self.args.candidates.write_bytes(csv_data(self.rows))
        return draft

    def check(self, draft, rows=None):
        selected, _ = bind.selection(csv_data(self.rows if rows is None else rows))
        return bind.bind(self.args.captures, draft, selected)


class Controls(Fixtures):
    def test_csv(self):
        self.scan()
        row, = self.rows
        selected, outside = bind.selection(csv_data([row, [OTHER, *row[1:]]]))
        self.assertEqual(outside, 1)
        self.assertEqual(selected[FIRST]["one.json"][2], "./bin/one,out")
        for data in (
            csv_data([]), csv_data([row], bind.HEADER[::-1]), csv_data([row, row]),
            csv_data([row[:-1]]), csv_data([[OTHER, *row[1:]]]), b"\xff",
            csv_data([[*row, "extra"]]), csv_data([row]) + b'"truncated',
        ):
            with self.subTest(data=data), self.assertRaises((ValueError, csv.Error)):
                bind.selection(data)
        for column, bad in ((0, "media-gfx/fbida"), (1, "A" * 24), (2, "a" * 63),
                            (3, "../one.json"), (3, "/one.json"), (3, "sub\\one.json"),
                            (3, "one"), (4, "")):
            copy = row.copy()
            copy[column] = bad
            with self.subTest(value=bad), self.assertRaises(ValueError):
                bind.selection(csv_data([copy]))

    def test_identity_and_raw_bytes(self):
        draft = self.scan()
        self.check(draft)
        for index, value in enumerate((FIRST + "0", "0" * 24, "e" * 64, "other.json", "bin/one,out")):
            row = self.rows[0].copy()
            row[index] = value
            with self.subTest(column=index), self.assertRaises((ValueError, OSError)):
                self.check(draft, [row])
        for path in (self.link, self.installed, self.flags):
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.check(draft)
            path.write_bytes(original)
        save(self.link, dict(read(self.link), seconds=1))
        changed = self.rows[0].copy()
        changed[2] = digest(self.link.read_bytes())
        with self.assertRaisesRegex(ValueError, "candidate"):
            self.check(draft, [changed])

    def test_repeated_case_id_requires_one_raw_choice(self):
        save(self.link.with_name("again.json"), dict(read(self.link), seconds=2))
        draft = self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        with self.assertRaisesRegex(ValueError, "duplicate"):
            self.check(draft)
        chosen = self.check(draft, [second])[0][FIRST]["approved"]
        self.assertEqual(list(chosen), [second[2]])
        self.assertEqual(chosen[second[2]]["record"], second[3])

    def test_edited_draft_even_for_subset(self):
        self.add(OTHER)
        draft = self.scan(FIRST, OTHER)
        sha = next(iter(draft["packages"][FIRST]["candidates"]))
        for change in (
            {"record": "fake.json"}, {"case_id": "a" * 24}, {"output": "other"},
            {"role": "shipped"}, {"owners_reviewed": True}, {"inputs": {}},
            {"evidence": {}}, {"input_owners": {"obj/../main.o": FIRST}},
        ):
            edited = deepcopy(draft)
            edited["packages"][FIRST]["candidates"][sha].update(change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "candidate"):
                self.check(edited)
        for key in ("redistributable", "restrictions_reviewed", "notices_reviewed",
                    "missing_restrict", "observations"):
            edited = deepcopy(draft)
            edited["owners"][FIRST][key] = {} if key == "missing_restrict" else True
            with self.subTest(key=key), self.assertRaises((ValueError, TypeError)):
                self.check(edited)
        draft["owners"][FIRST]["observations"][FIRST]["restrict"] = "test"
        with self.assertRaisesRegex(ValueError, "inconsistent terms"):
            self.check(draft)

    def test_fresh_draft_cannot_justify_ineligible_links(self):
        record = read(self.link)
        item = record["inputs"][0]
        for change in (
            {"cp": "media-gfx/other"}, {"cpv": FIRST + "0"}, {"case_id": "0" * 24},
            {"env": {"PF": "fbida-2"}}, {"env": {"CATEGORY": "app-admin"}},
            {"env": {"EBUILD_PHASE": "configure"}}, {"mode": "lld"},
            {"cwd": f"/var/tmp/portage/{FIRST}0/work"},
            {"args": ["-o", "wrong", "@./file.rsp"]}, {"response_files": []},
            {"args": ["-o", "wrong"], "response_files": []}, {"output_size": True},
            {"inputs": [item, item]}, {"inputs": [dict(item, size=False)]},
            {"inputs": [dict(item, owner=LIB)]}, {"inputs": [dict(item, path="/tmp/unknown")]},
            {"response_files": [dict(record["response_files"][0], owner=LIB)]},
        ):
            save(self.link, record | change)
            draft = self.scan()
            self.assertEqual(len(self.rows), 1, change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check(draft)

    def test_probes_and_failed_links(self):
        record = read(self.link)
        for change in (
            {"output": "conftest"}, {"output": "cmTC_123ad"},
            {"cwd": record["cwd"] + "/meson-private/build"}, {"output": "/dev/null"},
            {"cwd": record["cwd"] + "/CMakeFiles/CMakeScratch/test", "output": "/tmp/result"},
            {"output": "/dev/./null"}, {"ebuild_phase": "configure"}, {"role": "configure-probe"},
            {"exit": 1}, {"flavor": "lld"}, {"output_kind": "rel"}, {"depfile": False},
        ):
            changed = record | change
            changed["args"] = ["-o", changed["output"], "@./file.rsp"]
            save(self.link, changed)
            draft = self.scan()
            row = [FIRST, review_owners.dataset.case_id(changed), digest(self.link.read_bytes()),
                   self.link.name, changed["output"]]
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check(draft, [row])

    def test_path_aliases_and_response_order(self):
        record = read(self.link)
        item = record["inputs"][0]
        alias = dict(item, path="./main.o")
        save(self.link, dict(record, inputs=[item, alias]))
        self.check(self.scan())
        for bad in (dict(alias, sha256="0" * 64), dict(alias, size=13),
                    dict(alias, real="../main.o"), dict(alias, path=record["output"])):
            save(self.link, dict(record, inputs=[item, bad]))
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.check(self.scan())
        record["response_files"].append(dict(path="more", size=7, sha256="e" * 64))
        record["args"].insert(2, "@more")
        save(self.link, record)
        with self.assertRaisesRegex(ValueError, "response files"):
            self.check(self.scan())

    def test_cross_target_and_shared_conflicts(self):
        self.add(FIRST, shared=True)
        second = self.add(SECOND, shared=True).parents[1] / "installed.json"
        for path, value in ((self.installed, "test"), (second, "")):
            data = read(path)
            data["packages"][0]["RESTRICT"] = value
            save(path, data)
        draft = self.scan(FIRST, SECOND)
        _, _, seen, _ = self.check(draft)
        with self.assertRaisesRegex(ValueError, "conflicting RESTRICT"):
            bind.owner_inputs({"owners": extractor.TARGETS}, {FIRST, SECOND}, seen)
        data = read(self.installed)
        data["packages"].append(dict(cpv=SECOND, LICENSE="GPL-2", RESTRICT=""))
        data["input_owners"]["/usr/lib64/libc.so"] = SECOND
        save(self.installed, data)
        with self.assertRaisesRegex(ValueError, "cross-target"):
            self.check(self.scan(FIRST, SECOND))

    def test_metadata_conflicts(self):
        flags = read(self.flags)
        for change in (
            {"LICENSE": "MIT"}, {"RESTRICT": None}, {"RESTRICT": " "},
            {"A": flags["A"].split()[0]}, {"A": flags["A"] + " other"}, {"USE": "amd64"},
            *[{"RESTRICT": f"feature? ( {r} )"} for r in ("fetch", "mirror", "bindist")],
        ):
            save(self.flags, flags | change)
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.check(self.scan())
        save(self.flags, flags)
        inst = read(self.installed)
        for change in (dict(LICENSE="BSD"), dict(LICENSE=flags["LICENSE"], RESTRICT="test")):
            save(self.installed, dict(inst, packages=[dict(cpv=FIRST, **change)]))
            with self.assertRaisesRegex(ValueError, "installed target"):
                self.check(self.scan())
        save(self.installed, inst)
        draft = self.scan()
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.check(dict(draft, snapshot="a" * 64))
        (self.flags.parent / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "failed build"):
            self.check(draft)

    def test_owner_and_path_failures(self):
        self.add(FIRST, shared=True)
        inst = read(self.installed)
        inst["input_owners"]["/lib64/libc.so"] = FIRST
        save(self.installed, inst)
        with self.assertRaisesRegex(ValueError, "conflicting owner"):
            self.check(self.scan())
        del inst["input_owners"]["/lib64/libc.so"]
        inst["packages"][0]["RESTRICT"] = "mirror"
        save(self.installed, inst)
        with self.assertRaisesRegex(ValueError, "blocked RESTRICT"):
            self.check(self.scan())
        del inst["packages"][0]["RESTRICT"]
        save(self.installed, inst)
        draft = self.scan()
        self.link.with_name("other.json").symlink_to(self.link)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.check(draft)
        raw = b'{"cwd":"fake",' + self.link.read_bytes()[1:]
        self.link.write_bytes(raw)
        self.rows[0][2] = digest(raw)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            bind.checked_json(self.link.parent, self.link.name, self.rows[0][2])


@unittest.skipUnless(CACHE, "set WAVE33PART03_CACHE to the extractor cache")
class Pinned(Fixtures):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "work"
        extractor.build(Path(CACHE), cls.work)
        cls.source = read(cls.work / "evidence.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def cli(self, status):
        cmd = [sys.executable, "-B", bind.__file__]
        for name, value in vars(self.args).items():
            cmd.extend(["--" + name, value])
        proc = subprocess.run(cmd, capture_output=True, text=True)
        self.assertEqual(proc.returncode, status, proc.stderr)
        self.assertEqual(proc.stdout, "")
        self.assertNotIn("Traceback", proc.stderr)
        if status == 1:
            self.assertIn("gaps.json", proc.stderr)

    @unittest.skipUnless(os.getenv("WAVE33PART03_RELEASE"), "set WAVE33PART03_RELEASE")
    def test_source_configurations(self):
        import sources

        release = sources.Release(Path(os.environ["WAVE33PART03_RELEASE"]), offline=True)
        self.assertEqual(sources.REV, self.source["source_revision"])
        self.assertEqual(bind.VARIANTS.keys(), self.source["owners"].keys())
        for cpv, variants in bind.VARIANTS.items():
            configs = release.configs[cpv]
            self.assertCountEqual([sorted(r["use"].split()) for r in configs],
                                  [sorted(bind.COMMON + v.split()) for v in variants])
            for config in configs:
                self.assertCountEqual(config["files"], self.source["archives"][cpv]["files"])

    def test_all_seven(self):
        for cpv in extractor.TARGETS.keys() - {FIRST}:
            self.add(cpv)
        direct = read(self.link)
        direct.pop("response_files")
        direct["args"] = ["--output=" + direct["output"], "obj/../main.o"]
        save(self.link, direct)
        self.scan(*extractor.TARGETS)
        self.cli(0)
        out = self.args.out
        evidence = read(out / "evidence.json")
        gaps = read(out / "gaps.json")
        self.assertEqual(out.stat().st_mode & 0o777, 0o700)
        for path in out.rglob("*"):
            self.assertFalse(path.stat().st_mode & 0o077, path)
        self.assertEqual(gaps["issues"], [])
        self.assertEqual(gaps["unknown_restrict"], {})
        self.assertTrue(gaps["review_required"] and gaps["whole_snapshot_checked"])
        self.assertTrue(evidence["review_required"])
        self.assertEqual(evidence["archives"], self.source["archives"])
        self.assertEqual(len(evidence["packages"]), 7)
        self.assertEqual(sum(map(len, gaps["source_gaps"].values())), 562)
        self.assertIn("GPL-3", " ".join(gaps["warnings"]))
        self.assertEqual(len(gaps["files"]), 13)
        for name, expected in gaps["files"].items():
            self.assertEqual(digest((out / "notice-stage" / name).read_bytes()), expected)
        for cpv, source in self.source["owners"].items():
            owner = evidence["owners"][cpv]
            self.assertEqual(owner, dict(source, redistributable=False, restrict=""))
            self.assertIs(gaps["owners"][cpv]["redistributable"], False)
            self.assertEqual(gaps["source_gaps"][cpv], self.source["archives"][cpv]["gaps"])
            parts = [cpv.encode(), source["license"].encode()]
            for entry in source["upstream"]:
                path = self.work / "sources" / entry["path"]
                parts.extend([path.name.encode(), path.read_bytes()])
            notice = out / "notice-stage/notices" / (cpv.replace("/", "__") + ".txt")
            self.assertEqual(notice.read_bytes(), b"\n\n".join(parts))
        self.cli(2)
        self.assertEqual(read(out / "gaps.json"), gaps)

    def test_mixed_batch_and_unknown_restrictions(self):
        # A previous installation cannot fill in missing compile evidence.
        save(self.flags, {"LICENSE": extractor.TARGETS[FIRST]["license"]})
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=FIRST, RESTRICT="", **read(self.flags)))
        installed["input_owners"]["/etc/lib.args"] = LIB
        save(self.installed, installed)
        rec = read(self.link)
        rec["args"][2] = "@/etc/lib.args"
        rec["response_files"][0]["path"] = "/etc/lib.args"
        save(self.link, rec)
        self.add(FIRST, "extra")
        self.add(FIRST, "omitted")
        other = self.add(OTHER)
        lib = self.add(SECOND, shared=True).parents[1] / "installed.json"
        data = read(lib)
        data["packages"][0]["RESTRICT"] = ""
        save(lib, data)
        self.scan(FIRST, SECOND, OTHER)
        other.parents[2].rename(self.root / "offline")
        self.args.candidates.write_bytes(csv_data([r for r in self.rows if r[3] != "omitted.json"]))
        self.cli(1)
        out = self.args.out
        gaps = read(out / "gaps.json")
        evidence = read(out / "evidence.json")
        self.assertEqual(gaps["unknown_restrict"], {FIRST: [FIRST], LIB: [FIRST]})
        self.assertEqual(gaps["shared_owners"], [LIB])
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertFalse(gaps["whole_snapshot_checked"])
        self.assertEqual(set(gaps["source_gaps"]), {FIRST, SECOND})
        self.assertEqual(set(evidence["owners"]), {FIRST, SECOND, LIB})
        for owner in (FIRST, LIB):
            self.assertNotIn("restrict", evidence["owners"][owner])
            self.assertIn(f"{owner}: unknown RESTRICT", gaps["issues"])
        self.assertEqual(evidence["observations"][LIB][SECOND]["restrict"], "")
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        self.assertIn(f"{LIB}: missing upstream attribution", gaps["issues"])
        self.assertIn(f"{LIB}: missing license text LGPL-2.1", gaps["issues"])
        for key in ("A", "USE"):
            self.assertIn(f"no captured {key}", " ".join(gaps["warnings"]))
        first = digest(self.link.read_bytes())
        second = digest((lib.parent / "links-bfd/one.json").read_bytes())
        self.assertCountEqual(gaps["uncovered"][LIB], [
            [FIRST, first, "response_files", "/etc/lib.args"],
            [SECOND, second, "inputs", "/lib64/libc.so"],
        ])
        chosen = evidence["packages"][FIRST]["approved"]
        self.assertEqual(len(chosen), 2)
        self.assertNotIn("role", chosen[first])
        self.assertEqual(chosen[first]["input_owners"], {"obj/../main.o": FIRST, "/etc/lib.args": LIB})
        self.assertEqual(chosen[first]["inputs"]["/etc/lib.args"], "c" * 64)
        self.assertNotIn("private fixture diagnostics", (out / "evidence.json").read_text())

    def test_no_partial_output(self):
        self.scan()
        work = self.args.work = self.root / "copy"
        shutil.copytree(self.work, work)
        owner = self.source["owners"][FIRST]
        for path in (work / "evidence.json", work / "sources" / owner["upstream"][0]["path"],
                     work / "sources" / owner["texts"]["IJG"]["path"]):
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                bind.stage(self.args)
            self.assertFalse(self.args.out.exists())
            path.write_bytes(original)
        self.link.with_name("copy.json").write_bytes(self.link.read_bytes())
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    @unittest.skipUnless(PILOT and OBJECTS, "set WAVE33PART03_PILOT and WAVE33PART03_OBJECTS")
    def test_pilot_and_reviewer_clis(self):
        import validate

        part = Path(PILOT)
        counts = validate.validate(part, extractor.PART_SUM, Path(CACHE) / "sources.parquet",
                                   Path(OBJECTS))
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        pilot = validate.table(part, "invocations")
        self.assertEqual({row["cpv"] for row in pilot},
                         {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        # Use the public cases only under their own CPVs, as out-of-part rows.
        # These are hashes of test projections, never the private capture hashes.
        outside = []
        for row in pilot:
            row["env"] = json.loads(row["env"])
            self.assertEqual(review_owners.dataset.case_id(row), row["case_id"])
            outside.append([row["cpv"], row["case_id"], digest(json.dumps(row).encode()),
                            "pilot.json", row["output"]])
        with self.assertRaisesRegex(ValueError, "no wave33part03"):
            bind.selection(csv_data(outside))

        installed = read(self.installed)
        installed["packages"].append(dict(cpv=GENERATOR, LICENSE="GPL-2", RESTRICT="test"))
        save(self.installed, installed)
        rec = read(self.link)
        rec["inputs"].append(dict(path="/etc/ld.so.conf", size=8, sha256="8" * 64))
        save(self.link, rec)
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py", "--captures", args.captures,
                        "--cpv", FIRST, "--release-objects", OBJECTS, "--out", args.draft], check=True)
        args.candidates.write_bytes(csv_data(candidate_rows(read(args.draft)) + outside))
        self.cli(1)
        out = args.out
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["outside_part_rows"], 2)
        self.assertEqual(gaps["unknown_restrict"], {})
        self.assertIn("verify generator", " ".join(gaps["warnings"]))
        self.assertEqual(gaps["uncovered"][GENERATOR],
                         [[FIRST, digest(self.link.read_bytes()), "inputs", "/etc/ld.so.conf"]])
        proc = subprocess.run([
            sys.executable, "-B", DEBUG / "review_notices.py", "--captures", args.captures,
            "--recipes", out / "recipes.json", "--base-recipes", out / "base-recipes.json",
            "--evidence", out / "evidence.json", "--sources", self.work / "sources",
            "--out", self.root / "repeat",
        ], capture_output=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        repeated = json.loads(proc.stdout)
        for key in ("issues", "uncovered", "files", "owners", "review_required"):
            self.assertEqual(gaps[key], repeated[key])


if __name__ == "__main__":
    unittest.main()
