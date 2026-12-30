"""Offline wave 33 part 01 binding checks. See binding.md for the public fixtures."""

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

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
from pilot.wave33part01 import bind_captures as binding, extract_wave33part01 as wave
from review_owners import parse, scan, sha

FAM = "app-admin/fam-2.7.0_p17_p3"
DIN = "media-sound/din-58.1"
OTHER = "app-test/outside-1"
BASE = "sys-libs/glibc-2.43-r7"
GENERATOR = "sys-apps/portage-3.0.83-r1"


def read(path):
    return parse(path.read_bytes())


def save(path, data):
    path.write_text(json.dumps(data, sort_keys=True) + "\n", encoding="utf-8")


class Fixtures(unittest.TestCase):
    """Capture-shaped test records only. No upstream package code runs."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name).resolve()
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", out=root / "bound")
        self.link = self.add(FAM)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="link", shared=False):
        folder = self.args.captures / cpv.replace("/", "__")
        links = folder / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (folder / "effective.json").exists():
            target = wave.TARGETS.get(cpv, {"license": "MIT", "archives": []})
            files = [Path(a["file"]).name for a in target["archives"]]
            save(folder / "effective.json", dict(LICENSE=target["license"], RESTRICT="",
                                                 A=" ".join(reversed(files)),
                                                 USE=binding.USE.get(cpv, ("",))[0]))
            save(links.parent / "installed.json", dict(
                target=cpv, packages=[dict(cpv=BASE, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so": BASE}, target_elf=[],
            ))
            (folder / "status").write_text("0\n")
        inputs = [dict(path="a.o", sha256="a" * 64, size=39)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so", real="/usr/lib64/libc.so",
                               sha256="b" * 64, size=18))
        output = "bin/" + name + ",one"
        category, pf = cpv.split("/")
        file = links / (name + ".json")
        save(file, dict(
            argv0="ld", args=["-o", output, "@./args"], cwd=f"/var/tmp/portage/{cpv}/work",
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile", LD_RUN_PATH="/usr/lib64"),
            output=output, output_kind="dyn", output_sha256="f" * 64, output_size=100,
            depfile=True, exit=0, mode="bfd", flavor="bfd", inputs=inputs,
            response_files=[dict(path="./args", sha256="c" * 64, size=7)],
        ))
        return file

    def csv(self, rows, header=binding.HEADER):
        with self.args.candidates.open("w", newline="", encoding="utf-8") as f:
            csv.writer(f).writerows([header, *rows])

    def select(self, draft):
        self.rows = [[cpv, c["case_id"], digest, c["record"], c["output"]]
                     for cpv, pkg in draft["packages"].items()
                     for digest, c in pkg["candidates"].items()]
        self.csv(self.rows)

    def scan(self, *targets):
        draft, inventory = scan(self.args.captures, targets or [FAM])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.select(draft)
        return draft


class Captures(Fixtures):
    def verify(self):
        # No trust pin override. Exercise the join separately from the verified
        # extraction and file staging, using the committed target descriptions.
        source = dict(source_revision=wave.SOURCE, public_revision=wave.PUBLIC, part=wave.PART,
                      owners=wave.TARGETS, gentoo={cpv: {} for cpv in wave.TARGETS},
                      archives={cpv: {a["file"]: {"members": {}} for a in t["archives"]}
                                for cpv, t in wave.TARGETS.items()})
        selected, _ = binding.selection(self.args.candidates.read_bytes(), wave.TARGETS)
        return binding.bind(self.args.captures, read(self.args.draft), selected, source)

    def test_exact_csv(self):
        self.scan()
        self.verify()
        row, = self.rows
        self.assertEqual(row[-1], "bin/link,one")
        for i, value in enumerate([FAM + "-r1", "0" * 24, "e" * 64, "other.json", "./" + row[-1]]):
            self.csv([row[:i] + [value] + row[i + 1:]])
            with self.subTest(column=i), self.assertRaises((ValueError, OSError, KeyError)):
                self.verify()
        for fields in [[], [row, row], [row[:-1]], [row + ["extra"]], [[OTHER] + row[1:]],
                       [[FAM, "A" * 24, *row[2:]]], [[*row[:2], "f" * 63, *row[3:]]],
                       [row, ["bad", *row[1:]]], *[[[*row[:3], name, row[-1]]]
                       for name in ("../link.json", "dir/link.json", "\\link.json", "link")]]:
            self.csv(fields)
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                binding.selection(self.args.candidates.read_bytes(), wave.TARGETS)
        self.csv([row], header=binding.HEADER[::-1])
        with self.assertRaisesRegex(ValueError, "expected cpv"):
            self.verify()

    def test_same_id_different_bytes(self):
        save(self.link.with_name("copy.json"), dict(read(self.link), seconds=1.0))
        self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        with self.assertRaisesRegex(ValueError, "duplicate selection"):
            self.verify()
        self.csv([second])
        self.assertEqual(list(self.verify()[0]["packages"][FAM]["approved"]), [second[2]])

    def test_raw_bytes_and_siblings(self):
        self.scan()
        for path in (self.installed, self.effective, self.link):
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(file=path.name), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.verify()
            path.write_bytes(original)
        self.link.with_name("alias.json").symlink_to(self.link)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.verify()
        self.link.with_name("alias.json").unlink()
        self.link.write_bytes(b'{"exit":0,' + self.link.read_bytes()[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.verify()

    def test_edited_candidates_and_observations_in_mixed_draft(self):
        self.add(OTHER)
        original = self.scan(FAM, OTHER)
        digest = self.rows[0][2]
        for key, change in [
            ("role", "shipped"), ("owners_reviewed", True), ("record", "edited.json"),
            ("case_id", "d" * 24), ("output", "other"), ("inputs", {"a.o": "a" * 64}),
            ("input_owners", {"a.o": FAM, "./args": BASE}), ("evidence", {}),
        ]:
            draft = deepcopy(original)
            draft["packages"][FAM]["candidates"][digest][key] = change
            save(self.args.draft, draft)
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "edited candidate"):
                self.verify()
        for key, value in [
            ("notices", ["notices/test.txt"]), ("redistributable", True), ("notices_reviewed", True),
            ("restrictions_reviewed", True), ("license", "MIT"), ("missing_restrict", {FAM: ""}),
            ("observations", {FAM: {"license": "GPL-2 LGPL-2.1", "restrict": None, "blocked": []}}),
        ]:
            draft = deepcopy(original)
            draft["owners"][FAM][key] = value
            save(self.args.draft, draft)
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.verify()
        for key, value in (("approved", {digest: {}}), ("cp", "app-admin/fams"),
                           ("excluded", {self.link.name: {}})):
            draft = deepcopy(original)
            draft["packages"][FAM][key] = value
            save(self.args.draft, draft)
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.verify()

    def test_probes_and_ineligible_links(self):
        record = read(self.link)
        for output in ("conftest", "cmTC_9Af", "a.out", "meson-private/check", "/dev/null",
                       "CMakeFiles/CMakeScratch/TryCompile/tool"):
            save(self.link, dict(record, output=output, args=["-o", output, "@./args"]))
            with self.subTest(output=output), self.assertRaisesRegex(ValueError, "probe"):
                # Even if the CSV is edited to include an excluded raw JSON.
                row = [FAM, binding.check_capture.case_id(read(self.link)),
                       sha(self.link.read_bytes()), self.link.name, output]
                self.scan()
                self.csv([row])
                self.verify()
        for changes in [
            dict(env={"EBUILD_PHASE": "configure"}), dict(role="configure-probe"),
            dict(ebuild_phase="configure"), dict(env={"PF": "other-1"}), dict(cp="other/fam"),
            dict(cpv=FAM + "-r1"), dict(cwd=f"/var/tmp/portage/{FAM}0/work"),
            dict(env={"CPV": DIN}), dict(record="wrong.json"),
            dict(args=["-o", "a.out", "@./args"]),
            dict(case_id="9" * 24), dict(exit=False), dict(mode="lld"), dict(output_size=True),
            dict(output_error="missing"), dict(argv0=None), dict(env={"LDEMULATION": 2}),
            dict(args=["-o", "another"], response_files=[]),
            dict(args=["-o", "another", "@./args"]), dict(response_files=[]),
        ]:
            save(self.link, {**record, **changes})
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()

    def test_input_and_response_evidence(self):
        record = read(self.link)
        item, = record["inputs"]
        response, = record["response_files"]
        for changes in [
            dict(inputs=[item, item]), dict(inputs=[dict(item, owner=BASE)]),
            dict(inputs=[dict(item, path="/tmp/unowned.o")]), dict(inputs=[dict(item, size=True)]),
            dict(inputs=[dict(item, path="a\0.o")]), dict(input_owners={"a.o": FAM}),
            dict(inputs=[dict(item, real=[])]), dict(inputs=[dict(item, real="relative.o")]),
            dict(inputs=[dict(item, path=record["output"])]),
            dict(inputs=[item, dict(item, path="./a.o", sha256="f" * 64)]),
            dict(inputs=[dict(item, path="/usr/lib64/libc.so")]),
            dict(response_files=[dict(response, owner=BASE)]),
            dict(response_files=[dict(response, sha256=item["sha256"])]),
            dict(args=record["args"] + ["@more"],
                 response_files=[dict(response, path="more"), response]),
        ]:
            save(self.link, {**record, **changes})
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()
        self.add(FAM, shared=True)
        installed = read(self.installed)
        installed["input_owners"]["/lib64/libc.so"] = FAM
        save(self.installed, installed)
        self.scan()
        with self.assertRaisesRegex(ValueError, "conflicting owner"):
            self.verify()

    def test_effective_flags_and_snapshot(self):
        flags = read(self.effective)
        for changes in [
            dict(LICENSE="GPL-2"), dict(A=flags["A"].split()[0]), dict(A=flags["A"] + " other"),
            dict(USE=flags["USE"] + " test"), dict(PF="other-1"), dict(cpv=DIN),
            dict(RESTRICT=None), dict(RESTRICT="   "),
            *[dict(RESTRICT=f"flag? ( {r} )") for r in ("fetch", "mirror", "bindist")],
        ]:
            save(self.effective, {**flags, **changes})
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()
        save(self.effective, flags)
        draft = self.scan()
        save(self.args.draft, dict(draft, snapshot="e" * 64))
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.verify()
        save(self.args.draft, draft)
        (self.effective.parent / "status").write_text("1\n")
        with self.assertRaisesRegex(ValueError, "failed build"):
            self.verify()

    def test_installed_metadata(self):
        self.add(FAM, shared=True)
        original = read(self.installed)
        for changes in (dict(LICENSE="MIT"), dict(RESTRICT="test"), dict(RESTRICT="bindist")):
            previous = dict(cpv=FAM, LICENSE=wave.TARGETS[FAM]["license"]) | changes
            save(self.installed, dict(original, packages=original["packages"] + [previous]))
            self.scan()
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, "conflicting"):
                self.verify()
        for value in ("mirror", "fetch", "flag? ( bindist )", None):
            original["packages"][0]["RESTRICT"] = value
            save(self.installed, original)
            self.scan()
            with self.subTest(restrict=value), self.assertRaisesRegex(ValueError, "RESTRICT"):
                self.verify()
        save(self.installed, dict(original, target=DIN))
        draft = read(self.args.draft)
        draft["packages"][FAM]["installed_sha256"] = sha(self.installed.read_bytes())
        save(self.args.draft, draft)
        with self.assertRaisesRegex(ValueError, "installed metadata"):
            self.verify()

    def test_missing_compile_restrict_not_filled_from_vdb(self):
        license = wave.TARGETS[FAM]["license"]
        save(self.effective, dict(LICENSE=license))
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=FAM, LICENSE=license, RESTRICT=""))
        save(self.installed, installed)
        self.scan()
        evidence, recipes, _, gaps, warnings = self.verify()
        self.assertNotIn("restrict", evidence["owners"][FAM])
        self.assertEqual(recipes[0]["effective"], {"LICENSE": license})
        self.assertEqual(gaps["unknown_restrict"], {FAM: [FAM]})
        for field in ("A", "USE"):
            self.assertIn("no captured " + field, " ".join(warnings))

    def test_missing_and_conflicting_shared_terms(self):
        self.add(FAM, shared=True)
        other = self.add(DIN, shared=True)
        second = other.parents[1] / "installed.json"
        data = read(second)
        data["packages"][0]["RESTRICT"] = ""
        save(second, data)
        self.scan(FAM, DIN)
        evidence, _, base, gaps, _ = self.verify()
        self.assertEqual(gaps["unknown_restrict"], {BASE: [FAM]})
        packages = evidence["packages"]
        self.assertIsNone(packages[FAM]["observations"][BASE]["restrict"])
        self.assertEqual(packages[DIN]["observations"][BASE]["restrict"], "")
        self.assertNotIn("restrict", evidence["owners"][BASE])
        self.assertNotIn("RESTRICT", base[0]["flags"])
        data = read(self.installed)
        data["packages"][0]["RESTRICT"] = "test"
        save(self.installed, data)
        self.scan(FAM, DIN)
        with self.assertRaisesRegex(ValueError, "conflicting installed restrict"):
            self.verify()


@unittest.skipUnless(os.getenv("WAVE33PART01_CACHE"), "requires the offline extractor cache")
class Public(Fixtures):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "extracted"
        cls.cache = Path(os.environ["WAVE33PART01_CACHE"])
        wave.build(cls.cache, cls.work)
        cls.source = read(cls.work / "evidence.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def cli(self, status):
        command = [sys.executable, "-B", binding.__file__]
        for name, value in vars(self.args).items():
            command.extend(["--" + name, value])
        result = subprocess.run(command, capture_output=True, text=True, umask=0)
        self.assertEqual(result.returncode, status, result.stderr)
        self.assertFalse(result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        if status == 1:
            self.assertIn("gaps.json", result.stderr)

    def test_all_seven_and_private_files(self):
        for cpv in wave.TARGETS:
            link = self.add(cpv)
            flags = link.parents[2] / "effective.json"
            save(flags, dict(read(flags), USE=binding.USE[cpv][-1], RESTRICT="test"))
        direct = read(self.link)
        direct.pop("response_files")
        direct["args"] = ["--output=" + direct["output"], "a.o"]
        save(self.link, direct)
        self.scan(*wave.TARGETS)
        self.cli(0)
        out = self.args.out
        evidence, gaps = read(out / "evidence.json"), read(out / "gaps.json")
        for path in [out, *out.rglob("*")]:
            self.assertEqual(path.stat().st_mode & 0o777, 0o700 if path.is_dir() else 0o600)
        self.assertEqual(evidence["packages"].keys(), wave.TARGETS.keys())
        self.assertEqual(evidence["extractor_sha256"], {"evidence.json": binding.EXTRACTION})
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        self.assertTrue(evidence["review_required"] and gaps["review_required"])
        self.assertTrue(gaps["snapshot_checked"])
        self.assertFalse(gaps["issues"] or gaps["shared_owners"] or gaps["unknown_restrict"])
        self.assertEqual(len(gaps["files"]), 18)
        for name, digest in gaps["files"].items():
            self.assertEqual(sha((out / "notice-stage" / name).read_bytes()), digest)
        for cpv, owner in self.source["owners"].items():
            self.assertEqual(evidence["owners"][cpv], dict(owner, restrict="test", redistributable=False))
            self.assertIs(gaps["owners"][cpv]["redistributable"], False)
            for note in owner["exceptions"]:
                self.assertTrue(any(note in warning for warning in gaps["warnings"]))
            findings = gaps["source_gaps"][cpv]
            for name, archive in self.source["archives"][cpv].items():
                self.assertEqual(findings["archives"][name], {
                    k: m["gap"] for k, m in archive["members"].items() if "gap" in m
                })
            self.assertEqual(findings["gentoo"], {
                k: m["gap"] for k, m in self.source["gentoo"][cpv].items() if "gap" in m
            })
        self.cli(2)
        self.assertEqual(gaps, read(out / "gaps.json"))

    def test_mixed_subset_response_and_shared_gaps(self):
        self.add(FAM, name="second", shared=True)
        self.add(FAM, name="omit")
        other = self.add(OTHER)
        record = read(self.link)
        path = "/etc/example.args"
        record["args"][-1] = "@" + path
        record["response_files"][0]["path"] = path
        save(self.link, record)
        inst = read(self.installed)
        inst["input_owners"][path] = BASE
        save(self.installed, inst)
        flags = read(self.effective)
        del flags["RESTRICT"]
        save(self.effective, flags)
        self.scan(FAM, OTHER)
        self.csv([r for r in reversed(self.rows) if r[3] != "omit.json"])
        other.parents[2].rename(self.root / "absent")
        self.cli(1)
        out = self.args.out
        evidence, gaps = read(out / "evidence.json"), read(out / "gaps.json")
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertEqual(gaps["shared_owners"], [BASE])
        self.assertEqual(gaps["unknown_restrict"], {FAM: [FAM], BASE: [FAM]})
        self.assertEqual(set(evidence["owners"]), {FAM, BASE})
        self.assertEqual(set(evidence["packages"]), {FAM})
        for cpv in (FAM, BASE):
            self.assertIn(f"{cpv}: unknown RESTRICT", gaps["issues"])
            self.assertNotIn("restrict", evidence["owners"][cpv])
        self.assertIn(f"{BASE}: missing upstream attribution", gaps["issues"])
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        self.assertNotIn("RESTRICT", read(out / "recipes.json")[0]["effective"])
        cases = evidence["packages"][FAM]["approved"]
        digest = sha(self.link.read_bytes())
        second = sha(self.link.with_name("second.json").read_bytes())
        self.assertEqual(set(cases), {digest, second})
        self.assertEqual(cases[digest]["input_owners"], {"a.o": FAM, path: BASE})
        self.assertEqual(cases[digest]["response_files"], [path])
        self.assertNotIn("role", cases[digest])
        self.assertCountEqual(gaps["uncovered"][BASE], [
            [FAM, digest, "response_files", path], [FAM, second, "inputs", "/lib64/libc.so"],
        ])

    def test_changed_evidence_text_excerpt_and_duplicate_record(self):
        self.scan()
        work = self.args.work = self.root / "copy"
        shutil.copytree(self.work, work)
        owner = self.source["owners"][FAM]
        for name in ("evidence.json", "sources/" + owner["upstream"][0]["path"],
                     "sources/" + owner["texts"]["LGPL-2.1"]["path"]):
            file = work / name
            raw = file.read_bytes()
            file.write_bytes(raw + b" ")
            with self.subTest(file=name), self.assertRaisesRegex(ValueError, "SHA-256"):
                binding.stage(self.args)
            self.assertFalse(self.args.out.exists())
            file.write_bytes(raw)
        shutil.copyfile(self.link, self.link.with_name("copy.json"))
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    @unittest.skipUnless(os.getenv("WAVE33PART01_STAGED"), "requires staged source recipes")
    def test_indexed_configurations(self):
        import validate

        configs = self.cache / "configurations.parquet"
        self.assertEqual(sha(configs.read_bytes()), validate.PINS["release_files"]["src/configurations.parquet"])
        rows = validate.table(self.cache, "configurations")
        self.assertEqual(binding.USE.keys(), self.source["owners"].keys())
        for cpv, choices in binding.USE.items():
            records = [r for r in rows if r["cpv"] == cpv]
            self.assertCountEqual([sorted(r["use"].split()) for r in records],
                                  [sorted(s.split()) for s in choices])
            recipe = read(Path(os.environ["WAVE33PART01_STAGED"]) / cpv / "recipe.json")
            self.assertCountEqual(records, recipe["configurations"])
            for r in records:
                self.assertCountEqual(r["files"], self.source["archives"][cpv])
                name = Path(r["ebuild"]).name
                self.assertEqual(r["ebuild_sha256"], self.source["gentoo"][cpv][name]["sha256"])

    @unittest.skipUnless(os.getenv("WAVE33PART01_PART"), "requires the public pilot")
    def test_pilot(self):
        import validate

        part = Path(os.environ["WAVE33PART01_PART"])
        stats = validate.validate(part, wave.PART_SUM, self.cache / "sources.parquet")
        self.assertEqual(stats, dict(packages=2, cases=2, objects=20, direct=2))
        targets = {r["cpv"] for r in read(part / "recipes.json")}
        base = read(part / "base-recipes.json")
        self.assertTrue(all("RESTRICT" not in r["flags"] for r in base))
        self.assertTrue((targets | {r["cpv"] for r in base}).isdisjoint(wave.TARGETS))
        self.assertEqual(targets, {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        for row in validate.table(part, "invocations"):
            row["env"] = parse(row["env"])
            self.assertEqual(binding.check_capture.case_id(row), row["case_id"])
            self.assertEqual(binding.output_path(row["args"]), row["output"])
        for token in ("BSD", "GPL-2", "GPL-3", "ISC", "LGPL-2.1"):
            text = f"notices/{token}.txt"
            self.assertEqual((part / text).read_bytes(),
                             (self.work / "sources/wave33part01" / text).read_bytes())

    @unittest.skipUnless(os.getenv("WAVE33PART01_OBJECTS"), "requires root objects.parquet")
    def test_reviewer_clis(self):
        import validate

        index = Path(os.environ["WAVE33PART01_OBJECTS"])
        self.assertEqual(validate.file_hash(index), validate.PINS["release_files"]["objects.parquet"])
        inst = read(self.installed)
        inst["packages"].append(dict(cpv=GENERATOR, LICENSE="GPL-2", RESTRICT=""))
        save(self.installed, inst)
        record = read(self.link)
        record["inputs"].append(dict(path="/etc/ld.so.conf", size=20, sha256="d" * 64))
        save(self.link, record)
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py", "--cpv", FAM,
                        "--captures", args.captures, "--out", args.draft,
                        "--release-objects", index], check=True)
        self.select(read(args.draft))
        self.cli(1)
        gaps = read(args.out / "gaps.json")
        self.assertIn("verify generator", " ".join(gaps["warnings"]))
        self.assertEqual(gaps["unknown_restrict"], {})
        self.assertEqual(gaps["uncovered"][GENERATOR],
                         [[FAM, self.rows[0][2], "inputs", "/etc/ld.so.conf"]])
        self.assertEqual(read(args.out / "base-recipes.json")[0]["flags"]["RESTRICT"], "")
        repeat = subprocess.run([sys.executable, "-B", DEBUG / "review_notices.py",
                                 "--captures", args.captures, "--sources", self.work / "sources",
                                 "--recipes", args.out / "recipes.json",
                                 "--base-recipes", args.out / "base-recipes.json",
                                 "--evidence", args.out / "evidence.json",
                                 "--out", self.root / "repeat"], capture_output=True)
        self.assertEqual(repeat.returncode, 1, repeat.stderr)
        result = parse(repeat.stdout)
        for key in ("files", "owners", "issues", "uncovered", "review_required"):
            self.assertEqual(gaps[key], result[key])



if __name__ == "__main__":
    unittest.main()
