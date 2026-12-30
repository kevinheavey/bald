"""Offline checks for the wave30part3 binder. See binding.md for public inputs."""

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

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
from pilot.wave30part3 import bind_captures as binding, extract_wave30part3 as extract
from review_owners import parse, scan, sha

TARGET = "app-admin/killproc-2.13-r2"
SECOND = "dev-libs/iksemel-1.4-r2"
OTHER = "app-admin/killproc-2.13-r20"
SHARED = "sys-libs/glibc-2.43-r7"
CACHE = os.getenv("WAVE30_CACHE")


def save(path, value):
    path.write_bytes(json.dumps(value, sort_keys=True).encode() + b"\n")


def read(path):
    return parse(path.read_bytes())


class Fixtures(unittest.TestCase):
    """Small protocol fixtures. No package code runs and no rights are asserted."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name).resolve()
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", out=root / "bound")
        self.link = self.add(TARGET)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="link", shared=False):
        directory = self.args.captures / cpv.replace("/", "__")
        links = directory / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (directory / "effective.json").exists():
            spec = extract.TARGETS.get(cpv, {"license": "MIT", "archive": "other.tgz"})
            save(directory / "effective.json", dict(LICENSE=spec["license"], RESTRICT="",
                                                    A=Path(spec["archive"]).name))
            (directory / "status").write_text("0\n")
            save(links.parent / "installed.json", dict(
                target=cpv, packages=[dict(cpv=SHARED, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so": SHARED}, target_elf=[{"output_build_id": "id"}],
            ))
        inputs = [dict(path="local.o", sha256="a" * 64, size=3)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so", real="/usr/lib64/libc.so",
                               sha256="b" * 64, size=8))
        output = "bin/" + name + ",out"
        path = links / (name + ".json")
        save(path, dict(
            argv0="ld", args=["-o", output, "local.o", "@./args"],
            cwd=f"/var/tmp/portage/{cpv}/work",
            env=dict(CATEGORY=cpv.split("/")[0], PF=cpv.split("/")[1], EBUILD_PHASE="compile"),
            output=output, output_kind="dyn", output_sha256="f" * 64, output_size=1,
            output_build_id="id", depfile=True, exit=0, flavor="bfd", mode="bfd", inputs=inputs,
            response_files=[dict(path="./args", sha256="c" * 64, size=7)],
        ))
        return path

    def csv(self, rows, header=binding.HEADER):
        with self.args.candidates.open("w", encoding="utf-8", newline="") as stream:
            csv.writer(stream).writerows([header, *rows])

    def choose(self, draft):
        self.rows = [[cpv, c["case_id"], digest, c["record"], c["output"]]
                     for cpv, p in draft["packages"].items()
                     for digest, c in p["candidates"].items()]
        self.csv(self.rows)

    def scan(self, *targets):
        draft, inventory = scan(self.args.captures, targets or [TARGET])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.choose(draft)
        return draft

    def select(self):
        return binding.selection(self.args.candidates.read_bytes(), extract.TARGETS)[0]

    def bind(self):
        # Only the metadata join is tested here. CLI tests use the real byte pin.
        source = dict(owners=extract.TARGETS, provenance=extract.TARGETS,
                      source_revision=extract.SOURCE, public_revision=extract.PUBLIC,
                      part=extract.PART)
        return binding.bind(self.args.captures, read(self.args.draft), self.select(), source)


class Checks(Fixtures):
    def test_selection(self):
        self.scan()
        row, = self.rows
        self.assertEqual(self.select()[TARGET]["link.json"][2], "bin/link,out")
        for header, rows in [
            (binding.HEADER[::-1], [row]), (binding.HEADER, []),
            (binding.HEADER, [row[:-1]]), (binding.HEADER, [row + ["extra"]]),
            (binding.HEADER, [row, row]), (binding.HEADER, [[OTHER, *row[1:]]]),
        ]:
            self.csv(rows, header)
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                self.select()
        for i, replacement in [(0, "../p-1"), (1, "A" * 24), (1, "0" * 23),
                               (2, "g" * 64), (2, "f" * 63), (3, "dir/link.json"),
                               (3, "../link.json"), (3, r"..\link.json"), (4, "")]:
            self.csv([[*row[:i], replacement, *row[i+1:]]])
            with self.subTest(replacement=replacement), self.assertRaises(ValueError):
                self.select()

    def test_identity_and_raw_bytes(self):
        self.scan()
        self.bind()
        row, = self.rows
        for i, wrong in enumerate([SECOND, "0" * 24, "f" * 64, "missing.json", "link,out"]):
            self.csv([[*row[:i], wrong, *row[i+1:]]])
            with self.subTest(column=i), self.assertRaises((ValueError, KeyError, OSError)):
                self.bind()
        self.csv(self.rows)
        for path in (self.link, self.installed, self.effective):
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                self.bind()
            path.write_bytes(original)

    def test_case_collision(self):
        save(self.link.with_name("repeat.json"), dict(read(self.link), seconds=9))
        self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        with self.assertRaisesRegex(ValueError, "duplicate selection"):
            self.select()
        self.csv([second])
        evidence = self.bind()[0]
        self.assertEqual(set(evidence["packages"][TARGET]["approved"]), {second[2]})

    def test_mixed_draft_rechecks_each_candidate_and_owner(self):
        self.add(OTHER)
        draft = self.scan(TARGET, OTHER)
        digest = sha(self.link.read_bytes())
        for key, value in [("record", "other.json"), ("case_id", "e" * 24), ("inputs", {}),
                           ("output", "elsewhere"), ("cwd", "/tmp"), ("evidence", {}),
                           ("input_owners", {"local.o": TARGET}), ("owners_reviewed", True),
                           ("role", "shipped")]:
            edited = deepcopy(draft)
            edited["packages"][TARGET]["candidates"][digest][key] = value
            save(self.args.draft, edited)
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "edited"):
                self.bind()
        for key in ("redistributable", "restrictions_reviewed", "notices_reviewed"):
            edited = deepcopy(draft)
            edited["owners"][TARGET][key] = True
            save(self.args.draft, edited)
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "unreviewed"):
                self.bind()
        draft["owners"][TARGET]["observations"][TARGET]["restrict"] = "test"
        save(self.args.draft, draft)
        with self.assertRaisesRegex(ValueError, "inconsistent terms"):
            self.bind()

    def test_fresh_draft_cannot_excuse_bad_record(self):
        record = read(self.link)
        for changes in [
            dict(cpv=SECOND), dict(cp="app-admin/kill"), dict(case_id="e" * 24),
            dict(cwd=f"/var/tmp/portage/{OTHER}/work"), dict(env={"PF": "other-1"}),
            dict(env={"CATEGORY": "other"}), dict(env={"EBUILD_PHASE": "configure"}),
            dict(mode="lld"), dict(argv0=None), dict(args="not an array"),
            dict(args=["-o", "wrong"], response_files=[]), dict(response_files=[]),
            dict(args=["-o", "wrong", "@./args"]), dict(args=["-oa.out", "@./args"]),
            dict(response_files=[dict(record["response_files"][0], sha256="a" * 64)]),
            dict(args=["@args"]), dict(output_size=True), dict(exit=False),
            dict(inputs=2 * record["inputs"]), dict(input_owners={}),
            dict(inputs=[dict(record["inputs"][0], path="/tmp/unowned")]),
            dict(inputs=[dict(record["inputs"][0], owner=SHARED)]),
            dict(inputs=[dict(record["inputs"][0], size=True)]),
            dict(response_files=[dict(record["response_files"][0], owner=SHARED)]),
        ]:
            save(self.link, record | changes)
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.bind()

    def test_probes_and_ineligible_links(self):
        self.scan()
        record = read(self.link)
        # Select even the probes review_owners normally excludes. A matching
        # installed build ID must never let a probe through.
        for changes in [
            dict(output="conftest"), dict(output="cmTC_AB54"), dict(output="a.out"),
            dict(output="meson-private/check"), dict(output="/dev/null"),
            dict(cwd=record["cwd"] + "/CMakeFiles/CMakeScratch", output="/tmp/other"),
            dict(exit=1), dict(output_kind="rel"), dict(flavor="lld"), dict(depfile=False),
        ]:
            item = record | changes
            save(self.link, item)
            self.csv([[TARGET, binding.owners.dataset.case_id(item), sha(self.link.read_bytes()),
                       self.link.name, item["output"]]])
            with self.subTest(changes=changes), self.assertRaisesRegex(
                ValueError, "probe|failed|relocatable|GNU ld|incomplete"
            ):
                self.bind()

    def test_installed_and_effective_evidence(self):
        flags, installed = read(self.effective), read(self.installed)
        for change in [
            dict(LICENSE="MIT"), dict(PF="other-1"), dict(A="killproc-2.13.tar.gz extra"),
            dict(CPV=SECOND), dict(target=OTHER), dict(RESTRICT="  "),
            dict(RESTRICT=None), dict(USE=False),
            *[dict(RESTRICT=f"flag? ( {value} )") for value in ("mirror", "fetch", "bindist")],
        ]:
            save(self.effective, flags | change)
            self.scan()
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.bind()
        save(self.effective, flags | dict(USE="ssl"))
        for change in [dict(LICENSE="MIT"), dict(RESTRICT="test"), dict(USE="nls")]:
            old = dict(flags, cpv=TARGET) | change
            save(self.installed, dict(installed, packages=[old]))
            self.scan()
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "conflicting"):
                self.bind()
        save(self.installed, installed)
        draft = self.scan()
        save(self.args.draft, dict(draft, snapshot="e" * 64))
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.bind()
        self.scan()
        (self.effective.parent / "status").write_text("1\n")
        with self.assertRaisesRegex(ValueError, "failed build"):
            self.bind()

    def test_conflicting_installed_owner_and_restrictions(self):
        self.add(TARGET, shared=True)
        original = read(self.installed)
        for value in ("bindist", None):
            installed = deepcopy(original)
            installed["packages"][0]["RESTRICT"] = value
            save(self.installed, installed)
            self.scan()
            with self.subTest(value=value), self.assertRaisesRegex(ValueError, "RESTRICT"):
                self.bind()
        original["input_owners"]["/lib64/libc.so"] = TARGET
        save(self.installed, original)
        self.scan()
        with self.assertRaisesRegex(ValueError, "conflicting owner"):
            self.bind()

    def test_response_only_output_and_target_ownership(self):
        record = read(self.link)
        record["args"] = ["@./args"]
        save(self.link, record)
        self.scan()
        self.assertIn("verify response expansion", str(self.bind()[-1]["warnings"]))
        record["inputs"][0]["path"] = "/usr/lib64/libc.so"
        save(self.link, record)
        self.scan()
        with self.assertRaisesRegex(ValueError, "no target-owned input"):
            self.bind()

    def test_shared_installed_conflict_between_targets(self):
        for cpv, value in [(TARGET, ""), (SECOND, "test")]:
            path = self.add(cpv, shared=True).parents[1] / "installed.json"
            data = read(path)
            data["packages"][0]["RESTRICT"] = value
            save(path, data)
        self.scan(TARGET, SECOND)
        with self.assertRaisesRegex(ValueError, "conflicting installed RESTRICT"):
            self.bind()

    def test_duplicate_json_keys_and_unsafe_siblings(self):
        self.scan()
        self.link.with_name("other.json").symlink_to(self.link)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.bind()
        self.link.with_name("other.json").unlink()
        self.link.write_bytes(b'{"inputs":[],' + self.link.read_bytes()[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.bind()


@unittest.skipUnless(CACHE, "set WAVE30_CACHE for real offline extraction")
class Pinned(Fixtures):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "extracted"
        cls.cache = Path(CACHE)
        extract.build(cls.cache, cls.work)
        cls.source = read(cls.work / "owners.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def cli(self, status):
        command = [sys.executable, "-B", binding.__file__]
        for key, value in vars(self.args).items():
            command.extend(["--" + key, value])
        proc = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(proc.returncode, status, proc.stderr)
        self.assertFalse(proc.stdout)
        self.assertNotIn("Traceback", proc.stderr)
        if status == 1:
            self.assertIn("gaps.json", proc.stderr)

    def test_all_eleven(self):
        self.assertEqual(sha((self.work / "owners.json").read_bytes()), binding.EXTRACTION)
        for cpv in self.source["owners"]:
            if cpv != TARGET:
                self.add(cpv)
        record = read(self.link)
        record.pop("response_files")
        record["args"] = ["--output=" + record["output"], "local.o"]
        save(self.link, record)
        self.scan(*extract.TARGETS)
        self.cli(0)
        out = self.args.out
        evidence, gaps = read(out / "evidence.json"), read(out / "gaps.json")
        self.assertEqual(len(evidence["packages"]), 11)
        self.assertTrue(evidence["snapshot_checked"])
        self.assertTrue(evidence["review_required"] and gaps["review_required"])
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        self.assertEqual(evidence["provenance"], self.source["provenance"])
        self.assertEqual(gaps["issues"], [])
        self.assertEqual(gaps["unselected_targets"], [])
        for cpv, info in self.source["owners"].items():
            self.assertEqual(evidence["owners"][cpv],
                             dict(info, restrict="", redistributable=False))
            self.assertFalse(gaps["owners"][cpv]["redistributable"])
            self.assertIn(info["exceptions"][0], str(gaps["warnings"]))
        for name, digest in gaps["files"].items():
            self.assertEqual(sha((out / "notice-stage" / name).read_bytes()), digest)
        self.assertEqual(out.stat().st_mode & 0o777, 0o700)
        for path in out.rglob("*"):
            self.assertEqual(path.stat().st_mode & 0o077, 0, path)
        self.cli(2)
        self.assertEqual(read(out / "gaps.json"), gaps)

    def test_partial_batch_and_known_empty_do_not_fill_unknown(self):
        self.add(TARGET, name="second", shared=True)
        self.add(TARGET, name="unselected")
        other = self.add(OTHER)
        link = self.add(SECOND, shared=True)
        second_installed = link.parents[1] / "installed.json"
        inst = read(second_installed)
        inst["packages"][0]["RESTRICT"] = ""
        save(second_installed, inst)
        self.scan(TARGET, SECOND, OTHER)
        self.csv([r for r in self.rows if r[3] != "unselected.json"])
        other.parents[2].rename(self.root / "not-local")
        self.cli(1)
        out = self.args.out
        gaps, evidence = read(out / "gaps.json"), read(out / "evidence.json")
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertEqual(gaps["shared_owners"], [SHARED])
        self.assertEqual(gaps["unknown_restrict"], {SHARED: [TARGET]})
        self.assertEqual(evidence["observations"][SHARED][SECOND]["restrict"], "")
        self.assertNotIn("restrict", evidence["owners"][SHARED])
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        self.assertIn(f"{SHARED}: unknown RESTRICT", gaps["issues"])
        self.assertIn(f"{SHARED}: missing upstream attribution", gaps["issues"])
        self.assertEqual({t for t, _, _, _ in gaps["uncovered"][SHARED]}, {TARGET, SECOND})
        self.assertEqual(set(evidence["provenance"]), {TARGET, SECOND})
        self.assertEqual(set(evidence["owners"]), {TARGET, SECOND, SHARED})
        selected = evidence["packages"][TARGET]["approved"]
        self.assertEqual(len(selected), 2)
        for digest, case in selected.items():
            self.assertNotIn("role", case)
            self.assertEqual(case["input_owners"]["./args"], TARGET)
            self.assertEqual(digest, sha(self.link.with_name(case["record"]).read_bytes()))

    def test_missing_effective_restrict_and_shared_response(self):
        flags = read(self.effective)
        del flags["RESTRICT"]
        del flags["A"]
        save(self.effective, flags)
        record = read(self.link)
        path = "/etc/shared.args"
        record["args"][-1] = "@" + path
        record["response_files"][0]["path"] = path
        save(self.link, record)
        inst = read(self.installed)
        inst["packages"][0]["RESTRICT"] = ""
        inst["packages"].append(dict(cpv=TARGET, LICENSE=flags["LICENSE"], RESTRICT=""))
        inst["input_owners"][path] = SHARED
        save(self.installed, inst)
        self.scan()
        self.cli(1)
        out = self.args.out
        gaps, evidence = read(out / "gaps.json"), read(out / "evidence.json")
        self.assertNotIn("restrict", evidence["owners"][TARGET])
        self.assertNotIn("RESTRICT", read(out / "recipes.json")[0]["effective"])
        self.assertIn(f"{TARGET}: unknown RESTRICT", gaps["issues"])
        self.assertIn(f"{TARGET}: no captured A", gaps["warnings"])
        self.assertEqual(gaps["unknown_restrict"], {TARGET: [TARGET]})
        self.assertEqual(gaps["uncovered"][SHARED],
                         [[TARGET, self.rows[0][2], "response_files", path]])
        self.assertEqual(evidence["owners"][SHARED]["restrict"], "")

    def test_corrupt_sources_and_duplicate_record_leave_no_output(self):
        self.scan()
        work = self.args.work = self.root / "copy"
        shutil.copytree(self.work, work)
        info = self.source["owners"][TARGET]
        for path in [work / "owners.json", work / "sources" / info["upstream"][0]["path"],
                     work / "sources" / info["texts"]["GPL-2"]["path"]]:
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                binding.stage(self.args)
            self.assertFalse(self.args.out.exists())
            path.write_bytes(original)
        self.link.with_name("copy.json").write_bytes(self.link.read_bytes())
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    @unittest.skipUnless(os.getenv("BIND30_3_OBJECTS"), "set BIND30_3_OBJECTS to root objects.parquet")
    def test_both_reviewer_clis(self):
        import validate

        index = Path(os.environ["BIND30_3_OBJECTS"])
        self.assertEqual(validate.file_hash(index), validate.PINS["release_files"]["objects.parquet"])
        generator = "sys-apps/portage-3.0.83-r1"
        record = read(self.link)
        record["inputs"].append(dict(path="/etc/ld.so.conf", sha256="e" * 64, size=17))
        save(self.link, record)
        inst = read(self.installed)
        inst["packages"].append(dict(cpv=generator, LICENSE="GPL-2", RESTRICT="test"))
        save(self.installed, inst)
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py",
                        "--captures", args.captures, "--cpv", TARGET,
                        "--release-objects", index, "--out", args.draft], check=True)
        self.choose(read(args.draft))
        self.cli(1)
        report = read(args.out / "gaps.json")
        self.assertEqual(report["generator_hints"],
                         [[TARGET, self.rows[0][2], "/etc/ld.so.conf", [generator]]])
        proc = subprocess.run([sys.executable, "-B", DEBUG / "review_notices.py",
                               "--captures", args.captures, "--sources", self.work / "sources",
                               "--evidence", args.out / "evidence.json",
                               "--recipes", args.out / "recipes.json",
                               "--base-recipes", args.out / "base-recipes.json",
                               "--out", self.root / "repeat"], capture_output=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        for key in ("owners", "files", "issues", "uncovered", "review_required"):
            self.assertEqual(parse(proc.stdout)[key], report[key])

    @unittest.skipUnless(os.getenv("BIND30_3_PART"), "set BIND30_3_PART and cache both source indexes")
    def test_pinned_public_layout_and_source_indexes(self):
        import validate

        part = Path(os.environ["BIND30_3_PART"])
        counts = validate.validate(part, extract.PART_SUM, self.cache / "sources.parquet")
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        for table in ("sources", "configurations"):
            self.assertEqual(validate.file_hash(self.cache / f"{table}.parquet"),
                             validate.PINS["release_files"][f"src/{table}.parquet"])
            rows = [row for row in validate.table(self.cache, table) if row["cpv"] in extract.TARGETS]
            self.assertEqual({r["cpv"] for r in rows}, extract.TARGETS.keys())
            for row in rows:
                cpv = row["cpv"]
                origin = self.source["provenance"][cpv]
                if table == "sources":
                    self.assertEqual((row["file"], row["sha256"], row["size"], row["license"]),
                                     (origin["archive"], origin["sha256"], origin["size"],
                                      self.source["owners"][cpv]["license"]))
                else:
                    self.assertEqual(row["files"], [origin["archive"]])
                    self.assertEqual(row["ebuild_sha256"], origin["inputs"][row["ebuild"]])
        for name in ("BSD", "GPL-2", "GPL-3", "LGPL-2.1", "LGPL-3"):
            text = self.work / "sources/wave30part3/gentoo/licenses" / name
            self.assertEqual(text.read_bytes(), (part / f"notices/{name}.txt").read_bytes())

        pilot = validate.table(part, "invocations")
        cpvs = {row["cpv"] for row in pilot}
        self.assertEqual(cpvs, {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        self.assertTrue(cpvs.isdisjoint(extract.TARGETS))
        base = {r["cpv"]: r["flags"] for r in read(part / "base-recipes.json")}
        self.assertEqual(len(base), 4)
        self.assertTrue(all("RESTRICT" not in flags for flags in base.values()))
        # Reconstruct only the fields needed to run the link checks on
        # public paths. Synthetic depfile and VDB rows cannot recover raw IDs.
        for row in pilot:
            cpv = row["cpv"]
            row["env"] = parse(row["env"])
            self.assertEqual(binding.owners.dataset.case_id(row), row["case_id"])
            expected = {item["path"]: item["owner"] for item in row["inputs"]}
            self.assertEqual(set(expected.values()), {cpv, *base})
            path = self.add(cpv)
            for item in row["inputs"]:
                item.pop("owner")
                if item["real_path"]:
                    item["real"] = item["real_path"]
            save(path, dict(row, depfile=True))
            # Leave the target and both generated files to the resolver.
            installed = {p: c for p, c in expected.items() if c != cpv and not p.startswith("/etc/")}
            save(path.parents[1] / "installed.json", dict(
                target=cpv, input_owners=installed,
                packages=[dict(cpv=c, **flags) for c, flags in base.items()],
            ))
            draft, inventories = scan(self.args.captures, [cpv])
            digest = sha(path.read_bytes())
            rows = {path.name: (row["case_id"], digest, row["output"])}
            cases = binding.links(path.parents[2], cpv, rows, draft["packages"][cpv],
                                  read(path.parents[1] / "installed.json"), inventories[cpv])
            self.assertEqual(cases[digest]["input_owners"], expected)
            self.choose(draft)
            with self.assertRaisesRegex(ValueError, "no wave30part3 candidates"):
                self.select()


if __name__ == "__main__":
    unittest.main()
