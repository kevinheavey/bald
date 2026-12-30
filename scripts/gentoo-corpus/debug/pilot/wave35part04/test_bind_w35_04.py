"""Offline wave 35 part 04 binding tests. See binding.md for the public inputs."""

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
from pilot.wave35part04 import bind_captures as binder, extract
import review_owners
from review_owners import parse, sha

GRISBI = "app-office/grisbi-3.90.1"
CATDVI = "dev-tex/catdvi-0.14-r2"
AIRSCAN = "media-gfx/sane-airscan-0.99.36"
PNMIXER = "media-sound/pnmixer-0.7.2-r3"
WMPASMAN = "x11-plugins/wmpasman-2.2"
OTHER = "app-admin/fetchlog-1.6"
SHARED = "sys-libs/glibc-2.43-r7"


def save(path, obj):
    path.write_bytes((json.dumps(obj, sort_keys=True) + "\n").encode())


def read(path):
    return parse(path.read_bytes())


class Batch(unittest.TestCase):
    """Synthetic captures in the private layout. No package builds or decisions."""

    def setUp(self):
        self.root = root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", work=root / "work",
                                       out=root / "bound")
        self.link = self.add(CATDVI)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="one", shared=False):
        folder = self.args.captures / cpv.replace("/", "__")
        links = folder / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (folder / "effective.json").exists():
            spec = extract.TARGETS.get(cpv, dict(license="MIT", archive="other", use=[""]))
            save(folder / "effective.json", dict(
                LICENSE=spec["license"], RESTRICT="", A=Path(spec["archive"]).name,
                USE=" ".join(reversed(spec["use"][-1].split())), CFLAGS="-O0 -g -pipe",
            ))
            save(links.parent / "installed.json", dict(
                target=cpv, packages=[dict(cpv=SHARED, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so": SHARED}, target_elf=[],
            ))
            (folder / "status").write_bytes(b"0\n")
        path = links / (name + ".json")
        category, pf = cpv.split("/")
        output = "bin/" + name + ",out"
        inputs = [dict(path="./local.o", size=7, sha256="a" * 64)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so", real="/usr/lib64/libc.so",
                               size=8, sha256="b" * 64))
        save(path, dict(
            argv0="ld.bfd", args=["-o", output, "./local.o", "@./flags.rsp"],
            cwd=f"/var/tmp/portage/{cpv}/work", flavor="bfd", mode="bfd", depfile=True, exit=0,
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile"), inputs=inputs,
            response_files=[dict(path="./flags.rsp", size=10, sha256="c" * 64)],
            output=output, output_kind="dyn", output_sha256="d" * 64, output_size=11,
        ))
        return path

    def csv(self, rows, header=("cpv", "case_id", "capture_sha256", "record", "output")):
        with self.args.candidates.open("w", encoding="utf-8", newline="") as stream:
            csv.writer(stream).writerows([header, *rows])

    def scan(self, *targets):
        draft, inventory = review_owners.scan(self.args.captures, targets or [CATDVI])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.rows = [[cpv, c["case_id"], digest, c["record"], c["output"]]
                     for cpv, p in draft["packages"].items()
                     for digest, c in p["candidates"].items()]
        self.csv(self.rows)
        return draft

    def reject(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            binder.stage(self.args)
        self.assertFalse(os.path.lexists(self.args.out))

    def cli(self, expected):
        command = [sys.executable, "-B", binder.__file__]
        for key, value in vars(self.args).items():
            command.extend(["--" + key, value])
        proc = subprocess.run(command, capture_output=True, text=True, umask=0)
        self.assertEqual(proc.returncode, expected, proc.stderr)
        self.assertEqual(proc.stdout, "")
        self.assertNotIn("Traceback", proc.stderr)
        if expected == 1:
            self.assertIn("gaps.json", proc.stderr)


class Fixtures(Batch):
    def setUp(self):
        super().setUp()
        # Tiny stand-ins only in this class. Pinned runs the original CLI and
        # committed extractor with the production pins unchanged.
        work = self.args.work
        (work / "sources").mkdir(parents=True)
        owners, members = {}, {}
        for cpv, spec in extract.TARGETS.items():
            token = spec["license"].rstrip("+")
            path = work / "sources" / token
            path.write_bytes(token.encode())
            ref = dict(path=token, sha256=sha(path.read_bytes()))
            owners[cpv] = dict(license=spec["license"], upstream=[ref], texts={token: ref})
            members[cpv] = dict(
                archive=spec["archive"], size=spec["size"], sha256=spec["sha256"],
                patches=[], unselected=[], other_members={},
                configurations=[dict(use=u, files=[spec["archive"]]) for u in spec["use"]],
            )
        save(work / "owners.json", dict(owners=owners, packages={}))
        save(work / "members.json", members)
        pins = {name: sha((work / name).read_bytes()) for name in binder.EXTRACTOR}
        self.enterContext(patch.dict(binder.EXTRACTOR, pins))

    def test_csv_and_exact_identity(self):
        self.scan()
        row, = self.rows
        self.assertEqual(row[-1], "bin/one,out")
        for header, rows in [
            (binder.HEADER[::-1], [row]), (binder.HEADER, []), (binder.HEADER, [row[:-1]]),
            (binder.HEADER, [row + ["extra"]]), (binder.HEADER, [row, row]),
        ]:
            self.csv(rows, header)
            self.reject("expected|incomplete|duplicate|no wave")
        for i, value in [(0, "dev-tex/catdvi"), (0, "dev-tex/catdvi-0.14-r1"), (1, "A" * 24),
                         (1, "0" * 24), (2, "e" * 63), (2, "e" * 64), (3, "../one.json"),
                         (3, r"sub\one.json"), (4, "one,out")]:
            with self.subTest(column=i, value=value):
                changed = row.copy()
                changed[i] = value
                self.csv([changed])
                self.reject("invalid|no wave|mismatch")
        self.link.rename(self.link.with_name("moved.json"))
        self.csv([[*row[:3], "moved.json", row[4]]])
        self.reject("edited candidate")

    def test_same_case_different_captures(self):
        save(self.link.with_name("two.json"), dict(read(self.link), seconds=0.125))
        self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        self.reject("duplicate selection")
        self.csv([second])
        self.assertEqual(binder.stage(self.args), 0)
        selected = read(self.args.out / "evidence.json")["packages"][CATDVI]["approved"]
        self.assertEqual(list(selected), [second[2]])
        self.assertEqual(selected[second[2]]["record"], "two.json")

    def test_raw_hashes_duplicate_keys_and_snapshot(self):
        draft = self.scan()
        for path in (self.link, self.effective, self.installed):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(path=path):
                self.reject("SHA-256 mismatch")
            path.write_bytes(raw)
        save(self.args.draft, dict(draft, snapshot="0" * 64))
        self.reject("stale ownership snapshot")
        self.args.draft.write_bytes(b'{"packages": {},' + self.args.draft.read_bytes()[1:])
        self.reject("duplicate key")
        save(self.args.draft, draft)
        self.link.write_bytes(b'{"exit": 1,' + self.link.read_bytes()[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        self.reject("duplicate key")

    def test_mixed_draft_still_checks_selected_rows(self):
        other = self.add(OTHER)
        draft = self.scan(CATDVI, OTHER)
        other.parents[2].rename(self.root / "absent")
        digest = sha(self.link.read_bytes())
        for where, change in [
            ("candidate", dict(role="test")), ("candidate", dict(owners_reviewed=True)),
            ("candidate", dict(input_owners={"./local.o": CATDVI, "./flags.rsp": SHARED})),
            ("candidate", dict(inputs={})), ("candidate", dict(evidence={})),
            ("package", dict(approved={digest: {}})), ("owner", dict(redistributable=True)),
            ("owner", dict(missing_restrict={CATDVI: ""})), ("owner", dict(restrictions_reviewed=True)),
            ("owner", dict(observations={CATDVI: dict(license="GPL-2+", restrict="test", blocked=[])})),
        ]:
            with self.subTest(where=where, change=change):
                edited = deepcopy(draft)
                package = edited["packages"][CATDVI]
                row = {"candidate": package["candidates"][digest], "package": package,
                       "owner": edited["owners"][CATDVI]}[where]
                row.update(change)
                save(self.args.draft, edited)
                self.reject("draft|edited|inconsistent|unreviewed")
        save(self.args.draft, draft)
        self.assertEqual(binder.stage(self.args), 0)
        report = read(self.args.out / "gaps.json")
        self.assertEqual(report["outside_part_rows"], 1)
        self.assertFalse(report["snapshot_checked"])
        self.assertEqual(report["unselected_targets"], sorted(extract.TARGETS.keys() - {CATDVI}))
        self.assertEqual(list(read(self.args.out / "evidence.json")["packages"]), [CATDVI])

    def reject_record(self, record, reason):
        save(self.link, record)
        self.scan()
        if not self.rows:  # Try to select even a record that review_owners excluded.
            self.csv([[CATDVI, "0" * 24, sha(self.link.read_bytes()), self.link.name, record["output"]]])
        self.reject(reason)

    def test_reject_probes_even_when_output_matches(self):
        original = read(self.link)
        for change in [
            dict(output="conftest"), dict(output="cmTC_ABcd"), dict(output="a.out"),
            dict(output="meson-private/probe"), dict(output="/dev/./null"),
            dict(cwd=original["cwd"] + "/CMakeFiles/CMakeScratch", output="/tmp/result"),
            dict(env={"EBUILD_PHASE": "configure"}), dict(ebuild_phase="configure"),
            dict(role="configure-probe"), dict(role="probe"),
        ]:
            with self.subTest(change=change):
                record = {**original, **change}
                record["args"] = ["--output=" + record["output"], "./local.o", "@./flags.rsp"]
                self.reject_record(record, "configure probe")

    def test_invalid_links_with_fresh_draft(self):
        original = read(self.link)
        obj, rsp = original["inputs"][0], original["response_files"][0]
        for change in [
            dict(cpv=GRISBI), dict(cp="dev-tex/other"), dict(record="wrong.json"),
            dict(cwd=f"/var/tmp/portage/{CATDVI}0/work"), dict(env={"PF": "wrong-1"}),
            dict(case_id="1" * 24), dict(argv0="ld.lld"), dict(mode="lld"), dict(flavor="lld"),
            dict(configuration="release"), dict(attempt="test-bfd"),
            dict(exit=2), dict(exit=False), dict(output_kind="rel"), dict(output_error="failed"),
            dict(depfile=False), dict(output_size=True), dict(output_sha256="a" * 63),
            dict(response_files=[]), dict(args=["--output=wrong", "@./flags.rsp"]),
            dict(response_files=[dict(rsp, owner=SHARED)]), dict(inputs=[dict(obj, owner=SHARED)]),
            dict(inputs=[obj, obj]), dict(inputs=[dict(obj, path="/tmp/unresolved.o")]),
            dict(inputs=[dict(obj, size=True)]), dict(inputs=[dict(obj, sha256="changed")]),
            dict(inputs=[obj, dict(obj, path="local.o", sha256="9" * 64)]),
            dict(inputs=[dict(obj, path=original["output"])]), dict(input_owners={}),
            dict(inputs=[dict(obj, path="/usr/lib64/libc.so")]),
        ]:
            with self.subTest(change=change):
                self.reject_record({**original, **change},
                                   "CPV|invalid|mismatch|identity|link|GNU|output|duplicate|owner"
                                   "|input|alias|relocatable|response")

    def test_response_order_shared_owner_and_implicit_output(self):
        path = "/etc/shared.rsp"
        installed = read(self.installed)
        installed["input_owners"][path] = SHARED
        installed["packages"][0]["RESTRICT"] = ""
        save(self.installed, installed)
        record = read(self.link)
        record["args"] = ["@" + path, "@./flags.rsp"]
        record["response_files"].append(dict(path=path, sha256="7" * 64, size=17))
        self.reject_record(record, "response order")
        record["response_files"].reverse()
        save(self.link, record)
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["uncovered"][SHARED], [[CATDVI, self.rows[0][2], "response_files", path]])
        self.assertFalse(gaps["unknown_restrict"])
        self.assertIn("verify response", " ".join(gaps["warnings"]))

    def test_metadata_and_restrictions(self):
        flags = read(self.effective)
        for change, reason in [
            (dict(LICENSE="GPL-2"), "LICENSE"), (dict(PF="catdvi-0.14"), "identity"),
            (dict(A="wrong.tar.gz"), "source A"), (dict(USE="test"), "source USE"),
            (dict(RESTRICT=None), "RESTRICT"), (dict(RESTRICT="  "), "RESTRICT"),
            (dict(CFLAGS="-O0 -g -O2"), "debug CFLAGS"), (dict(CXXFLAGS="-O0 -g -g0"), "debug CXXFLAGS"),
            (dict(INHERITED=None), "invalid INHERITED"),
            *[(dict(RESTRICT=f"flag? ( {t} )"), "blocked") for t in ("fetch", "mirror", "bindist")],
        ]:
            with self.subTest(change=change):
                save(self.effective, {**flags, **change})
                self.scan()
                self.reject(reason)
        save(self.effective, flags)
        installed = read(self.installed)
        for prev in [dict(LICENSE="MIT"), dict(LICENSE="GPL-2+", RESTRICT="test")]:
            save(self.installed, dict(installed, packages=[dict(cpv=CATDVI, **prev)]))
            self.scan()
            self.reject("conflicting installed")
        save(self.installed, dict(installed, target_distfiles=["other.tar.xz"]))
        self.scan()
        self.reject("installed distfiles")
        save(self.installed, installed)
        self.scan()
        save(self.installed, dict(installed, target=GRISBI))
        draft = read(self.args.draft)
        draft["packages"][CATDVI]["installed_sha256"] = sha(self.installed.read_bytes())
        save(self.args.draft, draft)
        self.reject("installed metadata")

    def test_missing_restrict_is_not_empty_or_borrowed(self):
        self.add(CATDVI, shared=True)
        second = self.add(PNMIXER, shared=True)
        for target, path in [(CATDVI, self.installed), (PNMIXER, second.parents[1] / "installed.json")]:
            installed = read(path)
            if target == CATDVI:
                installed["packages"].append(dict(cpv=CATDVI, LICENSE="GPL-2+", RESTRICT=""))
            else:
                installed["packages"][0]["RESTRICT"] = ""
            save(path, installed)
        save(self.effective, dict(LICENSE="GPL-2+"))
        self.effective.with_name("status").unlink()
        self.scan(CATDVI, PNMIXER)
        self.assertEqual(binder.stage(self.args), 1)
        out = self.args.out
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {CATDVI: [CATDVI], SHARED: [CATDVI]})
        self.assertEqual(gaps["shared_owners"], [SHARED])
        self.assertEqual(gaps["source_gaps"][CATDVI]["missing_fields"], ["A", "USE", "INHERITED"])
        self.assertIn("no build status", " ".join(gaps["warnings"]))
        evidence = read(out / "evidence.json")
        for owner in (SHARED, CATDVI):
            self.assertNotIn("restrict", evidence["owners"][owner])
            self.assertIn(f"{owner}: unknown RESTRICT", gaps["issues"])
        self.assertEqual(evidence["owners"][PNMIXER]["restrict"], "")
        for cpv, expected in [(CATDVI, None), (PNMIXER, "")]:
            obs = evidence["packages"][cpv]["observations"]
            self.assertEqual(obs[SHARED]["restrict"], expected)
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        self.assertNotIn("RESTRICT", read(out / "recipes.json")[0]["effective"])

    def test_external_target_input_needs_its_own_installed_evidence(self):
        path = "/usr/lib64/previous.a"
        link = read(self.link)
        link["inputs"].append(dict(path=path, size=8, sha256="e" * 64))
        link["args"].append(path)
        save(self.link, link)
        installed = read(self.installed)
        installed["input_owners"][path] = CATDVI
        save(self.installed, installed)
        self.scan()
        self.reject("missing installed target")

        installed["packages"].append(dict(cpv=CATDVI, LICENSE="GPL-2+"))
        save(self.installed, installed)
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        out = self.args.out
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {CATDVI: [CATDVI]})
        self.assertEqual(gaps["source_gaps"][CATDVI]["installed_inputs"], [[self.rows[0][2], path]])
        evidence = read(out / "evidence.json")
        package = evidence["packages"][CATDVI]
        self.assertIsNone(package["installed_target"]["restrict"])
        self.assertEqual(package["observations"][CATDVI]["restrict"], "")
        self.assertNotIn("restrict", evidence["owners"][CATDVI])
        self.assertNotIn("RESTRICT", read(out / "recipes.json")[0]["effective"])

    def test_installed_conflicts_and_ambiguous_paths(self):
        self.add(CATDVI, shared=True)
        second = self.add(PNMIXER, shared=True)
        installed = read(self.installed)
        installed["packages"][0]["RESTRICT"] = "test"
        save(self.installed, installed)
        other = second.parents[1] / "installed.json"
        save(other, dict(read(other), packages=[dict(cpv=SHARED, LICENSE="LGPL-2.1+", RESTRICT="")]))
        self.scan(CATDVI, PNMIXER)
        self.reject("conflicting installed RESTRICT")
        installed["packages"][0]["RESTRICT"] = "mirror"
        save(self.installed, installed)
        self.scan()
        self.reject("blocked")
        installed["input_owners"]["/lib64/libc.so"] = CATDVI
        save(self.installed, installed)
        self.scan()
        self.reject("conflicting owner")

    def test_repeated_compile_observations(self):
        archive = read(self.effective)["A"]
        observations = self.effective.with_name("archives")
        save(self.installed, dict(read(self.installed), target_distfiles=[archive]))
        flags = dict(read(self.effective), INHERITED=" autotools extra", CXXFLAGS="-O0 -g3 -pipe")
        save(self.effective, flags)
        self.scan()
        for data in ("", f"{archive}\nother.tar\n", f"{archive} {archive}\n"):
            observations.write_text(data)
            self.reject("archives mismatch")
        observations.write_text(f"  {archive}\n{archive} \n")
        self.assertEqual(binder.stage(self.args), 0)
        package = read(self.args.out / "evidence.json")["packages"][CATDVI]
        self.assertEqual(package["sidecar_sha256"]["archives"], sha(observations.read_bytes()))
        gaps = read(self.args.out / "gaps.json")["source_gaps"][CATDVI]
        self.assertEqual(gaps["additional_eclasses"], ["extra"])

    def test_status_unsafe_siblings_and_new_destination(self):
        self.scan()
        status = self.effective.with_name("status")
        status.write_bytes(b"1\n")
        self.reject("failed build")
        status.write_bytes(b"0\n")
        archives = status.with_name("archives")
        archives.write_bytes(b"wrong.tar.gz\n")
        self.reject("archives mismatch")
        archives.write_text(read(self.effective)["A"] + "\n")
        sibling = self.link.with_name("sibling.json")
        sibling.symlink_to(self.link)
        self.reject("unsafe")
        sibling.unlink()
        sibling.write_bytes(self.link.read_bytes())
        self.reject("duplicate record")
        self.args.out.symlink_to(self.root / "absent")
        with self.assertRaisesRegex(ValueError, "output must be new"):
            binder.stage(self.args)
        self.assertTrue(self.args.out.is_symlink())


@unittest.skipUnless(os.getenv("WAVE35PART04_CACHE"), "set WAVE35PART04_CACHE for pinned sources")
class Pinned(Batch):
    @classmethod
    def setUpClass(cls):
        cls.cache = Path(os.environ["WAVE35PART04_CACHE"])
        cls.work = Path(cls.enterClassContext(tempfile.TemporaryDirectory())) / "extracted"
        with patch("sources.urlopen", side_effect=AssertionError("unexpected download")), \
                patch("subprocess.check_output", side_effect=AssertionError("unexpected curl")):
            extract.prepare(cls.cache, cls.work)
        cls.sources = read(cls.work / "owners.json")["owners"]
        cls.members = read(cls.work / "members.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def test_all_five_and_both_pnmixer_configurations(self):
        direct = read(self.link)
        direct.pop("response_files")
        direct["args"] = ["--output=" + direct["output"], "./local.o"]
        save(self.link, direct)
        for cpv in self.sources.keys() - {CATDVI}:
            self.add(cpv)
        probe = self.add(CATDVI, "probe")
        save(probe, dict(read(probe), output="conftest", args=["-o", "conftest", "@./flags.rsp"]))
        self.scan(*self.sources)
        self.assertEqual(len(self.rows), 5)
        self.cli(0)
        out = self.args.out
        for path in [out, *out.rglob("*")]:
            self.assertEqual(path.stat().st_mode & 0o777, 0o700 if path.is_dir() else 0o600)
        report = read(out / "gaps.json")
        evidence = read(out / "evidence.json")
        self.assertTrue(report["review_required"] and evidence["review_required"] and report["snapshot_checked"])
        self.assertEqual(report["issues"], [])
        self.assertEqual(len(report["files"]), 11)
        self.assertEqual(sum(len(r["unselected_code"]) for r in report["source_gaps"].values()), 224)
        self.assertIn("clipboard.c", report["source_gaps"][WMPASMAN]["unselected_code"])
        self.assertEqual(evidence["extractor_sha256"], binder.EXTRACTOR)
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        self.assertEqual(set(evidence["packages"]), {GRISBI, CATDVI, AIRSCAN, PNMIXER, WMPASMAN})
        self.assertEqual(sum(len(o["upstream"]) for o in evidence["owners"].values()), 540)
        for cpv, cid, digest, name, output in self.rows:
            owner = evidence["owners"][cpv]
            self.assertIs(owner["redistributable"], False)
            self.assertIs(report["owners"][cpv]["redistributable"], False)
            for key, value in self.sources[cpv].items():
                self.assertEqual(owner[key], value)
            package = evidence["packages"][cpv]
            case = package["approved"][digest]
            self.assertEqual((case["case_id"], case["record"], case["output"]), (cid, name, output))
            self.assertNotIn("role", case)
            self.assertNotIn("owners_reviewed", case)
            self.assertEqual(case["input_owners"]["./local.o"], cpv)
            self.assertEqual(package["source"]["configurations"], self.members[cpv]["configurations"][-1:])
        for path, digest in report["files"].items():
            self.assertEqual(sha((out / "notice-stage" / path).read_bytes()), digest)
        self.cli(2)
        self.assertEqual(report, read(out / "gaps.json"))

        flags = self.args.captures / PNMIXER.replace("/", "__") / "effective.json"
        first = self.members[PNMIXER]["configurations"][0]
        save(flags, dict(read(flags), USE=first["use"]))
        self.scan(PNMIXER)
        self.args.out = self.root / "no-test"
        self.cli(0)
        package = read(self.args.out / "evidence.json")["packages"][PNMIXER]
        self.assertEqual(package["source"]["configurations"], [first])

    def test_changed_indexes_and_notice_bytes(self):
        self.scan()
        work = self.args.work = self.root / "copy"
        shutil.copytree(self.work, work)
        source = self.sources[CATDVI]
        for name in [*binder.EXTRACTOR, "sources/" + source["upstream"][0]["path"],
                     "sources/" + source["texts"]["GPL-2"]["path"]]:
            path = work / name
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(name=name):
                self.reject("SHA-256 mismatch")
            path.write_bytes(raw)
        path.rename(self.root / "text")
        path.symlink_to(self.root / "text")
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    @unittest.skipUnless(os.getenv("WAVE35PART04_PUBLIC"), "set WAVE35PART04_PUBLIC for pilot and objects")
    def test_pilot_shared_inputs_and_reviewer_clis(self):
        import validate

        public = Path(os.environ["WAVE35PART04_PUBLIC"])
        part, objects = public / "part-01", public / "objects.parquet"
        counts = validate.validate(part, extract.PART_SUM, self.cache / extract.REV / "sources.parquet", objects)
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        rows = validate.table(part, "invocations")
        self.assertEqual({r["cpv"] for r in rows}, {OTHER, "app-admin/genromfs-0.5.7"})
        for row in rows:
            self.assertNotIn(row["cpv"], self.sources)
            row["env"] = parse(row["env"])
            self.assertEqual(review_owners.dataset.case_id(row), row["case_id"])
        for token in ("GPL-2", "GPL-3"):
            path = self.work / "sources/wave35part04/gentoo/licenses" / token
            self.assertEqual(path.read_bytes(), (part / f"notices/{token}.txt").read_bytes())

        # Use only shared file metadata and flags in a new test link. Keep the
        # pilot's own case, build product and decisions out of the selection.
        base = read(part / "base-recipes.json")
        installed = [dict(cpv=b["cpv"], **b["flags"]) for b in base]
        shared = {b["cpv"] for b in installed}
        record = read(self.link)
        claims, expected = {}, {}
        for item in rows[0]["inputs"]:
            if item["owner"] not in shared:
                continue
            path = item["path"]
            expected[path] = item["owner"]
            raw = {k: item[k] for k in ("path", "size", "sha256")}
            if item["real_path"]:
                raw["real"] = item["real_path"]
            if item["symlinks"]:
                raw["symlinks"] = parse(item["symlinks"])
            if not path.startswith("/etc/"):
                claims[raw.get("real", path)] = item["owner"]
            record["inputs"].append(raw)
        save(self.link, record)
        save(self.installed, dict(target=CATDVI, packages=installed, input_owners=claims))
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py",
                        "--captures", args.captures, "--cpv", CATDVI,
                        "--release-objects", objects, "--out", args.draft], check=True)
        draft = read(args.draft)
        (digest, case), = draft["packages"][CATDVI]["candidates"].items()
        self.assertEqual(digest, sha(self.link.read_bytes()))
        self.csv([[CATDVI, case["case_id"], digest, case["record"], case["output"]]])
        self.cli(1)
        gaps = read(args.out / "gaps.json")
        self.assertEqual(gaps["shared_owners"], sorted(shared))
        self.assertEqual(gaps["unknown_restrict"], {owner: [CATDVI] for owner in shared})
        self.assertEqual(len(expected), 18)
        self.assertEqual({path: owner for owner, uses in gaps["uncovered"].items()
                          for c, h, group, path in uses if (c, h, group) == (CATDVI, digest, "inputs")},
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

    @unittest.skipUnless(os.getenv("WAVE35PART04_RELEASE"), "set WAVE35PART04_RELEASE for release indexes")
    def test_public_release_package_and_probe_names(self):
        import pyarrow.parquet as pq
        import validate

        def rows(name, columns):
            path = Path(os.environ["WAVE35PART04_RELEASE"]) / (name + ".parquet")
            self.assertEqual(validate.file_hash(path), validate.PINS["release_files"][path.name])
            return pq.read_table(path, columns=["cpv", *columns.split()],
                                 filters=[("cpv", "in", list(self.sources))]).to_pylist()

        for table in ("licenses", "packages"):
            data = rows(table, "license" if table == "licenses" else "license use tree_commit")
            self.assertCountEqual([row["cpv"] for row in data], self.sources.keys())
            for row in data:
                spec = extract.TARGETS[row["cpv"]]
                self.assertEqual(row["license"], spec["license"])
                if table == "packages":
                    self.assertIn(row["use"], spec["use"])
                    self.assertEqual(row["tree_commit"], validate.PINS["tree"])

        # Use only the public working directory and output spellings in a
        # fresh fixture. The release links used LLD and are never eligible.
        probes = 0
        links = 0
        for row in rows("invocations", "cwd output flavor role"):
            self.assertEqual(row["flavor"], "lld")
            record = read(self.link)
            record.update(cwd=row["cwd"], output=row["output"], env={})
            record["args"][1] = row["output"]
            if row["role"] == "configure-probe":
                with self.assertRaisesRegex(ValueError, "configure probe"):
                    binder.check_link(record, row["cpv"], "fixture", [])
                probes += 1
            else:
                links += 1
                binder.check_link(record, row["cpv"], "fixture", [])
        self.assertEqual((probes, links), (38, 14))


if __name__ == "__main__":
    unittest.main()
