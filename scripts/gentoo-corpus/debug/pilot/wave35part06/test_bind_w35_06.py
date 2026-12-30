"""Offline capture fixtures and pinned wave 35 part 06 checks. See binding.md."""

import argparse
from copy import deepcopy
import csv
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
from pilot.wave35part06 import bind_captures as binder, extract
import review_owners
from review_owners import parse, sha

CRWX = "app-text/crwx-ng-0.3.1-r3"
GEANY = "dev-util/geany-2.1"
SANE = "media-gfx/sane-frontends-1.0.14-r7"
VOLUME = "media-sound/volumeicon-0.5.1-r2"
OTHER = "app-admin/fetchlog-1.6"
LIB = "sys-libs/glibc-2.43-r7"
CACHE = os.getenv("WAVE35PART06_CACHE")
OBJECTS = os.getenv("WAVE35PART06_OBJECTS")


def read(path):
    return parse(path.read_bytes())


def save(path, data):
    path.write_bytes((json.dumps(data, sort_keys=True) + "\n").encode())


def csv_bytes(rows, header=("cpv", "case_id", "capture_sha256", "record", "output")):
    stream = io.StringIO(newline="")
    csv.writer(stream).writerows([header, *rows])
    return stream.getvalue().encode()


class Batch(unittest.TestCase):
    """Only test records have this private layout. No package is built."""

    def setUp(self):
        self.root = root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.args = argparse.Namespace(
            captures=root / "recaptured", draft=root / "draft.json",
            candidates=root / "candidates.csv", work=root / "work", out=root / "bound",
        )
        self.targets = set()
        self.link = self.add(CRWX)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="one", shared=False):
        package = self.args.captures / cpv.replace("/", "__")
        links = package / "records/links-bfd"
        if cpv not in self.targets:
            self.targets.add(cpv)
            links.mkdir(parents=True)
            (package / "status").write_bytes(b"0\n")
            target = extract.TARGETS.get(cpv, dict(archive="other.tar", uses=[""], license="MIT"))
            save(package / "effective.json", dict(
                A=Path(target["archive"]).name, USE=target["uses"][-1],
                LICENSE=target["license"], RESTRICT="", CFLAGS="-O0 -g -pipe",
            ))
            save(package / "records/installed.json", dict(
                target=cpv, input_owners={"/usr/lib64/libc.so.6": LIB},
                packages=[dict(cpv=LIB, LICENSE="LGPL-2.1+")], target_elf=[],
            ))
        inputs = [dict(path="obj/../main.o", sha256="a" * 64, size=3)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so.6", real="/usr/lib64/libc.so.6",
                               sha256="b" * 64, size=4))
        output = "./bin/" + name + ",out"
        category, pf = cpv.split("/")
        path = links / (name + ".json")
        save(path, dict(
            argv0="ld.bfd", cwd=f"/var/tmp/portage/{cpv}/work",
            args=["-o", output, "obj/../main.o", "@./flags.rsp"], mode="bfd", flavor="bfd",
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile", LD_RUN_PATH="/usr/lib64"),
            exit=0, depfile=True, output=output, output_sha256="f" * 64, output_kind="dyn",
            output_size=7, inputs=inputs,
            response_files=[dict(path="./flags.rsp", sha256="c" * 64, size=5)],
        ))
        return path

    def scan(self):
        draft, inventory = review_owners.scan(self.args.captures, self.targets)
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.choose(draft)
        return draft

    def choose(self, draft):
        self.rows = [
            [cpv, case["case_id"], digest, case["record"], case["output"]]
            for cpv, package in draft["packages"].items()
            for digest, case in package["candidates"].items()
        ]
        self.args.candidates.write_bytes(csv_bytes(self.rows))

    def reject(self, pattern):
        with self.assertRaisesRegex(ValueError, pattern):
            binder.stage(self.args)
        self.assertFalse(os.path.lexists(self.args.out))

    def cli(self, status):
        cmd = [sys.executable, "-B", binder.__file__]
        for key, path in vars(self.args).items():
            cmd.extend(["--" + key, path])
        proc = subprocess.run(cmd, capture_output=True, text=True, umask=0)
        self.assertEqual(proc.returncode, status, proc.stderr)
        self.assertEqual(proc.stdout, "")
        self.assertNotIn("Traceback", proc.stderr)
        if status == 1:
            self.assertIn("gaps.json", proc.stderr)


class Fixtures(Batch):
    def setUp(self):
        super().setUp()
        # Only the fixture tests use substitute pins. The CLI tests run the
        # committed extractor and the binder with the original digests.
        work = self.args.work
        (work / "sources").mkdir(parents=True)
        owners, members = {}, {}
        for cpv, target in extract.TARGETS.items():
            name = cpv.replace("/", "__") + ".txt"
            (work / "sources" / name).write_bytes(b"fixture")
            item = dict(path=name, sha256=sha(b"fixture"))
            owners[cpv] = dict(license=target["license"], upstream=[item],
                               texts={s.rstrip("+"): item for s in target["license"].split()})
            members[cpv] = {k: target[k] for k in ("archive", "uses", "sha256", "size")}
            members[cpv].update(unselected=[], revision=extract.REV, sums=extract.SUMS,
                                public=extract.PUBLIC, part=extract.PART, part_sum=extract.PART_SUM)
        save(work / "owners.json", dict(owners=owners, packages={}))
        save(work / "members.json", members)
        pins = {name: sha((work / name).read_bytes()) for name in binder.EXTRACTOR}
        self.enterContext(patch.object(binder, "EXTRACTOR", pins))

    def test_selection(self):
        self.scan()
        row, = self.rows
        selected, outside = binder.selection(csv_bytes([row, [OTHER, *row[1:]]]))
        self.assertEqual(selected[CRWX]["one.json"][2], "./bin/one,out")
        self.assertEqual(outside, 1)
        for data in (
            b"\xff", csv_bytes([]), csv_bytes([row], binder.HEADER[::-1]),
            csv_bytes([row[:-1]]), csv_bytes([row + ["extra"]]), csv_bytes([row, row]),
            csv_bytes([row]) + b'"truncated', csv_bytes([[OTHER, *row[1:]]]),
        ):
            with self.subTest(data=data), self.assertRaises((ValueError, csv.Error)):
                binder.selection(data)
        for i, value in (
            (0, "app-text/crwx-ng"), (0, CRWX + "0"), (1, "A" * 24), (2, "b" * 63),
            (3, "../one.json"), (3, "/one.json"), (3, "x\\one.json"), (3, "one"), (4, ""),
        ):
            changed = row.copy()
            changed[i] = value
            with self.subTest(value=value), self.assertRaises(ValueError):
                binder.selection(csv_bytes([changed]))

    def test_exact_identity_and_raw_bytes(self):
        self.scan()
        for i, value in enumerate((GEANY, "d" * 24, "e" * 64, "two.json", "bin/one,out")):
            changed = self.rows[0].copy()
            changed[i] = value
            self.args.candidates.write_bytes(csv_bytes([changed]))
            with self.subTest(column=i), self.assertRaises((ValueError, FileNotFoundError)):
                binder.stage(self.args)
        self.args.candidates.write_bytes(csv_bytes(self.rows))
        for path in (self.link, self.effective, self.installed):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(name=path.name):
                self.reject("SHA-256")
            path.write_bytes(raw)
        self.link.write_bytes(b'{"cwd":"fake",' + self.link.read_bytes()[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.args.candidates.write_bytes(csv_bytes(self.rows))
        self.reject("duplicate key")

    def test_same_case_requires_one_raw_choice(self):
        save(self.link.with_name("again.json"), dict(read(self.link), seconds=2.0))
        self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        self.reject("duplicate selection")
        self.args.candidates.write_bytes(csv_bytes([second]))
        self.assertEqual(binder.stage(self.args), 0)
        approved = read(self.args.out / "evidence.json")["packages"][CRWX]["approved"]
        self.assertEqual(list(approved), [second[2]])
        self.assertEqual(approved[second[2]]["record"], second[3])

    def test_mixed_draft_still_rechecks_selected_candidate_and_owners(self):
        other = self.add(OTHER)
        draft = self.scan()
        other.parents[2].rename(self.root / "elsewhere")
        digest = next(iter(draft["packages"][CRWX]["candidates"]))
        for change in (
            dict(record="elsewhere.json"), dict(case_id="e" * 24), dict(output="other"),
            dict(owners_reviewed=True), dict(role="shipped"), dict(inputs={}),
            dict(evidence={}), dict(input_owners={"./flags.rsp": LIB}),
        ):
            edited = deepcopy(draft)
            edited["packages"][CRWX]["candidates"][digest].update(change)
            save(self.args.draft, edited)
            with self.subTest(change=change):
                self.reject("candidate")
        for change in (
            dict(redistributable=True), dict(restrictions_reviewed=True), dict(notices_reviewed=True),
            dict(missing_restrict={CRWX: ""}), dict(license="MIT"), dict(notices=["notices/x"]),
        ):
            edited = deepcopy(draft)
            edited["owners"][CRWX].update(change)
            save(self.args.draft, edited)
            with self.subTest(change=change):
                self.reject("owner|terms|restrictions")
        draft["owners"][CRWX]["observations"][CRWX]["restrict"] = "test"
        save(self.args.draft, draft)
        self.reject("inconsistent terms")

    def test_reject_probes_and_ineligible_links_even_with_matching_csv(self):
        original = read(self.link)
        for changes in (
            dict(output="conftest"), dict(output="cmTC_123AB"), dict(output="sanitycheckc.exe"),
            dict(output="/dev/./null"), dict(output="a.out"),
            dict(cwd=original["cwd"] + "/meson-private/build"),
            dict(cwd=original["cwd"] + "/CMakeFiles/CMakeScratch/test", output="/tmp/final"),
            dict(env={"EBUILD_PHASE": "configure"}), dict(ebuild_phase="configure"),
            dict(role="configure-probe"), dict(exit=1), dict(depfile=False),
            dict(output_kind="rel"), dict(output_error="missing"), dict(output_size=True),
            dict(flavor="lld"), dict(mode="test-bfd"), dict(argv0="ld.lld"),
        ):
            record = original | changes
            record["args"] = ["-o", record["output"], "@./flags.rsp"]
            save(self.link, record)
            self.scan()
            # scan excludes some of these. Still try selecting exactly their raw bytes.
            row = [CRWX, review_owners.dataset.case_id(record), sha(self.link.read_bytes()),
                   self.link.name, record["output"]]
            self.args.candidates.write_bytes(csv_bytes([row]))
            with self.subTest(changes=changes):
                self.reject("probe|link|GNU|ELF|output|outcome|relocatable")

    def test_bad_links_in_fresh_draft(self):
        original = read(self.link)
        item = original["inputs"][0]
        for change in (
            dict(cpv=GEANY), dict(cp="app-text/other"), dict(case_id="0" * 24),
            dict(capture_sha256="1" * 64), dict(record="two.json"),
            dict(env={"CATEGORY": "dev-util"}), dict(env={"PF": "crwx-ng-0.3.1"}),
            dict(cwd=f"/var/tmp/portage/{CRWX}0/work"), dict(input_owners={}),
            dict(inputs=[item, item]), dict(inputs=[dict(item, size=False)]),
            dict(inputs=[dict(item, owner=LIB)]), dict(inputs=[dict(item, path="/tmp/no.o")]),
            dict(inputs=[dict(item, path=original["output"])]),
            dict(inputs=[item, dict(item, path="./main.o", sha256="9" * 64)]),
            dict(response_files=[]), dict(args=["-o", "other", "@./flags.rsp"]),
            dict(args=["--output=other", "main.o"], response_files=[]),
            dict(response_files=[dict(original["response_files"][0], owner=LIB)]),
        ):
            save(self.link, original | change)
            self.scan()
            with self.subTest(change=change):
                self.assertEqual(len(self.rows), 1)
                self.reject("identity|CPV|candidate|input|owner|response|output|alias")

    def test_metadata_and_snapshot(self):
        flags = read(self.effective)
        for change in (
            dict(PF="crwx-ng-0.3.1"), dict(LICENSE="MIT"), dict(RESTRICT=None),
            dict(RESTRICT=" "), dict(A="other.tar"), dict(A=flags["A"] + " extra"), dict(USE=None),
            dict(USE="amd64"), dict(USE=flags["USE"] + " amd64"),
            *[dict(RESTRICT=f"feature? ( {token} )") for token in ("bindist", "mirror", "fetch")],
        ):
            save(self.effective, flags | change)
            self.scan()
            with self.subTest(change=change):
                self.reject("identity|LICENSE|RESTRICT|source")
        save(self.effective, flags)
        inst = read(self.installed)
        for row in (dict(LICENSE="BSD"), dict(LICENSE="GPL-2+", RESTRICT="test")):
            save(self.installed, dict(inst, packages=[dict(cpv=CRWX, **row)]))
            self.scan()
            self.reject("installed target")
        save(self.installed, inst)
        draft = self.scan()
        save(self.args.draft, dict(draft, snapshot="0" * 64))
        self.reject("snapshot")
        save(self.args.draft, draft)
        (self.effective.parent / "archives").write_text(flags["A"] + "\nother.zip\n")
        self.reject("archives")
        (self.effective.parent / "status").write_text("1\n")
        self.reject("failed build")

    def test_installed_identity_even_with_new_hash(self):
        self.add(OTHER)
        draft = self.scan()
        inst = read(self.installed)
        for change, reason in (
            (dict(target=GEANY), "installed target"),
            (dict(packages=inst["packages"] * 2), "duplicate key"),
            (dict(target_distfiles=["other.tar"]), "target distfiles"),
            (dict(input_owners=[]), "invalid inventory"),
        ):
            save(self.installed, inst | change)
            draft["packages"][CRWX]["installed_sha256"] = sha(self.installed.read_bytes())
            save(self.args.draft, draft)
            with self.subTest(change=change):
                self.reject(reason)

    def test_renamed_draft_choice_and_approval_are_invalid(self):
        self.add(OTHER)
        draft = self.scan()
        package = draft["packages"][CRWX]
        digest = next(iter(package["candidates"]))
        package["approved"][digest] = package["candidates"][digest]
        save(self.args.draft, draft)
        self.reject("unedited ownership draft")
        package["approved"].clear()
        save(self.args.draft, draft)
        renamed = self.link.with_name("renamed.json")
        self.link.rename(renamed)
        for row in self.rows:
            if row[0] == CRWX:
                row[3] = renamed.name
        self.args.candidates.write_bytes(csv_bytes(self.rows))
        self.reject("stale or edited candidate")

    def test_missing_compile_fields_are_not_inferred(self):
        save(self.effective, dict(LICENSE="GPL-2+"))
        inst = read(self.installed)
        inst["packages"].append(dict(cpv=CRWX, LICENSE="GPL-2+", RESTRICT=""))
        save(self.installed, inst)
        (self.effective.parent / "status").unlink()
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        evidence = read(self.args.out / "evidence.json")
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {CRWX: [CRWX]})
        self.assertEqual(gaps["issues"], [f"{CRWX}: unknown RESTRICT"])
        self.assertNotIn("restrict", evidence["owners"][CRWX])
        self.assertEqual(evidence["packages"][CRWX]["installed_target"]["restrict"], "")
        self.assertEqual(read(self.args.out / "recipes.json")[0]["effective"], {"LICENSE": "GPL-2+"})
        for text in ("no build status", "no captured USE", "no captured A"):
            self.assertIn(text, " ".join(gaps["warnings"]))

    def test_shared_restrictions_and_paths_across_targets(self):
        self.add(CRWX, shared=True)
        other = self.add(SANE, shared=True).parents[1] / "installed.json"
        data = read(other)
        data["packages"][0]["RESTRICT"] = ""
        save(other, data)
        first = read(self.installed)
        for restriction, error in (("test", "conflicting installed RESTRICT"), ("mirror", "blocked")):
            first["packages"][0]["RESTRICT"] = restriction
            save(self.installed, first)
            self.scan()
            self.reject(error)
        del first["packages"][0]["RESTRICT"]
        save(self.installed, first)
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["shared_owners"], [LIB])
        self.assertEqual(gaps["unknown_restrict"], {LIB: [CRWX]})
        self.assertEqual({r[0] for r in gaps["uncovered"][LIB]}, {CRWX, SANE})
        self.assertNotIn("RESTRICT", read(self.args.out / "base-recipes.json")[0]["flags"])
        evidence = read(self.args.out / "evidence.json")
        self.assertNotIn("restrict", evidence["owners"][LIB])
        self.assertEqual(evidence["packages"][SANE]["observations"][LIB]["restrict"], "")

    def test_owner_conflict_and_cross_target(self):
        self.add(CRWX, shared=True)
        inst = read(self.installed)
        inst["input_owners"]["/lib64/libc.so.6"] = CRWX
        save(self.installed, inst)
        self.scan()
        self.reject("conflicting owner")
        self.add(GEANY)
        inst["packages"].append(dict(cpv=GEANY, LICENSE=extract.TARGETS[GEANY]["license"]))
        inst["input_owners"] = {"/usr/lib64/libc.so.6": GEANY}
        save(self.installed, inst)
        self.scan()
        self.reject("cross-target")

    def test_response_files_keep_group_order_and_spelling(self):
        record = read(self.link)
        response = "/usr/lib64/flags.rsp"
        record["response_files"].append(dict(path=response, sha256="d" * 64, size=8))
        record["args"] = ["@" + response, "@./flags.rsp"]
        save(self.link, record)
        inst = read(self.installed)
        inst["input_owners"][response] = LIB
        inst["packages"][0]["RESTRICT"] = ""
        save(self.installed, inst)
        self.scan()
        self.reject("response order")
        record["args"].reverse()  # Only a response file can have specified -o.
        save(self.link, record)
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["uncovered"], {LIB: [[CRWX, self.rows[0][2], "response_files", response]]})
        self.assertEqual(gaps["unknown_restrict"], {})
        self.assertIn("verify response", " ".join(gaps["warnings"]))

    def test_unsafe_or_duplicate_sibling(self):
        self.scan()
        copy = self.link.with_name("copy.json")
        copy.symlink_to(self.link)
        self.reject("unsafe")
        copy.unlink()
        copy.write_bytes(self.link.read_bytes())
        self.reject("duplicate record")


@unittest.skipUnless(CACHE, "set WAVE35PART06_CACHE for pinned public sources")
class Pinned(Batch):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.work = Path(temp.name) / "work"
        with patch("sources.urlopen", side_effect=AssertionError("offline")), \
                patch("subprocess.check_output", side_effect=AssertionError("offline")):
            cls.owners = extract.prepare(Path(CACHE), cls.work)["owners"]
        cls.audit = read(cls.work / "members.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def test_all_four_with_crwx_test_use_and_private_outputs(self):
        self.assertEqual(set(self.owners), {CRWX, GEANY, SANE, VOLUME})
        for cpv in (GEANY, SANE, VOLUME):
            self.add(cpv)
        crwx = self.audit[CRWX]
        use, = (s for s in crwx["uses"] if "test" in s.split())
        flags = dict(read(self.effective), USE=" ".join(reversed(use.split())), RESTRICT="test")
        save(self.effective, flags)
        (self.effective.parent / "archives").write_text((flags["A"] + "\n") * 2)
        raw = read(self.link)
        raw.pop("response_files")
        raw["args"] = ["--output=" + raw["output"], "obj/../main.o"]
        save(self.link, raw)
        self.scan()
        self.cli(0)
        out = self.args.out
        evidence = read(out / "evidence.json")
        gaps = read(out / "gaps.json")
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        self.assertEqual(evidence["extractor_sha256"], binder.EXTRACTOR)
        for name, digest in binder.EXTRACTOR.items():
            self.assertEqual(digest, sha((self.work / name).read_bytes()))
        self.assertTrue(evidence["review_required"] and gaps["review_required"])
        self.assertTrue(gaps["snapshot_checked"])
        self.assertEqual(gaps["unselected_targets"], [])
        self.assertEqual(gaps["issues"], [])
        self.assertEqual(gaps["shared_owners"], [])
        self.assertEqual(read(out / "base-recipes.json"), [])
        self.assertEqual(sum(map(len, gaps["unselected_code"].values())), 85)
        self.assertEqual(sum(len(o["upstream"]) for o in self.owners.values()), 1165)
        self.assertEqual(len(gaps["files"]), 15)
        self.assertEqual(evidence["owners"][CRWX]["restrict"], "test")
        self.assertEqual(read(out / "recipes.json")[0]["effective"]["USE"], flags["USE"])
        for cpv, cid, digest, name, output in self.rows:
            package = evidence["packages"][cpv]
            self.assertEqual(package["archive"]["sha256"], extract.TARGETS[cpv]["sha256"])
            case = package["approved"][digest]
            self.assertEqual((case["case_id"], case["record"], case["output"]), (cid, name, output))
            self.assertEqual(case["input_owners"]["obj/../main.o"], cpv)
            self.assertNotIn("role", case)
            self.assertNotIn("owners_reviewed", case)
            for key, value in self.owners[cpv].items():
                self.assertEqual(evidence["owners"][cpv][key], value)
            for result in (evidence, gaps):
                self.assertIs(result["owners"][cpv]["redistributable"], False)
        for name, digest in gaps["files"].items():
            self.assertEqual(digest, sha((out / "notice-stage" / name).read_bytes()))
        for path in [out, *out.rglob("*")]:
            self.assertEqual(path.stat().st_mode & 0o777, 0o700 if path.is_dir() else 0o600)
        self.cli(2)
        self.assertEqual(gaps, read(out / "gaps.json"))
        self.args.out = self.root / "repeat"
        self.cli(0)
        for path in out.rglob("*"):
            if path.is_file():
                self.assertEqual(path.read_bytes(), (self.args.out / path.relative_to(out)).read_bytes())

    def test_subset_with_missing_compile_restrict_and_unselected_links(self):
        other = self.add(OTHER)
        self.add(CRWX, name="omit")
        self.add(CRWX, name="shared", shared=True)
        flags = read(self.effective)
        del flags["RESTRICT"]
        save(self.effective, flags)
        self.scan()
        self.args.candidates.write_bytes(csv_bytes([r for r in self.rows if r[3] != "omit.json"]))
        other.parents[2].rename(self.root / "not-in-snapshot")
        self.cli(1)
        gaps = read(self.args.out / "gaps.json")
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertEqual(gaps["unselected_targets"], sorted([GEANY, SANE, VOLUME]))
        self.assertEqual(gaps["unknown_restrict"], {CRWX: [CRWX], LIB: [CRWX]})
        self.assertEqual(set(gaps["uncovered"]), {CRWX, LIB})
        self.assertIn(f"{LIB}: missing upstream attribution", gaps["issues"])
        self.assertIn(f"{CRWX}: unknown RESTRICT", gaps["issues"])
        evidence = read(self.args.out / "evidence.json")
        self.assertEqual(set(evidence["owners"]), {CRWX, LIB})
        self.assertEqual(set(evidence["packages"]), {CRWX})
        selected = evidence["packages"][CRWX]["approved"]
        self.assertEqual({c["record"] for c in selected.values()}, {"one.json", "shared.json"})
        self.assertTrue(all(c["input_owners"]["./flags.rsp"] == CRWX for c in selected.values()))

    def test_no_partial_output_on_tampering(self):
        self.scan()
        info = self.owners[CRWX]
        for name in ("owners.json", "members.json", "sources/" + info["upstream"][0]["path"],
                     "sources/" + info["texts"]["GPL-2"]["path"]):
            path = self.work / name
            raw = path.read_bytes()
            try:
                path.write_bytes(raw + b" ")
                with self.subTest(name=name):
                    self.reject("SHA-256")
            finally:
                path.write_bytes(raw)
        self.link.with_name("extra.json").symlink_to(self.link)
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    @unittest.skipUnless(OBJECTS, "set WAVE35PART06_OBJECTS and cache the whole pilot")
    def test_pilot_shared_inputs_and_reviewer_clis(self):
        import validate

        part = Path(CACHE) / extract.PUBLIC / extract.PART
        counts = validate.validate(part, extract.PART_SUM, Path(CACHE) / extract.REV / "sources.parquet",
                                   Path(OBJECTS))
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        rows = validate.table(part, "invocations")
        self.assertEqual({r["cpv"] for r in rows}, {OTHER, "app-admin/genromfs-0.5.7"})
        self.assertTrue(self.owners.keys().isdisjoint(r["cpv"] for r in rows))
        for row in rows:
            row["env"] = parse(row["env"])
            self.assertEqual(review_owners.dataset.case_id(row), row["case_id"])

        # Use only the 18 shared input observations. Leave both pilot targets,
        # their objects and their case identities out of the fixture.
        base = {r["cpv"]: r["flags"] for r in read(part / "base-recipes.json")}
        self.assertEqual(len(base), 4)
        self.assertTrue(all("RESTRICT" not in flags for flags in base.values()))
        inst = dict(read(self.installed), input_owners={},
                    packages=[dict(cpv=c, **flags) for c, flags in base.items()])
        raw = read(self.link)
        shared = {}
        for item in rows[0]["inputs"]:
            if item["owner"] not in base:
                continue
            path = item["path"]
            shared[path] = item["owner"]
            observed = {k: item[k] for k in ("path", "sha256", "size")}
            if item["real_path"]:
                observed["real"] = item["real_path"]
            if not path.startswith("/etc/ld.so.conf"):
                inst["input_owners"][observed.get("real", path)] = item["owner"]
            raw["inputs"].append(observed)
        self.assertEqual(len(shared), 18)
        save(self.link, raw)
        save(self.installed, inst)
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py",
                        "--captures", args.captures, "--cpv", CRWX, "--release-objects", OBJECTS,
                        "--out", args.draft], check=True)
        draft = read(args.draft)
        self.assertTrue(draft["release_matches"])
        self.choose(draft)
        self.cli(1)
        digest = sha(self.link.read_bytes())
        evidence = read(args.out / "evidence.json")
        case = evidence["packages"][CRWX]["approved"][digest]
        self.assertEqual({p: case["input_owners"][p] for p in shared}, shared)
        self.assertNotIn(case["case_id"], {r["case_id"] for r in rows})
        gaps = read(args.out / "gaps.json")
        self.assertEqual(gaps["shared_owners"], sorted(base))
        self.assertEqual(gaps["unknown_restrict"], {c: [CRWX] for c in base})
        self.assertEqual(sum("verify generator" in w for w in gaps["warnings"]), 2)
        for path, owner in shared.items():
            self.assertIn([CRWX, digest, "inputs", path], gaps["uncovered"][owner])

        proc = subprocess.run([sys.executable, "-B", DEBUG / "review_notices.py",
                               "--captures", args.captures, "--sources", self.work / "sources",
                               "--recipes", args.out / "recipes.json",
                               "--base-recipes", args.out / "base-recipes.json",
                               "--evidence", args.out / "evidence.json",
                               "--out", self.root / "repeat"], capture_output=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        repeated = parse(proc.stdout)
        for key in ("issues", "uncovered", "files", "owners", "review_required"):
            self.assertEqual(repeated[key], gaps[key])


if __name__ == "__main__":
    unittest.main()
