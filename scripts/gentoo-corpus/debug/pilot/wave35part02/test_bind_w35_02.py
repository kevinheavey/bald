"""Offline fixture and pinned-source checks for the wave 35 part 02 binder."""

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
from pilot.wave35part02 import bind_captures as binder, extract
import review_owners
from review_owners import parse, sha

GNOME = "app-dicts/gnome-dictionary-40.0-r1"
PANGO = "dev-cpp/pangomm-2.56.2"
DFARC = "games-util/dfarc-3.14-r2"
GOGGLES = "media-sound/gogglesmm-1.2.5-r1"
XOSCOPE = "sci-electronics/xoscope-2.3"
SHARED = "sys-libs/glibc-2.43-r7"
OTHER = "test/other-1"


def save(path, value):
    path.write_bytes((json.dumps(value, sort_keys=True) + "\n").encode())


def read(path):
    return parse(path.read_bytes())


def item(path, content, **fields):
    return dict(path=path, size=len(content), sha256=sha(content), **fields)


class Batch(unittest.TestCase):
    """Synthetic raw ld-capture.py and collect.py records, never approvals."""

    def setUp(self):
        self.root = root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", work=root / "extracted",
                                       out=root / "bound")
        self.link = self.add(GNOME)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="one", shared=False):
        root = self.args.captures / cpv.replace("/", "__")
        folder = root / "records/links-bfd"
        folder.mkdir(parents=True, exist_ok=True)
        if not (root / "effective.json").exists():
            spec = extract.TARGETS.get(cpv, dict(license="MIT", uses=[""], file="other.tar"))
            archive = Path(spec["file"]).name
            save(root / "effective.json", dict(
                LICENSE=spec["license"], RESTRICT="", A=archive, USE=spec["uses"][0],
                CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe", CHOST="x86_64-pc-linux-gnu",
            ))
            save(folder.parent / "installed.json", dict(
                target=cpv, packages=[dict(cpv=SHARED, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so.6": SHARED}, target_elf=[], target_distfiles=[],
            ))
            (root / "status").write_bytes(b"0\n")
            (root / "archives").write_text(archive + "\n")
        category, pf = cpv.split("/")
        output = "bin/" + name + ",out"
        inputs = [item("./main.o", b"object")]
        if shared:
            inputs.append(item("/lib64/libc.so.6", b"library", real="/usr/lib64/libc.so.6"))
        link = folder / (name + ".json")
        save(link, dict(
            argv0="ld.bfd", cwd=f"/var/tmp/portage/{cpv}/work/build",
            args=["-o", output, "./main.o", "@./flags.rsp"], mode="bfd", flavor="bfd",
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile"),
            inputs=inputs, response_files=[item("./flags.rsp", b"-lc")], depfile=True, exit=0,
            output=output, output_kind="dyn", output_size=8, output_sha256=sha(b"test elf"),
        ))
        return link

    def csv(self, rows, header=("cpv", "case_id", "capture_sha256", "record", "output")):
        with self.args.candidates.open("w", encoding="utf-8", newline="") as stream:
            csv.writer(stream).writerows([header, *rows])

    def scan(self, *targets):
        draft, inventory = review_owners.scan(self.args.captures, targets or [GNOME])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.rows = [[target, row["case_id"], digest, row["record"], row["output"]]
                     for target, package in draft["packages"].items()
                     for digest, row in package["candidates"].items()]
        self.csv(self.rows)
        return draft

    def reject(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            binder.stage(self.args)
        self.assertFalse(os.path.lexists(self.args.out))

    def cli(self, status):
        command = [sys.executable, "-B", binder.__file__]
        for name, path in vars(self.args).items():
            command.extend(["--" + name, path])
        proc = subprocess.run(command, text=True, capture_output=True, umask=0)
        self.assertEqual(proc.returncode, status, proc.stderr)
        self.assertFalse(proc.stdout)
        self.assertNotIn("Traceback", proc.stderr)
        if status == 1:
            self.assertIn("gaps.json", proc.stderr)


class Fixtures(Batch):
    def setUp(self):
        super().setUp()
        # Only the small unit tests substitute local extractor pins. Pinned
        # below runs extract.prepare and the CLI without changing any pins.
        work = self.args.work
        folder = work / "sources"
        folder.mkdir(parents=True)
        owners, members = {}, {}

        def ref(name):
            data = name.encode()
            (folder / name).write_bytes(data)
            return dict(path=name, sha256=sha(data))

        for cpv, spec in extract.TARGETS.items():
            texts = {t.rstrip("+"): ref(t.rstrip("+")) for t in spec["license"].split()}
            owners[cpv] = dict(license=spec["license"], texts=texts, upstream=[ref(cpv.split("/")[1])])
            members[cpv] = dict(archive=spec["file"], size=spec["size"], sha256=spec["sha256"],
                                uses=spec["uses"], tree={"gentoo/eclass/meson.eclass": "x"},
                                unselected=["unmarked.c"])
        save(work / "owners.json", dict(owners=owners, packages={}))
        save(work / "members.json", members)
        pins = {name: sha((work / name).read_bytes()) for name in binder.EXTRACTOR}
        self.enterContext(patch.dict(binder.EXTRACTOR, pins))

    def test_exact_selection(self):
        self.scan()
        row, = self.rows
        self.assertEqual(row[-1], "bin/one,out")
        for header, rows in [
            (binder.HEADER[::-1], [row]), (binder.HEADER, []), (binder.HEADER, [row[:-1]]),
            (binder.HEADER, [row + ["extra"]]), (binder.HEADER, [row, row]),
            (binder.HEADER, [[GNOME[:-1] + "2", *row[1:]]]),
        ]:
            with self.subTest(rows=rows):
                self.csv(rows, header)
                self.reject("expected|incomplete|duplicate|no wave35part02")
        for col, value in [
            (0, "app-dicts/gnome-dictionary"), (1, "A" * 24), (1, "0" * 24),
            (2, "e" * 63), (2, "0" * 64), (3, "../one.json"), (3, "sub\\one.json"),
            (3, "/one.json"), (4, "one,out"), (4, row[-1] + " "),
        ]:
            changed = row.copy()
            changed[col] = value
            with self.subTest(col=col, value=value):
                self.csv([changed])
                self.reject("invalid|mismatch")
        self.link.rename(self.link.with_name("two.json"))
        self.csv([[*row[:3], "two.json", row[4]]])
        self.reject("edited candidate")

    def test_case_id_does_not_identify_raw_bytes(self):
        save(self.link.with_name("two.json"), dict(read(self.link), seconds=0.5))
        self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        self.reject("duplicate selection")
        self.csv([second])
        self.assertEqual(binder.stage(self.args), 0)
        cases = read(self.args.out / "evidence.json")["packages"][GNOME]["approved"]
        self.assertEqual(list(cases), [second[2]])
        self.assertEqual(cases[second[2]]["record"], "two.json")

    def test_raw_bytes_and_snapshot(self):
        draft = self.scan()
        for path in (self.effective, self.installed, self.link):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(path=path):
                self.reject("SHA-256 mismatch")
            path.write_bytes(raw)
        save(self.args.draft, dict(draft, snapshot="0" * 64))
        self.reject("stale ownership snapshot")
        self.args.draft.write_bytes(b'{"owners": {},' + self.args.draft.read_bytes()[1:])
        self.reject("duplicate key")
        save(self.args.draft, draft)
        self.link.write_bytes(b'{"exit": 1,' + self.link.read_bytes()[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        self.reject("duplicate key")

    def test_mixed_batch_checks_selected_observations(self):
        self.add(GNOME, "two")
        self.add(GNOME, "omitted")
        other = self.add(OTHER)
        draft = self.scan(GNOME, OTHER)
        other.parents[2].rename(self.root / "outside")
        self.csv([row for row in self.rows if row[3] != "omitted.json"])
        digest = sha(self.link.read_bytes())
        for field, changes in [
            ("candidate", dict(role="shipped")), ("candidate", dict(owners_reviewed=True)),
            ("candidate", dict(input_owners={"./main.o": SHARED, "./flags.rsp": GNOME})),
            ("candidate", dict(inputs={"./main.o": sha(b"object")})), ("candidate", dict(evidence={})),
            ("package", dict(approved={digest: {}})), ("owner", dict(redistributable=True)),
            ("owner", dict(missing_restrict={GNOME: ""})), ("owner", dict(observations={GNOME: {}})),
        ]:
            edited = deepcopy(draft)
            package = edited["packages"][GNOME]
            rows = dict(package=package, candidate=package["candidates"][digest],
                        owner=edited["owners"][GNOME])
            rows[field].update(changes)
            save(self.args.draft, edited)
            with self.subTest(field=field, changes=changes):
                self.reject("edited|unreviewed|inconsistent")
        save(self.args.draft, draft)
        self.assertEqual(binder.stage(self.args), 0)
        gaps = read(self.args.out / "gaps.json")
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertIn("Global snapshot", " ".join(gaps["warnings"]))
        self.assertEqual(set(gaps["unselected_targets"]), extract.TARGETS.keys() - {GNOME})
        packages = read(self.args.out / "evidence.json")["packages"]
        self.assertEqual(list(packages), [GNOME])
        self.assertEqual({c["record"] for c in packages[GNOME]["approved"].values()},
                         {"one.json", "two.json"})

    def test_probes_and_invalid_links_despite_fresh_hashes(self):
        raw = read(self.link)
        local = raw["inputs"][0]
        for changes, reason in [
            (dict(cpv=PANGO), "identity"), (dict(cwd=f"/var/tmp/portage/{GNOME}0/work"), "cwd"),
            (dict(env={"PF": "wrong-1"}), "CPV"), (dict(env={"CPV": OTHER}), "identity"),
            (dict(env={"EBUILD_PHASE": "configure"}), "probe"), (dict(role="configure-probe"), "probe"),
            (dict(output="conftest", args=["-o", "conftest", "@./flags.rsp"]), "probe"),
            (dict(cwd=raw["cwd"] + "/meson-private", output="/tmp/out",
                  args=["-o", "/tmp/out", "@./flags.rsp"]), "probe"),
            (dict(output="/dev/./null", args=["-o", "/dev/./null", "@./flags.rsp"]), "probe"),
            (dict(exit=1), "failed"), (dict(output_kind="rel"), "relocatable"),
            (dict(mode="lld"), "GNU"), (dict(argv0="ld.lld"), "GNU"),
            (dict(depfile=False), "incomplete"), (dict(output_size=True), "output size"),
            (dict(case_id="0" * 24), "identity"), (dict(record="other.json"), "identity"),
            (dict(response_files=[]), "response"), (dict(args=["-owrong", "@./flags.rsp"]), "output"),
            (dict(args=["-owrong"], response_files=[]), "output"),
            (dict(inputs=[local, local]), "duplicate"),
            (dict(inputs=[dict(local, owner=SHARED)]), "owner"),
            (dict(inputs=[dict(local, path="/unowned")]), "owner"),
            (dict(inputs=[dict(local, size=False)]), "invalid"),
            (dict(inputs=[dict(local, path=raw["output"])]), "conflicting"),
            (dict(inputs=[local, item("main.o", b"different")]), "conflicting"),
            (dict(response_files=[dict(raw["response_files"][0], owner=SHARED)]), "owner"),
            (dict(input_owners={"./main.o": GNOME}), "owner"),
        ]:
            with self.subTest(changes=changes):
                save(self.link, raw | changes)
                self.scan()
                if not self.rows:
                    # Even selecting a record excluded by review_owners must
                    # fail on the record itself, independently of the draft.
                    self.csv([[GNOME, "a" * 24, sha(self.link.read_bytes()), "one.json",
                               changes.get("output", raw["output"])]])
                self.reject(reason)

    def test_build_and_source_mismatch(self):
        self.scan()
        for name in ("status", "archives"):
            path = self.effective.with_name(name)
            raw = path.read_bytes()
            path.write_bytes(b"1\n")
            self.reject("failed build|archives mismatch")
            path.write_bytes(raw)
        flags = read(self.effective)
        for change, reason in [
            (dict(PF="other"), "identity"), (dict(LICENSE="GPL-2+"), "LICENSE"),
            (dict(A="elsewhere.tar.gz"), "source A"), (dict(USE="amd64"), "source USE"),
            (dict(USE=flags["USE"] + " amd64"), "source USE"),
            (dict(CFLAGS="-O0 -g -O2"), "debug CFLAGS"),
            (dict(CXXFLAGS="-O0 -g -pipe -g0"), "debug CXXFLAGS"),
            (dict(RESTRICT=None), "invalid RESTRICT"), (dict(RESTRICT=" "), "invalid RESTRICT"),
            *[(dict(RESTRICT=f"test? ( {token} )"), "blocked") for token in ("fetch", "mirror", "bindist")],
        ]:
            save(self.effective, flags | change)
            self.scan()
            with self.subTest(change=change):
                self.reject(reason)
        save(self.effective, flags)
        installed = read(self.installed)
        for values in (dict(LICENSE="MIT"), dict(RESTRICT="test"), dict(RESTRICT="fetch")):
            row = dict(cpv=GNOME, LICENSE=flags["LICENSE"], RESTRICT="") | values
            save(self.installed, dict(installed, packages=[row]))
            self.scan()
            self.reject("conflicting")
        # An updated metadata digest cannot override an incorrect target.
        save(self.installed, dict(installed, target=PANGO))
        draft = read(self.args.draft)
        draft["packages"][GNOME]["installed_sha256"] = sha(self.installed.read_bytes())
        save(self.args.draft, draft)
        self.reject("installed target")

    def test_repeated_compile_observations(self):
        self.scan()
        path = self.effective.with_name("archives")
        line = path.read_bytes()
        for other in (b"\n", b"unrelated.tar\n", line.strip() + b" " + line):
            path.write_bytes(line + other)
            with self.subTest(other=other):
                self.reject("compile archives mismatch")
        path.write_bytes(line * 2)
        self.assertEqual(binder.stage(self.args), 0)

    def test_missing_compile_evidence_is_never_inferred(self):
        flags = read(self.effective)
        save(self.effective, dict(LICENSE=flags["LICENSE"], INHERITED="unexpected"))
        self.effective.with_name("status").unlink()
        inst = read(self.installed)
        inst["packages"].append(dict(cpv=GNOME, **flags))
        save(self.installed, inst)
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        out = self.args.out
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {GNOME: [GNOME]})
        self.assertEqual(gaps["issues"], [f"{GNOME}: unknown RESTRICT"])
        self.assertEqual({r[2] for r in gaps["uncovered"][GNOME]}, {"inputs", "response_files"})
        self.assertNotIn("restrict", read(out / "evidence.json")["owners"][GNOME])
        self.assertEqual(read(out / "recipes.json")[0]["effective"], {"LICENSE": flags["LICENSE"]})
        for warning in ("no build status", "no captured A", "no captured USE", "unexpected"):
            self.assertIn(warning, " ".join(gaps["warnings"]))

    def test_shared_restrictions_per_installation(self):
        self.add(GNOME, shared=True)
        second = self.add(PANGO, shared=True).parents[1] / "installed.json"
        for path, value in [(second, ""), (self.installed, "test")]:
            inst = read(path)
            inst["packages"][0]["RESTRICT"] = value
            save(path, inst)
        self.scan(GNOME, PANGO)
        self.reject("conflicting installed RESTRICT")
        inst["packages"][0]["RESTRICT"] = "bindist"
        save(self.installed, inst)
        self.scan(GNOME, PANGO)
        self.reject("blocked")
        del inst["packages"][0]["RESTRICT"]
        save(self.installed, inst)
        self.scan(GNOME, PANGO)
        self.assertEqual(binder.stage(self.args), 1)
        out = self.args.out
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["shared_owners"], [SHARED])
        self.assertEqual(gaps["unknown_restrict"], {SHARED: [GNOME]})
        self.assertEqual({row[0] for row in gaps["uncovered"][SHARED]}, {GNOME, PANGO})
        self.assertIn(f"{SHARED}: missing upstream attribution", gaps["issues"])
        self.assertIn(f"{SHARED}: unknown RESTRICT", gaps["issues"])
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        evidence = read(out / "evidence.json")
        self.assertNotIn("restrict", evidence["owners"][SHARED])
        self.assertEqual(evidence["packages"][PANGO]["observations"][SHARED]["restrict"], "")
        self.assertIsNone(evidence["packages"][GNOME]["observations"][SHARED]["restrict"])

    def test_shared_response_and_conflicting_alias(self):
        inst, raw = read(self.installed), read(self.link)
        path = "/etc/example.args"
        inst["input_owners"][path] = SHARED
        inst["packages"][0]["RESTRICT"] = ""
        raw["args"] = ["@" + path]
        raw["response_files"][0]["path"] = path
        save(self.link, raw)
        save(self.installed, inst)
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {})
        self.assertEqual(gaps["uncovered"][SHARED], [[GNOME, self.rows[0][2], "response_files", path]])
        self.assertIn("response file expansion", " ".join(gaps["warnings"]))
        self.args.out = self.root / "conflict"
        self.add(GNOME, shared=True)
        inst["input_owners"]["/lib64/libc.so.6"] = GNOME
        save(self.installed, inst)
        self.scan()
        self.reject("conflicting owner")

    def test_unsafe_files_and_duplicate_sibling(self):
        self.scan()
        sibling = self.link.with_name("copy.json")
        sibling.symlink_to(self.link)
        self.reject("unsafe")
        sibling.unlink()
        sibling.write_bytes(self.link.read_bytes())
        self.reject("duplicate record")
        sibling.unlink()
        for path in (self.link, self.installed, self.effective, self.args.work / "owners.json",
                     self.args.work / "sources/GPL-2", self.args.draft, self.args.candidates):
            original = path.rename(path.with_suffix(".original"))
            path.symlink_to(original)
            with self.subTest(path=path):
                self.reject("unsafe")
            path.unlink()
            original.rename(path)
        self.args.out.symlink_to(self.root / "absent")
        with self.assertRaisesRegex(ValueError, "must be new"):
            binder.stage(self.args)
        self.assertTrue(self.args.out.is_symlink())


@unittest.skipUnless(os.getenv("WAVE35PART02_CACHE"), "set WAVE35PART02_CACHE for pinned sources")
class Pinned(Batch):
    @classmethod
    def setUpClass(cls):
        cls.cache = Path(os.environ["WAVE35PART02_CACHE"])
        cls.work = Path(cls.enterClassContext(tempfile.TemporaryDirectory())) / "extracted"
        with patch("sources.urlopen", side_effect=AssertionError("network")), \
             patch("subprocess.check_output", side_effect=AssertionError("curl")):
            cls.owners = extract.prepare(cls.cache, cls.work)["owners"]
        cls.members = read(cls.work / "members.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def test_all_five_targets_and_all_eight_configurations(self):
        raw = read(self.link)
        raw.pop("response_files")
        raw["args"] = ["--output=" + raw["output"], "./main.o"]
        save(self.link, raw)
        paths = {GNOME: self.link}
        for cpv in (PANGO, DFARC, GOGGLES, XOSCOPE):
            paths[cpv] = self.add(cpv)
        probe = self.add(GNOME, "probe")
        save(probe, dict(read(probe), output="conftest", args=["-o", "conftest", "@./flags.rsp"]))
        draft = self.scan(*paths)
        self.assertEqual(len(self.rows), 5)
        self.assertIn("probe.json", draft["packages"][GNOME]["excluded"])
        self.cli(0)
        out = self.args.out
        for path in [out, *out.rglob("*")]:
            self.assertEqual(path.stat().st_mode & 0o777, 0o700 if path.is_dir() else 0o600)
        evidence = read(out / "evidence.json")
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["issues"], [])
        self.assertEqual(gaps["unknown_restrict"], {})
        self.assertEqual(len(gaps["files"]), 21)
        self.assertEqual(sum(map(len, gaps["unselected_code"].values())), 125)
        self.assertEqual(sum(len(o["upstream"]) for o in self.owners.values()), 1900)
        self.assertTrue(gaps["review_required"] and evidence["review_required"] and gaps["snapshot_checked"])
        self.assertEqual((evidence["source_revision"], evidence["public_revision"], evidence["part"]),
                         (extract.REV, extract.PUBLIC, extract.PART))
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        self.assertEqual(evidence["extractor_sha256"],
                         {n: sha((self.work / n).read_bytes()) for n in ("owners.json", "members.json")})
        self.assertEqual(evidence["packages"].keys(), paths.keys())
        notices = out / "notice-stage/notices"
        for cpv, cid, digest, name, output in self.rows:
            owner = evidence["owners"][cpv]
            self.assertIs(owner["redistributable"], False)
            self.assertIs(gaps["owners"][cpv]["redistributable"], False)
            self.assertEqual(owner, dict(self.owners[cpv], restrict="", redistributable=False))
            self.assertEqual(gaps["unselected_code"][cpv], self.members[cpv]["unselected"])
            package = evidence["packages"][cpv]
            spec = extract.TARGETS[cpv]
            self.assertEqual(package["archives"], {spec["file"]: {"sha256": spec["sha256"],
                                                                  "size": spec["size"]}})
            self.assertEqual(digest, sha(paths[cpv].read_bytes()))
            case = package["approved"][digest]
            self.assertEqual((case["case_id"], case["record"], case["output"]), (cid, name, output))
            self.assertTrue({"role", "owners_reviewed"}.isdisjoint(case))
            self.assertEqual(case["input_owners"]["./main.o"], cpv)
            self.assertEqual(case["response_files"], [] if cpv == GNOME else ["./flags.rsp"])
            self.assertEqual(case["inputs"], draft["packages"][cpv]["candidates"][digest]["inputs"])
            parts = [cpv.encode(), owner["license"].encode()]
            for ref in owner["upstream"]:
                path = self.work / "sources" / ref["path"]
                parts.extend([path.name.encode(), path.read_bytes()])
            self.assertEqual((notices / (cpv.replace("/", "__") + ".txt")).read_bytes(),
                             b"\n\n".join(parts))
            for token, ref in owner["texts"].items():
                self.assertEqual(sha((notices / (token + ".txt")).read_bytes()), ref["sha256"])
            for note in owner["exceptions"]:
                self.assertIn(note, " ".join(gaps["warnings"]))
        for name, digest in gaps["files"].items():
            self.assertEqual(sha((out / "notice-stage" / name).read_bytes()), digest)
        self.cli(2)
        self.assertEqual(gaps, read(out / "gaps.json"))

        variants = {}
        for cpv in (GNOME, PANGO, GOGGLES):
            path = paths[cpv].parents[2] / "effective.json"
            variants[cpv] = " ".join(reversed(self.members[cpv]["uses"][1].split()))
            save(path, dict(read(path), USE=variants[cpv]))
        self.scan(*variants)
        self.args.out = self.root / "other-configurations"
        self.cli(0)
        self.assertEqual({r["cpv"]: r["effective"]["USE"] for r in read(self.args.out / "recipes.json")},
                         variants)

    def test_changed_extraction_or_notice_bytes(self):
        self.scan()
        copy = self.args.work = self.root / "copy"
        shutil.copytree(self.work, copy)
        owner = self.owners[GNOME]
        for name in [*binder.EXTRACTOR, "sources/" + owner["upstream"][0]["path"],
                     "sources/" + owner["texts"]["GPL-2"]["path"]]:
            path = copy / name
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(name=name):
                self.reject("SHA-256 mismatch")
                self.assertFalse(any(p.name.startswith("tmp") for p in self.root.iterdir()))
            path.write_bytes(original)
        self.link.write_bytes(self.link.read_bytes() + b" ")
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    @unittest.skipUnless(os.getenv("WAVE35PART02_PUBLIC"), "set WAVE35PART02_PUBLIC for the pilot")
    def test_pilot_and_both_reviewers(self):
        import validate

        public = Path(os.environ["WAVE35PART02_PUBLIC"])
        part, objects = public / "part-01", public / "objects.parquet"
        result = validate.validate(part, extract.PART_SUM, self.cache / extract.REV / "sources.parquet",
                                   objects)
        self.assertEqual(result, dict(packages=2, cases=2, objects=20, direct=2))
        links = validate.table(part, "invocations")
        self.assertEqual({r["cpv"] for r in links}, {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        for row in links:
            self.assertNotIn(row["cpv"], self.owners)
            row["env"] = parse(row["env"])
            self.assertEqual(review_owners.dataset.case_id(row), row["case_id"])
        for token in ("FDL-1.3", "GPL-2", "GPL-3", "LGPL-2.1", "LGPL-3"):
            path = self.work / "sources/wave35part02/gentoo/licenses" / token
            self.assertEqual(path.read_bytes(), (part / "notices" / (token + ".txt")).read_bytes())

        # Use only public shared-file metadata and flags alongside the synthetic
        # target. Neither public case nor its target object belongs to this part.
        base = read(part / "base-recipes.json")
        installed = [dict(cpv=r["cpv"], **r["flags"]) for r in base]
        shared = {r["cpv"] for r in installed}
        self.assertEqual(len(shared), 4)
        self.assertTrue(all("RESTRICT" not in r for r in installed))
        raw, claims, expected = read(self.link), {}, {}
        for entry in links[0]["inputs"]:
            if entry["owner"] in shared:
                path = entry["path"]
                expected[path] = entry["owner"]
                observed = {k: entry[k] for k in ("path", "sha256", "size")}
                if entry["real_path"]:
                    observed["real"] = entry["real_path"]
                if not path.startswith("/etc/"):
                    claims[observed.get("real", path)] = entry["owner"]
                raw["inputs"].append(observed)
        save(self.link, raw)
        save(self.installed, dict(target=GNOME, packages=installed, input_owners=claims))
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py",
                        "--captures", args.captures, "--cpv", GNOME,
                        "--release-objects", objects, "--out", args.draft], check=True)
        draft = read(args.draft)
        (digest, case), = draft["packages"][GNOME]["candidates"].items()
        self.assertEqual(digest, sha(self.link.read_bytes()))
        self.csv([[GNOME, case["case_id"], digest, case["record"], case["output"]]])
        self.cli(1)
        gaps = read(args.out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {owner: [GNOME] for owner in shared})
        self.assertEqual(gaps["shared_owners"], sorted(shared))
        self.assertEqual(len(expected), 18)
        self.assertEqual({p: owner for owner, rows in gaps["uncovered"].items()
                          for cpv, h, group, p in rows if (cpv, h, group) == (GNOME, digest, "inputs")},
                         expected)
        self.assertEqual(sum("verify generator" in w for w in gaps["warnings"]), 2)
        proc = subprocess.run([
            sys.executable, "-B", DEBUG / "review_notices.py", "--captures", args.captures,
            "--recipes", args.out / "recipes.json", "--base-recipes", args.out / "base-recipes.json",
            "--sources", self.work / "sources", "--evidence", args.out / "evidence.json",
            "--out", self.root / "repeat",
        ], capture_output=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        repeat = parse(proc.stdout)
        self.assertTrue(set(repeat.pop("warnings")) <= set(gaps["warnings"]))
        for key, value in repeat.items():
            self.assertEqual(gaps[key], value)


if __name__ == "__main__":
    unittest.main()
