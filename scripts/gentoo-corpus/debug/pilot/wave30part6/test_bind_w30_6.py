"""Offline controls and pinned public integrations for the part 6 notice binder."""

import argparse
from copy import deepcopy
import csv
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

import bind_captures as bind
import extract_wave30part6 as wave
from bind_captures import parse, review_owners, sha

TARGET = "app-admin/sud-1.3-r3"
SECOND = "dev-lang/yasm-1.3.0-r2"
OTHER = "app-admin/fetchlog-1.6"
SHARED = "sys-libs/glibc-2.43-r7"
CACHE = os.getenv("WAVE30PART6_CACHE")
PUBLIC = os.getenv("BIND_W30_6_PUBLIC")
HEADER = ["cpv", "case_id", "capture_sha256", "record", "output"]


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True) + "\n")


def read(path):
    return parse(path.read_bytes())


def csv_bytes(rows, header=HEADER):
    stream = io.StringIO(newline="")
    csv.writer(stream).writerows([header, *rows])
    return stream.getvalue().encode()


def row(cpv, link):
    raw = link.read_bytes()
    record = parse(raw)
    return [cpv, review_owners.dataset.case_id(record), sha(raw), link.name, record["output"]]


class Fixtures(unittest.TestCase):
    """Test-only links in the layout produced by capture.sh and collect.py."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name)
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", out=root / "bound")
        self.link = self.add(TARGET, shared=True)
        self.package = self.link.parents[2]
        self.installed = self.package / "records/installed.json"
        self.effective = self.package / "effective.json"

    def add(self, cpv, name="one", shared=False):
        directory = self.args.captures / cpv.replace("/", "__")
        links = directory / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (directory / "effective.json").exists():
            target = wave.TARGETS.get(cpv, {"file": "fetchlog-1.6.tar.gz", "license": "GPL-2+"})
            archive = Path(target["file"]).name
            (directory / "status").write_text("0\n")
            (directory / "archives").write_text(archive + "\n")
            use = " ".join(reversed(bind.configurations(cpv)[-1]))
            save(directory / "effective.json", dict(
                LICENSE=target["license"], RESTRICT="", A=archive, USE=use, CFLAGS="-O0 -g -pipe"
            ))
            save(directory / "records/installed.json", dict(
                target=cpv, packages=[dict(cpv=SHARED, LICENSE="LGPL-2.1+")],
                target_distfiles=[archive],
                input_owners={"/usr/lib64/libc.so": SHARED}, target_elf=[dict(output_build_id="abc")],
            ))
        inputs = [dict(path="./local.o", sha256="1" * 64, size=4)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so", real="/usr/lib64/libc.so",
                               sha256="2" * 64, size=5))
        output = "bin/" + name + ",out"
        path = links / (name + ".json")
        save(path, dict(
            argv0="ld", args=["-o", output, "@./args"], cwd=f"/var/tmp/portage/{cpv}/work",
            env=dict(CATEGORY=cpv.split("/")[0], PF=cpv.split("/")[1], EBUILD_PHASE="compile"),
            flavor="bfd", mode="bfd", exit=0, depfile=True, inputs=inputs,
            response_files=[dict(path="./args", sha256="3" * 64, size=6)],
            output=output, output_build_id="abc", output_kind="dyn", output_size=10,
            output_sha256="4" * 64, stderr="not for the notice report",
        ))
        return path

    def scan(self, *targets):
        draft, inventory = review_owners.scan(self.args.captures, targets or [TARGET])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        return draft


class Controls(Fixtures):
    def verify(self, draft=None, rows=None):
        # Exercise the private join in isolation, without needing an archive cache.
        source = dict(source_revision=wave.pilot.SOURCE, public_revision=wave.PUBLIC, part=wave.PART,
                      archives={c: {"path": t["file"]} for c, t in wave.TARGETS.items()},
                      owners={c: {"license": t["license"]} for c, t in wave.TARGETS.items()})
        data = csv_bytes(rows or [row(TARGET, self.link)])
        selected, _ = bind.selection(data, wave.TARGETS)
        return bind.bind(self.args.captures, draft or self.scan(), selected, source)

    def test_csv(self):
        first = row(TARGET, self.link)
        self.assertEqual(bind.selection(csv_bytes([first]), wave.TARGETS),
                         ({TARGET: {self.link.name: (first[1], first[2], "bin/one,out")}}, 0))
        for bad in [csv_bytes([], HEADER[::-1]), csv_bytes([]), csv_bytes([first[:-1]]),
                    csv_bytes([first + ["extra"]]), csv_bytes([first, first]),
                    csv_bytes([["app-admin/sud-1.3-r4", *first[1:]]]),
                    csv_bytes([]) + b'"unfinished', csv_bytes([first]) + b"\xff"]:
            with self.subTest(bad=bad), self.assertRaises((ValueError, csv.Error)):
                bind.selection(bad, wave.TARGETS)
        for i, value in [(0, "../bad-1"), (1, "A" * 24), (1, "1" * 25), (2, "0" * 63),
                         (3, "../one.json"), (3, "/one.json"), (3, "sub\\one.json"),
                         (3, "one"), (4, ""), (4, "a\0b")]:
            changed = first.copy()
            changed[i] = value
            with self.subTest(value=value), self.assertRaises(ValueError):
                bind.selection(csv_bytes([changed]), wave.TARGETS)

    def test_all_five_columns_and_three_raw_hashes(self):
        draft = self.scan()
        first = row(TARGET, self.link)
        for idx, value in enumerate([SECOND, "f" * 24, "b" * 64, "other.json", "one,out"]):
            changed = first.copy()
            changed[idx] = value
            with self.subTest(column=idx), self.assertRaises((ValueError, OSError, KeyError)):
                self.verify(draft, [changed])
        for path in (self.link, self.installed, self.effective):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.verify(draft, [first])
            path.write_bytes(raw)
        self.link.rename(self.link.with_name("other.json"))
        first[3] = "other.json"
        with self.assertRaisesRegex(ValueError, "edited candidate"):
            self.verify(draft, [first])

    def test_duplicate_case_id_with_distinct_bytes(self):
        copy = self.link.with_name("again.json")
        save(copy, dict(read(self.link), seconds=0.2))
        first, second = row(TARGET, self.link), row(TARGET, copy)
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        with self.assertRaisesRegex(ValueError, "duplicate selection"):
            self.verify(rows=[first, second])
        evidence, *_ = self.verify(rows=[second])
        self.assertEqual(list(evidence["packages"][TARGET]["approved"]), [second[2]])

    def test_edited_mixed_draft(self):
        other = self.add(OTHER)
        draft = self.scan(TARGET, OTHER)
        other.parents[2].rename(self.root / "unavailable")
        self.verify(draft)
        for field in ("case_id", "output", "cwd", "record", "inputs", "input_owners",
                      "evidence", "suggested_role", "owners_reviewed", "role"):
            edited = deepcopy(draft)
            candidate, = edited["packages"][TARGET]["candidates"].values()
            candidate[field] = "edited"
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "candidate"):
                self.verify(edited)
        for owner in (TARGET, SHARED):
            for key in ("notices_reviewed", "restrictions_reviewed", "redistributable",
                        "notices", "license", "missing_restrict"):
                edited = deepcopy(draft)
                edited["owners"][owner][key] = True
                with self.subTest(key=key), self.assertRaises(ValueError):
                    self.verify(edited)
            edited = deepcopy(draft)
            edited["owners"][owner]["observations"][TARGET]["restrict"] = "test"
            with self.assertRaisesRegex(ValueError, "inconsistent terms"):
                self.verify(edited)
        draft["packages"][TARGET]["approved"] = {"stale": {}}
        with self.assertRaisesRegex(ValueError, "original ownership draft"):
            self.verify(draft)

    def test_probe_or_nonfinal_even_with_matching_build_id(self):
        record = read(self.link)
        for output in ["conftest3", "cmTC_F00D", "a.out", "/dev/null", "/dev/./null",
                       "CMakeFiles/junk/../CMakeScratch/demo",
                       "meson-private/tmp123/output.exe", "CMakeFiles/CMakeScratch/x"]:
            save(self.link, dict(record, output=output, args=["-o", output, "@./args"]))
            with self.subTest(output=output), self.assertRaisesRegex(ValueError, "probe"):
                self.verify()
        for changes in [dict(exit=1), dict(exit=False), dict(output_kind="rel"), dict(depfile=False),
                        dict(mode="lld"), dict(flavor="lld"), dict(output_error="missing"),
                        dict(env={"EBUILD_PHASE": "configure"}), dict(role="configure-probe"),
                        dict(output_sha256="a" * 63), dict(output_size=True)]:
            save(self.link, record | changes)
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()

    def test_bad_link_even_with_fresh_draft(self):
        r = read(self.link)
        args, = r["response_files"]
        for changes in [
            dict(cpv=SECOND), dict(cp="app-admin/other"), dict(case_id="f" * 24),
            dict(cwd=f"/var/tmp/portage/{TARGET}0/work"), dict(env={"PF": "sud-1.3"}),
            dict(env={"CATEGORY": "other"}), dict(env={"GNUTARGET": False}),
            dict(argv0=None), dict(args="ld"), dict(response_files=[]),
            dict(args=["-o", "wrong", "@./args"]), dict(args=["--output=wrong"], response_files=[]),
            dict(response_files=[dict(args, owner=SHARED)]), dict(response_files=[dict(args, size=True)]),
            dict(inputs=2 * r["inputs"]), dict(inputs=[dict(args, path="/tmp/unknown")]),
            dict(inputs=[dict(args, path="local.o", size=9)]), dict(input_owners={}),
            dict(inputs=[dict(args, path="x\0y")]), dict(inputs=[r["inputs"][1]]),
        ]:
            save(self.link, r | changes)
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()

    def test_conflicting_or_absent_installed_owner(self):
        inst = read(self.installed)
        for patch in [dict(packages=[]), dict(input_owners={}),
                      dict(input_owners={**inst["input_owners"], "/lib64/libc.so": TARGET})]:
            save(self.installed, inst | patch)
            with self.subTest(patch=patch), self.assertRaisesRegex(ValueError, "owner"):
                self.verify()
        for patch in [dict(LICENSE="MIT"), dict(RESTRICT="test")]:
            old = dict(cpv=TARGET, LICENSE=wave.TARGETS[TARGET]["license"]) | patch
            save(self.installed, dict(inst, packages=[*inst["packages"], old]))
            with self.assertRaisesRegex(ValueError, "conflicting installed"):
                self.verify()
        save(self.installed, dict(inst, packages=2 * inst["packages"]))
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.verify()

    def test_metadata_and_source_identity(self):
        flags = read(self.effective)
        for patch in [dict(cpv=SECOND), dict(PF="sud-1.3"), dict(LICENSE="GPL-2"), dict(USE="test"),
                      dict(A="other.tar.gz"), dict(A=flags["A"] + " extra.tar"),
                      dict(RESTRICT=None), dict(RESTRICT=" "),
                      *[dict(RESTRICT=f"flag? ( {v} )") for v in ("fetch", "mirror", "bindist")]]:
            save(self.effective, flags | patch)
            with self.subTest(patch=patch), self.assertRaises(ValueError):
                self.verify()
        save(self.effective, flags)
        draft = self.scan()
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.verify(dict(draft, snapshot="f" * 64))
        for name, data in [("status", "1\n"), ("archives", flags["A"] + "\nunrelated\n")]:
            path = self.package / name
            original = path.read_bytes()
            path.write_text(data)
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.verify(draft)
            path.write_bytes(original)
        installed = read(self.installed)
        for patch, reason in [(dict(target=SECOND), "wrong installed"),
                              (dict(target_distfiles=["other.tgz"]), "installed distfiles")]:
            save(self.installed, installed | patch)
            draft["packages"][TARGET]["installed_sha256"] = sha(self.installed.read_bytes())
            with self.assertRaisesRegex(ValueError, reason):
                self.verify(draft)

    def test_restricted_and_cross_target_installations(self):
        installed = read(self.installed)
        installed["packages"][0]["RESTRICT"] = "foo? ( mirror )"
        save(self.installed, installed)
        with self.assertRaisesRegex(ValueError, "blocked RESTRICT"):
            self.verify()
        self.add(SECOND)
        installed["packages"] = [dict(cpv=SECOND, LICENSE=wave.TARGETS[SECOND]["license"])]
        installed["input_owners"]["/usr/lib64/libc.so"] = SECOND
        save(self.installed, installed)
        with self.assertRaisesRegex(ValueError, "cross-target owner"):
            self.verify(self.scan(TARGET, SECOND))

    def test_shared_owner_conflict(self):
        other = self.add(SECOND, shared=True)
        installed = other.parents[1] / "installed.json"
        data = read(installed)
        data["packages"][0]["RESTRICT"] = ""
        save(installed, data)
        with self.assertRaisesRegex(ValueError, "conflicting installed terms"):
            self.verify(self.scan(TARGET, SECOND), [row(TARGET, self.link), row(SECOND, other)])

    def test_unsafe_sibling_and_duplicate_json_key(self):
        draft = self.scan()
        sibling = self.link.with_name("unselected.json")
        sibling.symlink_to(self.link)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.verify(draft)
        sibling.unlink()
        self.link.write_bytes(b'{"output":"wrong",' + self.link.read_bytes()[1:])
        first = [TARGET, "a" * 24, sha(self.link.read_bytes()), self.link.name, "unused"]
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.verify(draft, [first])


@unittest.skipUnless(CACHE, "set WAVE30PART6_CACHE to the offline extractor cache")
class Extracted(Fixtures):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.work = Path(temp.name) / "work"
        wave.build(Path(CACHE), cls.work)
        cls.source = read(cls.work / "evidence.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def cli(self, status):
        cmd = [sys.executable, "-B", bind.__file__]
        for name, path in vars(self.args).items():
            cmd.extend(["--" + name, str(path)])
        proc = subprocess.run(cmd, capture_output=True, text=True)
        self.assertEqual(proc.returncode, status, proc.stderr)
        self.assertEqual(proc.stdout, "")
        self.assertNotIn("Traceback", proc.stderr)
        if status == 1:
            self.assertIn("gaps.json", proc.stderr)
        return proc.stderr

    def test_all_eleven(self):
        self.assertEqual(len(self.source["owners"]), 11)
        self.assertEqual(sha((self.work / "evidence.json").read_bytes()), bind.EXTRACTION)
        paths = {cpv: self.add(cpv) for cpv in self.source["owners"]}
        direct = read(self.link)
        direct.pop("response_files")
        direct["args"] = ["--output=" + direct["output"], "./local.o"]
        save(self.link, direct)
        save(self.args.draft, self.scan(*paths))
        self.args.candidates.write_bytes(csv_bytes([row(c, p) for c, p in paths.items()]))
        self.cli(0)
        out = self.args.out
        gaps = read(out / "gaps.json")
        evidence = read(out / "evidence.json")
        self.assertTrue(gaps["review_required"] and evidence["review_required"])
        self.assertTrue(gaps["snapshot_checked"])
        self.assertEqual(gaps["issues"], [])
        self.assertEqual(gaps["unknown_restrict"], [])
        self.assertEqual(gaps["unselected_targets"], [])
        self.assertEqual(len(gaps["files"]), 20)
        self.assertEqual(evidence["archives"], self.source["archives"])
        self.assertEqual(evidence["extractor_sha256"], {"evidence.json": bind.EXTRACTION})
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        for key in ("source_revision", "public_revision", "part"):
            self.assertEqual(evidence[key], self.source[key])
        for cpv, path in paths.items():
            info = self.source["owners"][cpv]
            self.assertEqual(evidence["owners"][cpv], dict(info, restrict="", redistributable=False))
            self.assertIs(gaps["owners"][cpv]["redistributable"], False)
            digest = sha(path.read_bytes())
            link = evidence["packages"][cpv]["approved"][digest]
            self.assertNotIn("role", link)
            self.assertNotIn("owners_reviewed", link)
            self.assertEqual([link[k] for k in ("case_id", "record", "output")],
                             [review_owners.dataset.case_id(read(path)), path.name, read(path)["output"]])
            name = "notices/" + cpv.replace("/", "__") + ".txt"
            data = (out / "notice-stage" / name).read_bytes()
            self.assertEqual(gaps["files"][name], sha(data))
            for item in info["upstream"]:
                self.assertIn((self.work / "sources" / item["path"]).read_bytes(), data)
        self.assertEqual(out.stat().st_mode & 0o777, 0o700)
        for path in out.rglob("*"):
            self.assertFalse(path.stat().st_mode & 0o077)
        self.assertNotIn("not for the notice report", (out / "evidence.json").read_text())
        self.assertIn("output must be new", self.cli(2))
        self.assertEqual(gaps, read(out / "gaps.json"))

    def test_mixed_subset_unknown_restrict_and_separate_review(self):
        other = self.add(OTHER)
        second = self.add(TARGET, name="two")
        self.add(TARGET, name="unselected")
        # The saved installation cannot fill in a missing compile-phase RESTRICT.
        save(self.effective, {"LICENSE": wave.TARGETS[TARGET]["license"]})
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=TARGET, RESTRICT="", **read(self.effective)))
        response = "/etc/shared.args"
        installed["input_owners"][response] = SHARED
        save(self.installed, installed)
        link = read(second)
        link["args"] = ["@" + response]
        link["response_files"][0]["path"] = response
        save(second, link)
        save(self.args.draft, self.scan(TARGET, OTHER))
        rows = [row(TARGET, self.link), row(TARGET, second), row(OTHER, other)]
        self.args.candidates.write_bytes(csv_bytes(rows))
        other.parents[2].rename(self.root / "outside")
        self.cli(1)
        out = self.args.out
        gaps = read(out / "gaps.json")
        evidence = read(out / "evidence.json")
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["shared_owners"], [SHARED])
        self.assertEqual(gaps["unknown_restrict"], [TARGET, SHARED])
        self.assertEqual(set(evidence["packages"]), {TARGET})
        self.assertEqual(set(evidence["archives"]), {TARGET})
        self.assertEqual(set(evidence["owners"]), {TARGET, SHARED})
        for owner in (TARGET, SHARED):
            self.assertNotIn("restrict", evidence["owners"][owner])
            self.assertIn(f"{owner}: unknown RESTRICT", gaps["issues"])
        self.assertIn(f"{SHARED}: missing upstream attribution", gaps["issues"])
        self.assertNotIn("RESTRICT", read(out / "recipes.json")[0]["effective"])
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        self.assertIn("no captured A", " ".join(gaps["warnings"]))
        self.assertIn("no captured USE", " ".join(gaps["warnings"]))
        self.assertCountEqual(gaps["uncovered"][SHARED], [
            [TARGET, rows[0][2], "inputs", "/lib64/libc.so"],
            [TARGET, rows[1][2], "response_files", response],
        ])
        approved = evidence["packages"][TARGET]["approved"]
        self.assertEqual(set(approved), {rows[0][2], rows[1][2]})
        self.assertEqual(approved[rows[0][2]]["input_owners"],
                         {"./local.o": TARGET, "/lib64/libc.so": SHARED, "./args": TARGET})
        result = subprocess.run([
            sys.executable, "-B", bind.DEBUG / "review_notices.py", "--captures", self.args.captures,
            "--sources", self.work / "sources", "--recipes", out / "recipes.json",
            "--base-recipes", out / "base-recipes.json", "--evidence", out / "evidence.json",
            "--out", self.root / "repeat",
        ], capture_output=True)
        self.assertEqual(result.returncode, 1, result.stderr)
        repeated = parse(result.stdout)
        for key in ("issues", "uncovered", "owners", "files", "review_required"):
            self.assertEqual(repeated[key], gaps[key])

    def test_reject_tampering_and_unsafe_output(self):
        save(self.args.draft, self.scan())
        self.args.candidates.write_bytes(csv_bytes([row(TARGET, self.link)]))
        work = self.args.work = self.root / "copy"
        shutil.copytree(self.work, work)
        info = self.source["owners"][TARGET]
        for path in (work / "evidence.json", work / "sources" / info["texts"]["BSD"]["path"],
                     work / "sources" / info["upstream"][0]["path"]):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                bind.stage(self.args)
            self.assertFalse(self.args.out.exists())
            path.write_bytes(raw)
        self.link.with_name("copy.json").write_bytes(self.link.read_bytes())
        self.assertIn("duplicate record", self.cli(2))
        self.assertFalse(self.args.out.exists())
        self.args.out.symlink_to(self.root / "absent")
        self.assertIn("output must be new", self.cli(2))
        self.assertTrue(self.args.out.is_symlink())
        self.args.out = work / "bad"
        with self.assertRaisesRegex(ValueError, "inside inputs"):
            bind.stage(self.args)

    def test_unknown_target_alone_and_sibling_probe(self):
        self.add(TARGET)
        data = read(self.link)
        save(self.link.with_name("probe.json"), dict(data, output="conftest"))
        save(self.effective, {"LICENSE": wave.TARGETS[TARGET]["license"]})
        save(self.args.draft, self.scan())
        self.args.candidates.write_bytes(csv_bytes([row(TARGET, self.link)]))
        self.cli(1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["issues"], [f"{TARGET}: unknown RESTRICT"])
        self.assertEqual(gaps["shared_owners"], [])
        self.assertEqual(gaps["unknown_restrict"], [TARGET])
        self.assertEqual(set(gaps["uncovered"]), {TARGET})

    @unittest.skipUnless(PUBLIC, "set BIND_W30_6_PUBLIC for both public snapshots")
    def test_pinned_sources_and_configurations(self):
        import validate

        fields = ["cpv", "file", "size", "sha256", "license"]
        published = validate.release_rows(Path(CACHE) / "sources.parquet", "src/sources.parquet", fields)
        self.assertCountEqual(
            [row for row in published if row["cpv"] in wave.TARGETS],
            [dict(cpv=c, **{k: t[k] for k in fields[1:]}) for c, t in wave.TARGETS.items()],
        )
        configs = validate.release_rows(Path(CACHE) / "configurations.parquet",
                                        "src/configurations.parquet",
                                        ["cpv", "use", "files", "ebuild", "ebuild_sha256"])
        found = []
        for config in configs:
            cpv = config["cpv"]
            if cpv in wave.TARGETS:
                archive = self.source["archives"][cpv]
                self.assertEqual(config["files"], [archive["path"]])
                self.assertEqual(config["ebuild"], archive["ebuild"])
                self.assertEqual(config["ebuild_sha256"], sha((Path(CACHE) / archive["ebuild"]).read_bytes()))
                found.append((cpv, sorted(config["use"].split())))
        self.assertCountEqual(found, [(c, use) for c in wave.TARGETS for use in bind.configurations(c)])

    @unittest.skipUnless(PUBLIC, "set BIND_W30_6_PUBLIC to the local release and pilot")
    def test_public_pilot_and_ownership_cli(self):
        import validate

        public = Path(PUBLIC)
        pilot, index = public / "part-01", public / "objects.parquet"
        self.assertEqual(validate.validate(pilot, wave.PART_SUM, Path(CACHE) / "sources.parquet", index),
                         dict(packages=2, cases=2, objects=20, direct=2))
        for name in ("BSD", "GPL-2", "GPL-3", "LGPL-2.1"):
            text = Path("notices") / (name + ".txt")
            self.assertEqual((self.work / "sources/wave30part6" / text).read_bytes(),
                             (pilot / text).read_bytes())
        pilot_cases = validate.table(pilot, "invocations")
        self.assertEqual({r["cpv"] for r in pilot_cases}, {OTHER, "app-admin/genromfs-0.5.7"})
        self.assertTrue(wave.TARGETS.keys().isdisjoint(r["cpv"] for r in pilot_cases))
        for case in pilot_cases:
            case["env"] = parse(case["env"])
            self.assertEqual(review_owners.dataset.case_id(case), case["case_id"])
            self.assertEqual(bind.output_path(case["args"]), case["output"])

        generator = "sys-apps/portage-3.0.83-r1"
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=generator, LICENSE="GPL-2", RESTRICT="test"))
        save(self.installed, installed)
        record = read(self.link)
        record["inputs"].append(dict(path="/etc/ld.so.conf", sha256="5" * 64, size=12))
        save(self.link, record)
        args = self.args
        subprocess.run([sys.executable, "-B", bind.DEBUG / "review_owners.py",
                        "--captures", args.captures, "--cpv", TARGET,
                        "--release-objects", index, "--out", args.draft], check=True)
        args.candidates.write_bytes(csv_bytes([row(TARGET, self.link)]))
        self.cli(1)
        gaps = read(args.out / "gaps.json")
        self.assertIn("verify generator", " ".join(gaps["warnings"]))
        self.assertEqual(gaps["uncovered"][generator],
                         [[TARGET, sha(self.link.read_bytes()), "inputs", "/etc/ld.so.conf"]])
        self.assertNotIn(generator, gaps["unknown_restrict"])

    @unittest.skipUnless(PUBLIC, "set BIND_W30_6_PUBLIC for the release invocation index")
    def test_release_probe_layouts(self):
        import role_evidence

        path = Path(PUBLIC) / "invocations.parquet"
        self.assertEqual(role_evidence.digest(path), role_evidence.RELEASE_SHA256)
        rows = role_evidence.rows(path, ["cpv", "role", "cwd", "output"], wave.TARGETS)
        # Exercise real probe names and paths even for LLD or failed probes.
        # Only project locations onto otherwise eligible GNU fixture metadata.
        fixture = read(self.link)
        counts = [0, 0]
        for case in rows:
            probe = case["role"] == "configure-probe"
            counts[probe] += 1
            raw = dict(fixture, cwd=case["cwd"], output=case["output"], env={},
                       args=["-o", case["output"], "@./args"])
            if probe:
                with self.assertRaisesRegex(ValueError, "configure probe"):
                    bind.invocation(raw, case["cpv"], "fixture")
            else:
                bind.invocation(raw, case["cpv"], "fixture")
        self.assertEqual(counts, [141, 207])


if __name__ == "__main__":
    unittest.main()
