"""Offline checks for wave 30 part 1. See binding.md for public cache inputs."""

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
from pilot.wave30part1 import bind_captures as binding, extract_wave30 as extractor
import review_owners as owners
from review_owners import sha

TARGETS = {t["cpv"]: t for t in extractor.TARGETS}
FIRST = "app-admin/authbind-2.1.3"
SECOND = "app-admin/sysrqd-17-r2"
OTHER = "app-admin/fetchlog-1.6"
BASE = "sys-libs/glibc-2.43-r7"


def write(path, obj):
    path.write_text(json.dumps(obj, sort_keys=True) + "\n", encoding="utf-8")


def read(path):
    return owners.parse(path.read_bytes())


class Fixtures(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name)
        self.args = argparse.Namespace(
            captures=root / "recaptured", draft=root / "draft.json",
            candidates=root / "candidates.csv", out=root / "bound",
        )
        self.link = self.add(FIRST)
        self.package = self.link.parents[2]
        self.installed = self.package / "records/installed.json"
        self.effective = self.package / "effective.json"

    def add(self, cpv, name="1-2", output="bin/tool,one", shared=False):
        """Use collect.py/ld-capture.py fields and distinct, test-only raw bytes."""
        package = self.args.captures / cpv.replace("/", "__")
        folder = package / "records/links-bfd"
        if not folder.exists():
            folder.mkdir(parents=True)
            target = TARGETS.get(cpv, dict(license="GPL-2+", file="other.tar.gz"))
            archive = Path(target["file"]).name
            write(package / "effective.json", dict(
                LICENSE=target["license"], RESTRICT="", A=archive, CFLAGS="-O0 -g -pipe",
                USE="abi_x86_64 amd64 elibc_glibc kernel_linux",
            ))
            (package / "status").write_text("0\n")
            (package / "archives").write_text((archive + "\n") * 2)
            write(folder.parent / "installed.json", dict(
                target=cpv, packages=[dict(cpv=BASE, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so.6": BASE},
                target_elf=[{"output_build_id": "112233"}],
            ))
        items = [dict(path="./local.o", size=3, sha256="a" * 64)]
        if shared:
            items.append(dict(path="/lib64/libc.so.6", real="/usr/lib64/libc.so.6",
                              size=5, sha256="b" * 64))
        path = folder / (name + ".json")
        category, pf = cpv.split("/")
        write(path, dict(
            argv0="ld", flavor="bfd", mode="bfd", cwd=f"/var/tmp/portage/{cpv}/work/src",
            args=["-o", output, "./local.o", "@./opts"], inputs=items,
            response_files=[dict(path="./opts", size=2, sha256="c" * 64)],
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile"),
            depfile=True, exit=0, output=output, output_kind="dyn", output_size=101,
            output_build_id="112233", output_sha256="d" * 64, stderr="private diagnostic",
        ))
        return path

    def csv(self, rows, header=binding.HEADER):
        with self.args.candidates.open("w", encoding="utf-8", newline="") as stream:
            csv.writer(stream).writerows([header, *rows])

    def select(self, draft):
        self.rows = [
            [cpv, case["case_id"], digest, case["record"], case["output"]]
            for cpv, package in draft["packages"].items()
            for digest, case in package["candidates"].items()
        ]
        self.csv(self.rows)

    def scan(self, *targets):
        draft, inventory = owners.scan(self.args.captures, targets or [FIRST])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        write(self.args.draft, draft)
        self.select(draft)
        return draft


class Captures(Fixtures):
    def verify(self):
        # Test the capture checks without needing any notice files or network.
        rows, _ = binding.selection(self.args.candidates.read_bytes(), TARGETS)
        archives = {c: {"path": t["file"]} for c, t in TARGETS.items()}
        provenance = dict(archives=archives, source=extractor.SOURCE,
                          public=extractor.PUBLIC, part=extractor.PART)
        sources = {c: {"license": t["license"]} for c, t in TARGETS.items()}
        return binding.bind(self.args.captures, read(self.args.draft), rows, sources, provenance)[0]

    def test_exact_csv_identity(self):
        self.scan()
        row, = self.rows
        self.assertEqual(row[-1], "bin/tool,one")
        self.verify()
        for header, rows in [
            (binding.HEADER[::-1], [row]), (binding.HEADER, []), (binding.HEADER, [row[:-1]]),
            (binding.HEADER, [row, row]), (binding.HEADER, [row + ["extra"]]),
        ]:
            self.csv(rows, header)
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                self.verify()
        for index, values in enumerate([
            [FIRST + "-r1", SECOND, "app-admin/authbind"], ["0" * 24, row[1].upper()],
            ["e" * 64, "1" * 63], ["other.json", "../1-2.json", "/1-2.json", "a\\b.json"],
            ["tool,one", "bin/tool,one ", ""],
        ]):
            for value in values:
                changed = row.copy()
                changed[index] = value
                self.csv([changed])
                with self.subTest(value=value), self.assertRaises((ValueError, KeyError, OSError)):
                    self.verify()

    def test_same_case_different_bytes(self):
        write(self.link.with_name("copy.json"), dict(read(self.link), seconds=1.5))
        self.scan()
        one, two = self.rows
        self.assertEqual(one[1], two[1])
        self.assertNotEqual(one[2], two[2])
        with self.assertRaisesRegex(ValueError, "duplicate selection"):
            self.verify()
        self.csv([two])
        self.assertEqual(list(self.verify()["packages"][FIRST]["approved"]), [two[2]])

    def test_byte_changes_and_snapshot(self):
        draft = self.scan()
        for path in [self.installed, self.effective, self.link]:
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.verify()
            path.write_bytes(raw)
        write(self.args.draft, dict(draft, snapshot="0" * 64))
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.verify()

    def test_mixed_draft_rechecks_selected_evidence(self):
        other = self.add(OTHER)
        draft = self.scan(FIRST, OTHER)
        other.parents[2].rename(self.root / "elsewhere")
        self.assertFalse(self.verify()["snapshot_checked"])
        for field, value in [
            ("role", "shipped"), ("owners_reviewed", True), ("input_owners", {"./local.o": BASE}),
            ("inputs", {"./local.o": "a" * 64}), ("record", "other.json"), ("evidence", {}),
            ("case_id", "0" * 24), ("output", "elsewhere"),
        ]:
            edited = deepcopy(draft)
            edited["packages"][FIRST]["candidates"][self.rows[0][2]][field] = value
            write(self.args.draft, edited)
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "edited"):
                self.verify()
        for changes in [
            dict(redistributable=True), dict(missing_restrict={FIRST: ""}),
            dict(license="MIT"), dict(observations={FIRST: dict(license="GPL-2+")}),
        ]:
            edited = deepcopy(draft)
            edited["owners"][FIRST].update(changes)
            write(self.args.draft, edited)
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()

    def test_probes_and_invalid_links(self):
        rec = read(self.link)
        item, = rec["inputs"]
        for changes in [
            dict(env={"EBUILD_PHASE": "configure"}), dict(ebuild_phase="configure"),
            dict(role="configure-probe"), dict(output="cmTC_A12B"),
            dict(output="conftest"), dict(output="meson-private/program"),
            dict(output="CMakeFiles/./CMakeTmp/link"),
            dict(cwd=rec["cwd"] + "/meson-private", output="/tmp/test"),
            dict(output="/dev/null"), dict(output_kind="rel"), dict(exit=1), dict(exit=False),
            dict(cpv=SECOND), dict(cp="app-admin/other"), dict(env={"PF": "authbind-2.1.30"}),
            dict(cwd=rec["cwd"].replace(FIRST, FIRST + "0")), dict(flavor="lld"),
            dict(mode="test-bfd"), dict(depfile=False), dict(case_id="0" * 24),
            dict(output_size=True), dict(output_sha256="bad"), dict(output_error="failed"),
            dict(inputs=[item, item]), dict(inputs=[dict(item, owner=BASE)]),
            dict(inputs=[dict(item, size=False)]), dict(inputs=[dict(item, path="/tmp/a.o")]),
            dict(inputs=[dict(item, path="/usr/lib64/libc.so.6")]),
            dict(inputs=[dict(item, path="a\0b")]), dict(input_owners={"./local.o": BASE}),
            dict(response_files=[]), dict(response_files=[dict(rec["response_files"][0], owner=BASE)]),
            dict(response_files=[dict(rec["response_files"][0], sha256=item["sha256"])]),
            dict(args=["-o", "changed", "@./opts"]), dict(args=["-ochanged"], response_files=[]),
            dict(args=["@./opts", "@./opts"]), dict(argv0=None), dict(env={"LD_RUN_PATH": 0}),
        ]:
            changed = dict(rec, **changes)
            if "output" in changes:
                changed["args"] = ["-o", changed["output"], "@./opts"]
            write(self.link, changed)
            self.scan()
            # Even if the draft producer excluded it, explicitly try to select it.
            self.csv([[FIRST, owners.dataset.case_id(changed), sha(self.link.read_bytes()),
                       self.link.name, changed["output"]]])
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()

    def test_conflicts_and_unsafe_files(self):
        inst = read(self.installed)
        inst["input_owners"]["./local.o"] = BASE
        write(self.installed, inst)
        self.scan()
        with self.assertRaisesRegex(ValueError, "unresolved or conflicting"):
            self.verify()
        raw = self.link.read_bytes()
        self.link.write_bytes(b'{"exit": 0,' + raw[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.verify()
        self.link.with_name("sibling.json").symlink_to(self.link)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.verify()

    def test_flags_and_build_result(self):
        flags = read(self.effective)
        for changes in [
            dict(LICENSE="MIT"), dict(A="wrong.tar.gz"), dict(USE=[]), dict(cpv=SECOND),
            dict(RESTRICT=None), dict(RESTRICT="  "),
            *[dict(RESTRICT=f"flag? ( {token} )") for token in ("mirror", "fetch", "bindist")],
        ]:
            write(self.effective, {**flags, **changes})
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()
        write(self.effective, flags)
        self.scan()
        for name, value in [("status", "1"), ("archives", flags["A"] + "\nother\n")]:
            path = self.package / name
            original = path.read_bytes()
            path.write_text(value)
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.verify()
            path.write_bytes(original)

    def test_installed_identity_and_cross_target_owner(self):
        self.add(SECOND)
        draft = self.scan(FIRST, SECOND)
        inst = read(self.installed)
        write(self.installed, dict(inst, target=SECOND))
        draft["packages"][FIRST]["installed_sha256"] = sha(self.installed.read_bytes())
        write(self.args.draft, draft)
        with self.assertRaisesRegex(ValueError, "installed inventory"):
            self.verify()
        inst["packages"].append(dict(cpv=SECOND, LICENSE=TARGETS[SECOND]["license"]))
        inst["input_owners"]["/usr/lib64/libc.so.6"] = SECOND
        write(self.installed, inst)
        self.add(FIRST, shared=True)
        self.scan(FIRST, SECOND)
        with self.assertRaisesRegex(ValueError, "cross-target"):
            self.verify()

    def test_installed_terms(self):
        self.add(FIRST, shared=True)
        inst = read(self.installed)
        for row in [
            dict(cpv=FIRST, LICENSE="MIT"), dict(cpv=FIRST, LICENSE="GPL-2+", RESTRICT="test"),
            dict(cpv=BASE, LICENSE="LGPL-2.1+", RESTRICT="fetch"),
        ]:
            packages = [row] if row["cpv"] == BASE else inst["packages"] + [row]
            write(self.installed, dict(inst, packages=packages))
            self.scan()
            with self.subTest(row=row), self.assertRaises(ValueError):
                self.verify()
        write(self.installed, inst)
        second = self.add(SECOND, shared=True)
        inst["packages"][0]["RESTRICT"] = ""
        write(second.parents[1] / "installed.json", dict(inst, target=SECOND))
        self.scan(FIRST, SECOND)
        with self.assertRaisesRegex(ValueError, "conflicting installed terms"):
            self.verify()


@unittest.skipUnless(os.getenv("WAVE30PART1_CACHE"), "needs local extractor cache")
class Public(Fixtures):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.work = Path(temp.name) / "work"
        cls.cache = Path(os.environ["WAVE30PART1_CACHE"])
        extractor.build(cls.cache, cls.work)
        cls.sources = read(cls.work / "owners.json")["owners"]
        cls.archives = read(cls.work / "provenance.json")["archives"]

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def cli(self, status):
        cmd = [sys.executable, "-B", binding.__file__]
        for key, path in vars(self.args).items():
            cmd.extend(["--" + key, str(path)])
        result = subprocess.run(cmd, text=True, capture_output=True)
        self.assertEqual(result.returncode, status, result.stderr)
        self.assertEqual(result.stdout, "")
        self.assertNotIn("Traceback", result.stderr)
        if status == 1:
            self.assertIn("gaps.json", result.stderr)

    def test_all_eleven(self):
        direct = read(self.link)
        direct.pop("response_files")
        direct["args"] = ["--output=" + direct["output"], "./local.o"]
        write(self.link, direct)
        for cpv in TARGETS.keys() - {FIRST}:
            package = self.add(cpv).parents[2]
            flags = read(package / "effective.json")
            flags["USE"] = " ".join(max(binding.source_uses(cpv)))
            write(package / "effective.json", flags)
        self.scan(*TARGETS)
        self.cli(0)
        out = self.args.out
        report = read(out / "gaps.json")
        evidence = read(out / "evidence.json")
        self.assertEqual(report["issues"], [])
        self.assertEqual(report["unselected_targets"], [])
        self.assertTrue(report["review_required"] and evidence["review_required"])
        self.assertTrue(report["snapshot_checked"])
        self.assertNotIn("outside published", " ".join(report["warnings"]))
        self.assertEqual(sum(map(len, report["members_without_excerpts"].values())), 1359)
        self.assertEqual(set(evidence["packages"]), set(TARGETS))
        self.assertEqual(len(evidence["owners"]), 11)
        self.assertEqual(evidence["archives"], self.archives)
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        for cpv, info in self.sources.items():
            owner = evidence["owners"][cpv]
            self.assertEqual(owner, dict(info, redistributable=False, restrict=""))
            self.assertIs(report["owners"][cpv]["redistributable"], False)
            self.assertIn(info["exceptions"][0], "\n".join(report["warnings"]))
            notice = out / "notice-stage/notices" / (cpv.replace("/", "__") + ".txt")
            data = notice.read_bytes()
            for item in info["upstream"]:
                self.assertIn((self.work / "sources" / item["path"]).read_bytes(), data)
        for name, digest in report["files"].items():
            self.assertEqual(sha((out / "notice-stage" / name).read_bytes()), digest)
        self.assertEqual(out.stat().st_mode & 0o777, 0o700)
        for path in out.rglob("*"):
            self.assertFalse(path.stat().st_mode & 0o077)
        self.cli(2)
        self.assertEqual(report, read(out / "gaps.json"))

    def test_mixed_partial_selection_and_unknown_restrictions(self):
        self.add(FIRST, "2-3", "libauthbind.so", shared=True)
        self.add(FIRST, "3-4", "not-selected")
        self.add(FIRST, "4-5", "conftest")
        self.add(SECOND)
        other = self.add(OTHER)
        flags = read(self.effective)
        del flags["RESTRICT"], flags["A"]
        flags["USE"] = "different"
        write(self.effective, flags)
        inst = read(self.installed)
        inst["packages"].append(dict(cpv=FIRST, LICENSE=flags["LICENSE"], RESTRICT=""))
        write(self.installed, inst)
        self.scan(FIRST, SECOND, OTHER)
        self.csv([row for row in self.rows if row[4] != "not-selected"])
        other.parents[2].rename(self.root / "absent")
        self.cli(1)
        out = self.args.out
        report = read(out / "gaps.json")
        evidence = read(out / "evidence.json")
        self.assertFalse(report["snapshot_checked"])
        self.assertEqual(report["outside_part_rows"], 1)
        self.assertEqual(report["shared_owners"], [BASE])
        self.assertEqual(report["unknown_restrict"], [FIRST, BASE])
        self.assertEqual(set(evidence["owners"]), {FIRST, SECOND, BASE})
        self.assertEqual(set(evidence["packages"]), {FIRST, SECOND})
        self.assertEqual(evidence["owners"][SECOND]["restrict"], "")
        self.assertIn(f"{FIRST}: missing effective A", report["warnings"])
        self.assertIn("effective USE outside published", " ".join(report["warnings"]))
        for cpv in (FIRST, BASE):
            self.assertIn(f"{cpv}: unknown RESTRICT", report["issues"])
            self.assertNotIn("restrict", evidence["owners"][cpv])
        self.assertNotIn("RESTRICT", read(out / "recipes.json")[0]["effective"])
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        cases = evidence["packages"][FIRST]["approved"]
        self.assertEqual({c["output"] for c in cases.values()}, {"bin/tool,one", "libauthbind.so"})
        for digest, case in cases.items():
            self.assertEqual(sha(self.link.with_name(case["record"]).read_bytes()), digest)
            self.assertEqual(case["input_owners"]["./opts"], FIRST)
            self.assertNotIn("role", case)
        self.assertEqual(report["uncovered"][BASE][0][2:], ["inputs", "/lib64/libc.so.6"])
        self.assertNotIn(b"private diagnostic", (out / "evidence.json").read_bytes())

    def test_installed_response_file(self):
        path = "/etc/ld.opts"
        rec = read(self.link)
        rec["args"][-1] = "@" + path
        rec["response_files"][0]["path"] = path
        write(self.link, rec)
        inst = read(self.installed)
        inst["input_owners"][path] = BASE
        inst["packages"][0]["RESTRICT"] = ""
        write(self.installed, inst)
        self.scan()
        self.assertEqual(binding.stage(self.args), 1)
        report = read(self.args.out / "gaps.json")
        self.assertEqual(report["unknown_restrict"], [])
        self.assertEqual(report["uncovered"][BASE],
                         [[FIRST, self.rows[0][2], "response_files", path]])

    def test_pinned_bytes_and_atomic_failure(self):
        self.scan()
        work = self.args.work = self.root / "copy"
        shutil.copytree(self.work, work)
        source = self.sources[FIRST]
        for name in ["owners.json", "provenance.json", "sources/" + source["upstream"][0]["path"],
                     "sources/" + source["texts"]["GPL-2"]["path"]]:
            path = work / name
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, "SHA-256"):
                binding.stage(self.args)
            self.assertFalse(self.args.out.exists())
            path.write_bytes(original)
        self.link.with_name("alias.json").write_bytes(self.link.read_bytes())
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    @unittest.skipUnless(os.getenv("WAVE30PART1_PART") and os.getenv("WAVE30PART1_OBJECTS"),
                         "needs the complete public pilot and release objects.parquet")
    def test_pilot_and_reviewers(self):
        import validate

        part = Path(os.environ["WAVE30PART1_PART"])
        objects = Path(os.environ["WAVE30PART1_OBJECTS"])
        counts = validate.validate(part, extractor.PART_SUM, self.cache / "sources.parquet", objects)
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        # Only the pinned source revision supplies USE alternatives for this part.
        configs = {c: set() for c in TARGETS}
        for row in validate.release_rows(self.cache / "configurations.parquet",
                                         "src/configurations.parquet", None):
            cpv = row["cpv"]
            if cpv in TARGETS:
                self.assertEqual(row["files"], [TARGETS[cpv]["file"]])
                self.assertEqual(self.archives[cpv]["tree"][row["ebuild"]], row["ebuild_sha256"])
                configs[cpv].add(tuple(sorted(row["use"].split())))
        self.assertEqual(configs, {cpv: binding.source_uses(cpv) for cpv in TARGETS})
        rows = validate.table(self.cache, "sources")
        self.assertCountEqual([row for row in rows if row["cpv"] in TARGETS],
                              [{k: t[k] for k in ("cpv", "file", "size", "sha256", "license")}
                               for t in TARGETS.values()])
        for token in ("GPL-2", "GPL-3", "LGPL-2.1"):
            name = f"notices/{token}.txt"
            self.assertEqual((part / name).read_bytes(),
                             (self.work / "sources/wave30part1" / name).read_bytes())
        links = validate.table(part, "invocations")
        self.assertEqual({r["cpv"] for r in links}, {OTHER, "app-admin/genromfs-0.5.7"})
        for row in links:
            self.assertNotIn(row["cpv"], TARGETS)
            self.assertEqual(owners.dataset.case_id(dict(row, env=json.loads(row["env"]))),
                             row["case_id"])

        # Use the public shared input metadata, never either target or case.
        base = {r["cpv"]: r["flags"] for r in read(part / "base-recipes.json")}
        inst = dict(target=FIRST, input_owners={},
                    packages=[dict(cpv=c, **f) for c, f in base.items()])
        rec = read(self.link)
        for item in links[0]["inputs"]:
            if item["owner"] in base:
                entry = {k: item[k] for k in ("path", "size", "sha256")}
                if item["real_path"]:
                    entry["real"] = item["real_path"]
                rec["inputs"].append(entry)
                if not item["path"].startswith("/etc/"):
                    inst["input_owners"][item["real_path"] or item["path"]] = item["owner"]
        write(self.installed, inst)
        write(self.link, rec)
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py",
                        "--captures", args.captures, "--cpv", FIRST,
                        "--release-objects", objects, "--out", args.draft], check=True)
        self.select(read(args.draft))
        self.cli(1)
        report = read(args.out / "gaps.json")
        self.assertEqual(set(report["shared_owners"]), set(base))
        self.assertEqual(set(report["unknown_restrict"]), set(base))
        self.assertEqual(sum(map(len, report["uncovered"].values())), 18)
        self.assertIn("verify possible generator", " ".join(report["warnings"]))
        repeat = subprocess.run([
            sys.executable, "-B", DEBUG / "review_notices.py", "--captures", args.captures,
            "--recipes", args.out / "recipes.json", "--base-recipes", args.out / "base-recipes.json",
            "--evidence", args.out / "evidence.json", "--sources", self.work / "sources",
            "--out", self.root / "repeat",
        ], capture_output=True)
        self.assertEqual(repeat.returncode, 1, repeat.stderr)
        result = json.loads(repeat.stdout)
        for key in ("owners", "files", "issues", "uncovered", "review_required"):
            self.assertEqual(result[key], report[key])


if __name__ == "__main__":
    unittest.main()
