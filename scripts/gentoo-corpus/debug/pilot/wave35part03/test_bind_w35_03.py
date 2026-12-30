"""Offline fixtures and optional pinned public data. See binding.md."""

import argparse
from copy import deepcopy
import csv
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

DEBUG = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(DEBUG))
from pilot.wave35part03 import bind_captures as binding, extract
import review_owners
from review_owners import parse, sha

CACHE = None
GEAR = "dev-libs/libgaminggear-0.15.1"
DECODER = "games-util/wxchtdecoder-1.5a-r3"
OTHER = "games-util/wxchtdecoder-1.5a-r2"
BASE = "sys-libs/glibc-2.43-r7"


def save(path, data):
    path.write_bytes((json.dumps(data, sort_keys=True) + "\n").encode())


def read(path):
    return parse(path.read_bytes())


class Batch(unittest.TestCase):
    """Synthetic capture files only. Make drafts with the actual ownership resolver."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name)
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", out=root / "bound")
        self.link = self.add(GEAR)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="link", shared=False):
        root = self.args.captures / cpv.replace("/", "__")
        links = root / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (root / "effective.json").exists():
            target = extract.TARGETS.get(cpv, extract.TARGETS[DECODER])
            archive = Path(target["archive"]).name
            (root / "status").write_text("0\n")
            (root / "archives").write_text((archive + "\n") * 2)
            save(root / "effective.json", dict(LICENSE=target["license"], RESTRICT="",
                                               USE=target["uses"][0], A=archive, CFLAGS="-O0 -g -pipe"))
            save(links.parent / "installed.json", dict(
                target=cpv, packages=[dict(cpv=BASE, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so": BASE}, target_elf=[dict(output_build_id="abcd")],
            ))
        inputs = [dict(path="local.o", size=23, sha256="a" * 64)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so", real="/usr/lib64/libc.so", size=9, sha256="b" * 64))
        out = "bin/" + name + ",out"
        path = links / (name + ".json")
        save(path, dict(
            argv0="ld", args=["-o", out, "local.o", "@./args"], cwd=f"/var/tmp/portage/{cpv}/work",
            env=dict(CATEGORY=cpv.split("/")[0], PF=cpv.split("/")[1], EBUILD_PHASE="compile"),
            mode="bfd", flavor="bfd", depfile=True, exit=0, stderr="fixture diagnostic",
            output=out, output_sha256="f" * 64, output_size=42, output_kind="dyn",
            output_build_id="abcd", inputs=inputs,
            response_files=[dict(path="./args", sha256="c" * 64, size=7)],
        ))
        return path

    def csv(self, rows, header=binding.HEADER):
        with self.args.candidates.open("w", encoding="utf-8", newline="") as stream:
            csv.writer(stream).writerows([header, *rows])

    def select(self, draft):
        self.rows = [[cpv, case["case_id"], digest, case["record"], case["output"]]
                     for cpv, pkg in draft["packages"].items()
                     for digest, case in pkg["candidates"].items()]
        self.csv(self.rows)

    def scan(self, *cpvs):
        draft, inventory = review_owners.scan(self.args.captures, cpvs or [GEAR])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.select(draft)
        return draft


class Fixtures(Batch):
    def setUp(self):
        super().setUp()
        # Small stand-ins for extraction files in this class only. Public tests
        # exercise the CLI and original byte pins in a separate process.
        work = self.args.work = self.root / "work"
        notices = work / "sources"
        notices.mkdir(parents=True)
        (notices / "GPL-2").write_bytes(b"fixture license")
        text = dict(path="GPL-2", sha256=sha(b"fixture license"))
        owners, members = {}, {}
        for cpv in (GEAR, DECODER):
            target = extract.TARGETS[cpv]
            name = cpv.split("/")[1]
            path = notices / name
            path.write_text("fixture " + name)
            ref = dict(path=name, sha256=sha(path.read_bytes()))
            owners[cpv] = dict(license=target["license"], upstream=[ref], texts={"GPL-2": text})
            configs = [dict(use=use, files=[target["archive"]]) for use in target["uses"]]
            members[cpv] = dict(target, configurations=configs, unselected=[])
        save(work / "owners.json", dict(owners=owners, packages={}))
        save(work / "members.json", members)
        pins = {name: sha((work / name).read_bytes()) for name in binding.EXTRACTOR}
        self.enterContext(patch.dict(binding.EXTRACTOR, pins))

    def reject(self, reason=""):
        with self.assertRaisesRegex(ValueError, reason):
            binding.stage(self.args)
        self.assertFalse(os.path.lexists(self.args.out))

    def test_csv_identity(self):
        self.scan()
        row, = self.rows
        self.assertEqual(row[4], "bin/link,out")
        for i, value in enumerate((OTHER, "e" * 24, "d" * 64, "../link.json", "link,out")):
            changed = row.copy()
            changed[i] = value
            self.csv([changed])
            with self.subTest(column=i):
                self.reject()
        for rows in ([], [row[:-1]], [row + ["extra"]], [row, row],
                     [[GEAR, "A" * 24, *row[2:]]], [[*row[:2], "0" * 63, *row[3:]]],
                     [[*row[:3], "nested\\link.json", row[4]]]):
            with self.subTest(rows=rows):
                self.csv(rows)
                self.reject()
        self.csv([row], binding.HEADER[::-1])
        self.reject("expected")

    def test_multiple_links_and_omitted_siblings(self):
        second = self.add(GEAR, name="another", shared=True)
        self.add(GEAR, name="omit")
        probe = self.add(GEAR, name="probe")
        save(probe, dict(read(probe), output="conftest", args=["-o", "conftest", "@./args"]))
        data = read(self.installed)
        data["packages"][0]["RESTRICT"] = "test"
        save(self.installed, data)
        draft = self.scan()
        self.assertIn(probe.name, draft["packages"][GEAR]["excluded"])
        self.csv([r for r in reversed(self.rows) if r[3] != "omit.json"])
        self.assertEqual(binding.stage(self.args), 1)
        evidence = read(self.args.out / "evidence.json")
        picks = evidence["packages"][GEAR]["approved"]
        self.assertEqual(set(picks), {sha(path.read_bytes()) for path in [self.link, second]})
        self.assertEqual(evidence["owners"][BASE]["restrict"], "test")
        self.assertEqual(read(self.args.out / "gaps.json")["unknown_restrict"], {})
        for case in picks.values():
            self.assertEqual(case["response_files"], ["./args"])
            self.assertEqual(case["input_owners"]["./args"], GEAR)
            self.assertEqual(case["inputs"]["./args"], "c" * 64)

    def test_select_one_of_same_case(self):
        save(self.link.with_name("again.json"), dict(read(self.link), seconds=0.25))
        self.scan()
        first, last = self.rows
        self.assertEqual(first[1], last[1])
        self.assertNotEqual(first[2], last[2])
        self.reject("duplicate selection")
        self.csv([[*last[:3], first[3], last[4]]])
        self.reject("SHA-256")
        self.csv([last])
        self.assertEqual(binding.stage(self.args), 0)
        approved = read(self.args.out / "evidence.json")["packages"][GEAR]["approved"]
        self.assertEqual(list(approved), [last[2]])
        self.assertEqual(approved[last[2]]["record"], last[3])

    def test_changed_bytes_duplicate_keys_and_siblings(self):
        self.scan()
        for path in (self.link, self.installed, self.effective):
            data = path.read_bytes()
            path.write_bytes(data + b" ")
            with self.subTest(path=path.name):
                self.reject("SHA-256")
            path.write_bytes(data)
        copy = self.link.with_name("second.json")
        copy.symlink_to(self.link)
        self.reject("unsafe")
        copy.unlink()
        copy.write_bytes(self.link.read_bytes())
        self.reject("duplicate record")
        self.link.write_bytes(b'{"exit":0,' + self.link.read_bytes()[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        self.reject("duplicate key")

    def test_snapshot_and_subset_reverification(self):
        save(self.args.draft, dict(self.scan(), snapshot="0" * 64))
        self.reject("snapshot")
        other = self.add(OTHER)
        draft = self.scan(GEAR, OTHER)
        other.parents[2].rename(self.root / "absent")
        digest = self.rows[0][2]
        package = draft["packages"][GEAR]
        case = package["candidates"][digest]
        owner = draft["owners"][GEAR]
        for row, changes in (
            (package, dict(cp="wrong", approved={digest: {}}, excluded={self.link.name: {}})),
            (case, dict(role="shipped", owners_reviewed=True, case_id="e" * 24, record="copy.json",
                        output="tool", suggested_role="test", input_owners={"local.o": BASE},
                        inputs={"local.o": "a" * 64}, evidence={})),
            (owner, dict(license="MIT", redistributable=True, notices_reviewed=True,
                         restrictions_reviewed=True, notices=["file"], missing_restrict={GEAR: ""})),
            (owner["observations"][GEAR], dict(license="MIT", restrict="test", blocked=["fetch"])),
        ):
            for key, value in changes.items():
                with self.subTest(key=key), patch.dict(row, {key: value}):
                    save(self.args.draft, draft)
                    self.reject()
        save(self.args.draft, draft)
        self.assertEqual(binding.stage(self.args), 0)
        gaps = read(self.args.out / "gaps.json")
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertEqual(gaps["unselected_targets"], [DECODER])

    def test_probes_even_with_a_matching_build_id(self):
        record = read(self.link)
        for output in ("conftest", "a.out", "cmTC_A83f", "meson-private/x", "CMakeFiles/CMakeTmp/t",
                       "/dev/null", "//dev/null", "./foo/../config-tests/t", "try_x/."):
            with self.subTest(output=output):
                raw = dict(record, output=output, args=["-o", output, "@./args"])
                save(self.link, raw)
                self.scan()
                # Force even a probe excluded by review_owners into the CSV.
                self.csv([[GEAR, review_owners.dataset.case_id(raw), sha(self.link.read_bytes()),
                           self.link.name, output]])
                self.reject("probe")
        full = "/tmp/visible"
        save(self.link, dict(record, output=full, args=["-o", full, "@./args"],
                             cwd=record["cwd"] + "/meson-private"))
        self.scan()
        self.reject("probe")

    def test_inconsistent_links_even_in_fresh_draft(self):
        record = read(self.link)
        item, = record["inputs"]
        rsp, = record["response_files"]
        for change in (
            dict(cp="other/gear"), dict(cpv=DECODER), dict(env={"CPV": DECODER}),
            dict(env={"PF": "other-1"}), dict(env={"EBUILD_PHASE": "configure"}),
            dict(role="configure-probe"), dict(ebuild_phase="configure"),
            dict(record="elsewhere.json"), dict(capture_sha256="d" * 64), dict(case_id="0" * 24),
            dict(cwd=record["cwd"].replace(GEAR, GEAR + "0")), dict(mode="lld"),
            dict(argv0="ld.lld"), dict(exit=False), dict(output_size=True), dict(output_error="missing"),
            dict(args=["-o", "other", "@./args"]), dict(args=["-o", "other"], response_files=[]),
            dict(response_files=[]), dict(response_files=[dict(rsp, owner=BASE)]),
            dict(args=record["args"] + ["@second"], response_files=[dict(rsp, path="second"), rsp]),
            dict(inputs=[item, item]), dict(inputs=[dict(item, owner=BASE)]),
            dict(inputs=[dict(item, real="relative")]), dict(inputs=[dict(item, size=True)]),
            dict(inputs=[dict(item, path=record["output"])]), dict(input_owners={"local.o": GEAR}),
            dict(inputs=[item, dict(item, path="./local.o", sha256="b" * 64)]),
            dict(inputs=[dict(item, path="/tmp/unresolved.o")]),
            dict(inputs=[dict(item, path="/usr/lib64/libc.so")]),
        ):
            with self.subTest(change=change):
                save(self.link, record | change)
                self.scan()
                self.assertTrue(self.rows)
                self.reject()

    def test_failed_or_incomplete_links(self):
        record = read(self.link)
        for change in (dict(flavor="lld"), dict(depfile=False), dict(exit=1),
                       dict(output_kind="rel"), dict(output_sha256="bad"),
                       dict(inputs=[]), dict(inputs=[dict(record["inputs"][0], error="broken")])):
            with self.subTest(change=change):
                save(self.link, record | change)
                self.scan()
                self.assertEqual(self.rows, [])
                self.csv([[GEAR, "a" * 24, sha(self.link.read_bytes()), self.link.name, record["output"]]])
                self.reject()

    def test_effective_and_installed_terms(self):
        original = read(self.effective)
        for change in (
            dict(LICENSE="GPL-2+"), dict(CPV=OTHER), dict(A="other.tar"), dict(USE="test"),
            dict(USE=original["USE"] + " amd64"), dict(RESTRICT=None), dict(RESTRICT=" "),
            *(dict(RESTRICT=f"x? ( {t} )") for t in ("fetch", "mirror", "bindist")),
        ):
            with self.subTest(change=change):
                save(self.effective, original | change)
                self.scan()
                self.reject()
        save(self.effective, original)
        inst = read(self.installed)
        for row in (dict(LICENSE="MIT"), dict(LICENSE="GPL-2", RESTRICT="test")):
            with self.subTest(row=row):
                save(self.installed, dict(inst, packages=[dict(row, cpv=GEAR)]))
                self.scan()
                self.reject("conflicting")
        save(self.installed, inst)
        draft = self.scan()
        save(self.installed, dict(inst, target=DECODER))
        draft["packages"][GEAR]["installed_sha256"] = sha(self.installed.read_bytes())
        save(self.args.draft, draft)
        self.reject("installed metadata")

    def test_build_markers(self):
        self.scan()
        root = self.effective.parent
        (root / "status").write_text("1")
        self.reject("failed build")
        (root / "status").unlink()
        (root / "archives").write_text("different.tar\n")
        self.reject("archives")
        (root / "archives").unlink()
        self.assertEqual(binding.stage(self.args), 0)
        self.assertIn("no build status", " ".join(read(self.args.out / "gaps.json")["warnings"]))

    def test_missing_compile_fields_never_borrow_installed_values(self):
        inst = read(self.installed)
        inst["packages"].append(dict(read(self.effective), cpv=GEAR))
        save(self.installed, inst)
        save(self.effective, dict(LICENSE="GPL-2"))
        self.scan()
        self.assertEqual(binding.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {GEAR: [GEAR]})
        self.assertEqual(gaps["issues"], [f"{GEAR}: unknown RESTRICT"])
        self.assertEqual(read(self.args.out / "recipes.json")[0]["effective"], {"LICENSE": "GPL-2"})
        self.assertNotIn("restrict", read(self.args.out / "evidence.json")["owners"][GEAR])
        for field in ("A", "USE"):
            self.assertIn("no captured " + field, " ".join(gaps["warnings"]))

    def test_shared_conflict_and_restrictions(self):
        self.add(GEAR, shared=True)
        other = self.add(DECODER, shared=True).parents[1] / "installed.json"
        second = read(other)
        second["packages"][0]["RESTRICT"] = ""
        save(other, second)
        inst = read(self.installed)
        for value in ("test", "fetch", "mirror", "x? ( bindist )", None):
            with self.subTest(value=value):
                first = deepcopy(inst)
                first["packages"][0]["RESTRICT"] = value
                save(self.installed, first)
                self.scan(GEAR, DECODER)
                self.reject()
        inst["input_owners"]["/lib64/libc.so"] = GEAR
        save(self.installed, inst)
        self.scan(GEAR, DECODER)
        self.reject("conflicting owner")

    def test_unknown_across_builds_and_response_coverage(self):
        self.add(GEAR, shared=True)
        second = self.add(DECODER)
        inst = second.parents[1] / "installed.json"
        data = read(inst)
        path = "/etc/flags.rsp"
        data["packages"][0]["RESTRICT"] = ""
        data["input_owners"][path] = BASE
        save(inst, data)
        raw = read(second)
        raw["response_files"][0]["path"] = path
        raw["args"] = ["@" + path]
        save(second, raw)
        self.scan(GEAR, DECODER)
        self.assertEqual(binding.stage(self.args), 1)
        evidence = read(self.args.out / "evidence.json")
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {BASE: [GEAR]})
        self.assertEqual(gaps["shared_owners"], [BASE])
        self.assertNotIn("restrict", evidence["owners"][BASE])
        self.assertNotIn("RESTRICT", read(self.args.out / "base-recipes.json")[0]["flags"])
        self.assertIsNone(evidence["packages"][GEAR]["observations"][BASE]["restrict"])
        self.assertEqual(evidence["packages"][DECODER]["observations"][BASE]["restrict"], "")
        self.assertCountEqual(gaps["uncovered"][BASE], [
            [GEAR, sha(self.link.read_bytes()), "inputs", "/lib64/libc.so"],
            [DECODER, sha(second.read_bytes()), "response_files", path],
        ])

    def test_no_partial_or_overwritten_output(self):
        self.scan()
        with patch.object(binding.review_notices, "review", side_effect=OSError("interrupted")):
            with self.assertRaisesRegex(OSError, "interrupted"):
                binding.stage(self.args)
        self.assertFalse(self.args.out.exists())
        self.args.out.symlink_to(self.root / "absent")
        with self.assertRaisesRegex(ValueError, "output must be new"):
            binding.stage(self.args)
        self.assertTrue(self.args.out.is_symlink())


class Public(Batch):
    @classmethod
    def setUpClass(cls):
        if CACHE is None:
            raise unittest.SkipTest("pass the offline extract.py cache for the pinned public tests")
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "extracted"
        with patch("sources.urlopen", side_effect=AssertionError("unexpected download")), \
                patch("subprocess.check_output", side_effect=AssertionError("unexpected curl")):
            cls.owners = extract.prepare(CACHE, cls.work)["owners"]
        cls.members = read(cls.work / "members.json")
        cls.part = CACHE / extract.PUBLIC / extract.PART
        cls.index = CACHE / extract.PUBLIC / "objects.parquet"

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def cli(self, expected):
        cmd = [sys.executable, "-B", binding.__file__]
        for name, path in vars(self.args).items():
            cmd.extend(["--" + name, path])
        run = subprocess.run(cmd, capture_output=True, text=True, umask=0)
        self.assertEqual(run.returncode, expected, run.stderr)
        self.assertFalse(run.stdout)
        self.assertNotIn("Traceback", run.stderr)
        if expected == 1:
            self.assertIn("gaps.json", run.stderr)

    def test_all_five_targets_and_both_gear_configurations(self):
        for cpv in self.owners:
            self.add(cpv)
        raw = read(self.link)
        raw.pop("response_files")
        raw["args"] = ["--output=" + raw["output"], "local.o"]
        save(self.link, raw)
        for i, config in enumerate(self.members[GEAR]["configurations"]):
            save(self.effective, dict(read(self.effective), USE=" ".join(reversed(config["use"].split()))))
            self.scan(*self.owners)
            out = self.args.out = self.root / f"bound-{i}"
            self.cli(0)
            for path in [out, *out.rglob("*")]:
                self.assertEqual(path.stat().st_mode & 0o777, 0o700 if path.is_dir() else 0o600)
            evidence = read(out / "evidence.json")
            gaps = read(out / "gaps.json")
            self.assertTrue(evidence["review_required"] and gaps["review_required"])
            self.assertTrue(gaps["snapshot_checked"])
            self.assertEqual(gaps["issues"], [])
            self.assertEqual(evidence["packages"].keys(), self.owners.keys())
            self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
            self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
            for name, digest in evidence["extractor_sha256"].items():
                self.assertEqual(sha((self.work / name).read_bytes()), digest)
            self.assertNotIn(b"fixture diagnostic", (out / "evidence.json").read_bytes())
            self.assertEqual(sum(map(len, gaps["unselected_code"].values())), 108)
            self.assertEqual(sum(len(o["upstream"]) for o in evidence["owners"].values()), 800)
            self.assertEqual(len(gaps["files"]), 16)
            for name, digest in gaps["files"].items():
                self.assertEqual(sha((out / "notice-stage" / name).read_bytes()), digest)
            for cpv, owner in self.owners.items():
                self.assertEqual(evidence["owners"][cpv], dict(owner, redistributable=False, restrict=""))
                self.assertIs(gaps["owners"][cpv]["redistributable"], False)
                for note in owner["exceptions"]:
                    self.assertTrue(any(note in warning for warning in gaps["warnings"]))
                self.assertEqual(gaps["unselected_code"][cpv], self.members[cpv]["unselected"])
                package = evidence["packages"][cpv]
                self.assertEqual(package["archive"]["sha256"], self.members[cpv]["sha256"])
                self.assertNotIn("role", next(iter(package["approved"].values())))
        self.cli(2)
        self.assertEqual(read(out / "gaps.json"), gaps)

    def test_renamed_libnotify_probe(self):
        source = self.members[GEAR]
        with tarfile.open(CACHE / extract.REV / source["archive"]) as archive:
            module = source["root"] + "/cmake_modules/FindNOTIFY.cmake"
            cmake = archive.extractfile(module).read()
        self.assertIn(b"TRY_COMPILE(HAVE_NOTIFY_0_7", cmake)
        self.assertIn(b"/cmake_modules/test_notify_0_7.c", cmake)
        raw = read(self.link)
        obj = "CMakeFiles/custom.dir/test_notify_0_7.c.o"
        raw["args"][2] = raw["inputs"][0]["path"] = obj
        del raw["env"]["EBUILD_PHASE"]
        save(self.link, raw)
        self.scan()
        self.assertEqual(len(self.rows), 1)
        with self.assertRaisesRegex(ValueError, "libnotify configure probe"):
            binding.stage(self.args)
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    def test_corruption_in_indexes_excerpts_and_texts(self):
        self.scan()
        owner = self.owners[GEAR]
        for name in ("owners.json", "members.json", "sources/" + owner["upstream"][0]["path"],
                     "sources/" + owner["texts"]["GPL-2"]["path"]):
            path = self.work / name
            data = path.read_bytes()
            try:
                path.write_bytes(data + b" ")
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "SHA-256"):
                    binding.stage(self.args)
                self.assertFalse(self.args.out.exists())
            finally:
                path.write_bytes(data)

    def test_pilot_and_reviewer_clis(self):
        import validate

        if not self.index.is_file() or not (self.part / "invocations.parquet").is_file():
            self.skipTest("also supply the full pilot and release objects.parquet in CACHE")
        counts = validate.validate(self.part, extract.PART_SUM, CACHE / extract.REV / "sources.parquet",
                                   self.index)
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        cases = validate.table(self.part, "invocations")
        self.assertEqual({row["cpv"] for row in cases},
                         {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        self.assertTrue({row["cpv"] for row in cases}.isdisjoint(self.owners))
        for row in cases:
            row["env"] = parse(row["env"])
            self.assertEqual(review_owners.dataset.case_id(row), row["case_id"])
            self.assertEqual(binding.output_path(row["args"]), row["output"])

        # Use only the shared inputs in a synthetic link. Keep both pilot
        # identities out of the five-target selection. Simulate collect.py's
        # omissions for the two generated loader configuration files.
        base = {r["cpv"]: r["flags"] for r in read(self.part / "base-recipes.json")}
        self.assertTrue(all("RESTRICT" not in flags for flags in base.values()))
        inst = dict(target=GEAR, packages=[dict(flags, cpv=c) for c, flags in base.items()], input_owners={})
        raw = read(self.link)
        shared = [i for i in cases[0]["inputs"] if i["owner"] in base]
        for item in shared:
            ref = {k: item[k] for k in ("path", "sha256", "size")}
            if item["real_path"]:
                ref["real"] = item["real_path"]
            if not item["path"].startswith("/etc/ld.so.conf"):
                inst["input_owners"][ref.get("real", ref["path"])] = item["owner"]
            raw["inputs"].append(ref)
        save(self.installed, inst)
        save(self.link, raw)
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py", "--cpv", GEAR,
                        "--captures", args.captures, "--release-objects", self.index,
                        "--out", args.draft], check=True)
        draft = read(args.draft)
        self.assertTrue(draft["release_matches"])
        self.select(draft)
        self.cli(1)
        gaps = read(args.out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {owner: [GEAR] for owner in base})
        self.assertEqual(sum("verify generator" in msg for msg in gaps["warnings"]), 2)
        digest = sha(self.link.read_bytes())
        for owner in base:
            self.assertCountEqual(gaps["uncovered"][owner], [
                [GEAR, digest, "inputs", i["path"]] for i in shared if i["owner"] == owner
            ])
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
    if sys.argv[1:] and not sys.argv[1].startswith("-"):
        CACHE = Path(sys.argv.pop(1))
    unittest.main()
