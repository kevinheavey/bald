"""Offline binding checks. Pass the local extract.py cache for the real notices."""

import argparse
from copy import deepcopy
import csv
from itertools import product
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
from pilot.wave35part01 import bind_captures as binding, extract
from review_owners import parse, scan, sha

CACHE = None
TOOLS = "games-engines/scummvm-tools-2.7.0_p1-r1"
GST = "media-plugins/gst-plugins-libnice-0.1.24"
OTHER = "app-test/outside-1"
BASE = "sys-libs/glibc-2.43-r7"
GENERATOR = "sys-apps/portage-3.0.83-r1"


def read(path):
    return parse(path.read_bytes())


def save(path, value):
    path.write_text(json.dumps(value, sort_keys=True) + "\n", encoding="utf-8")


class Fixtures(unittest.TestCase):
    """Synthetic capture layouts. Only the source and public pilot tests use real data."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name).resolve()
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", out=root / "bound")
        self.link = self.add(TOOLS)
        self.installed = self.link.parents[1] / "installed.json"
        self.effective = self.link.parents[2] / "effective.json"

    def add(self, cpv, name="link", shared=False):
        root = self.args.captures / cpv.replace("/", "__")
        links = root / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (root / "effective.json").exists():
            spec = extract.TARGETS.get(cpv, dict(license="MIT", archives=[], use=[""]))
            files = [Path(a["file"]).name for a in spec["archives"]]
            save(root / "effective.json", dict(LICENSE=spec["license"], RESTRICT="",
                                               USE=spec["use"][-1], A=" ".join(reversed(files))))
            save(root / "records/installed.json", dict(
                target=cpv, target_distfiles=files, target_elf=[],
                input_owners={"/usr/lib64/libc.so": BASE},
                packages=[dict(cpv=BASE, LICENSE="LGPL-2.1+")],
            ))
            (root / "status").write_text("0\n")
        inputs = [dict(path="obj/main.o", sha256="a" * 64, size=48)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so", real="/usr/lib64/libc.so",
                               sha256="b" * 64, size=81))
        category, pf = cpv.split("/")
        output = "bin/" + name + ",one"
        path = links / (name + ".json")
        save(path, dict(
            argv0="ld", args=["-o", output, "@./args"], cwd=f"/var/tmp/portage/{cpv}/work",
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile", LD_RUN_PATH="/usr/lib64"),
            output=output, output_kind="dyn", output_size=99, output_sha256="f" * 64,
            mode="bfd", flavor="bfd", exit=0, depfile=True, inputs=inputs,
            response_files=[dict(path="./args", sha256="c" * 64, size=12)],
        ))
        return path

    def csv(self, rows, header=binding.HEADER):
        with self.args.candidates.open("w", encoding="utf-8", newline="") as stream:
            csv.writer(stream).writerows([header, *rows])

    def select(self, draft):
        self.rows = [[cpv, case["case_id"], digest, case["record"], case["output"]]
                     for cpv, package in draft["packages"].items()
                     for digest, case in package["candidates"].items()]
        self.csv(self.rows)

    def scan(self, *targets):
        draft, inventories = scan(self.args.captures, targets or [TOOLS])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventories], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.select(draft)
        return draft


class Captures(Fixtures):
    def verify(self):
        # Exercise the join without a cache. The staging tests below use the
        # original extractor and hashes, including the full source inventory.
        sources, members = {}, {}
        for cpv, spec in extract.TARGETS.items():
            sources[cpv] = dict(license=spec["license"])
            members[cpv] = dict(license=spec["license"], use=spec["use"], obligations=[],
                                archives={a["file"]: a for a in spec["archives"]},
                                unselected=[], source_only={})
        selected, _ = binding.selection(self.args.candidates.read_bytes())
        return binding.bind(self.args.captures, read(self.args.draft), selected, sources, members)

    def test_csv_and_exact_identity(self):
        self.scan()
        self.verify()
        row, = self.rows
        self.assertEqual(row[-1], "bin/link,one")
        for i, value in enumerate([TOOLS.removesuffix("-r1"), "0" * 24, "e" * 64,
                                   "other.json", "./" + row[-1]]):
            self.csv([row[:i] + [value] + row[i + 1:]])
            with self.subTest(column=i), self.assertRaises((ValueError, OSError)):
                self.verify()
        for rows in [
            [], [row, row], [row[:-1]], [row + ["extra"]], [[OTHER] + row[1:]],
            [[TOOLS, "A" * 24, *row[2:]]], [[*row[:2], "f" * 63, *row[3:]]],
            [row, ["bad", *row[1:]]],
            *[[[*row[:3], name, row[4]]] for name in ("../a.json", "d/a.json", "\\a.json", "a")],
        ]:
            self.csv(rows)
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                binding.selection(self.args.candidates.read_bytes())
        self.csv([row], binding.HEADER[::-1])
        with self.assertRaisesRegex(ValueError, "expected cpv"):
            self.verify()

    def test_case_id_does_not_select_raw_bytes(self):
        save(self.link.with_name("again.json"), dict(read(self.link), seconds=1.25))
        self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        with self.assertRaisesRegex(ValueError, "duplicate selection"):
            self.verify()
        self.csv([second])
        evidence = self.verify()[0]
        self.assertEqual(list(evidence["packages"][TOOLS]["approved"]), [second[2]])
        self.csv([[*second[:3], first[3], second[4]]])
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            self.verify()

    def test_raw_hashes_and_safe_files(self):
        self.scan()
        for path in (self.link, self.installed, self.effective):
            data = path.read_bytes()
            path.write_bytes(data + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.verify()
            path.write_bytes(data)
        sibling = self.link.with_name("other.json")
        sibling.symlink_to(self.link)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.verify()
        sibling.unlink()
        self.link.write_bytes(b'{"mode":"lld",' + self.link.read_bytes()[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        self.csv(self.rows)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.verify()

    def test_mixed_draft_rechecks_candidates_and_terms(self):
        other = self.add(OTHER)
        draft = self.scan(TOOLS, OTHER)
        other.parents[2].rename(self.root / "elsewhere")
        self.assertFalse(self.verify()[3]["snapshot_checked"])
        digest, = draft["packages"][TOOLS]["candidates"]
        for key, value in [
            ("input_owners", {"obj/main.o": BASE, "./args": TOOLS}),
            ("inputs", {"obj/main.o": "a" * 64}), ("evidence", {}), ("record", "other.json"),
            ("case_id", "f" * 24), ("role", "shipped"), ("owners_reviewed", True),
        ]:
            edited = deepcopy(draft)
            edited["packages"][TOOLS]["candidates"][digest][key] = value
            save(self.args.draft, edited)
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "edited candidate"):
                self.verify()
        for key, value in [("observations", {TOOLS: {}}), ("missing_restrict", {TOOLS: ""}),
                           ("redistributable", True), ("notices_reviewed", True)]:
            edited = deepcopy(draft)
            edited["owners"][TOOLS][key] = value
            save(self.args.draft, edited)
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.verify()
        draft["packages"][TOOLS]["approved"][digest] = {}
        save(self.args.draft, draft)
        with self.assertRaisesRegex(ValueError, "original ownership draft"):
            self.verify()

    def test_probes_and_ineligible_links(self):
        raw = read(self.link)
        for changes in [
            dict(output="conftest"), dict(output="cmTC_BEEF"), dict(output="./a.out"),
            dict(output="/dev/./null"), dict(env={"EBUILD_PHASE": "configure"}),
            dict(cwd=raw["cwd"] + "/meson-private", output="/tmp/tool"),
            dict(role="configure-probe"), dict(ebuild_phase="configure"),
            dict(mode="lld"), dict(exit=1), dict(exit=False), dict(depfile=False),
            dict(output_kind="rel"), dict(output_size=True), dict(output_error="missing"),
            dict(cwd=f"/var/tmp/portage/{TOOLS}0/work"), dict(env={"PF": "other-1"}),
            dict(cpv=GST), dict(case_id="1" * 24), dict(record="different.json"),
            dict(env={"LD_RUN_PATH": False}), dict(args=["-o", "other", "@./args"]),
        ]:
            record = {**raw, **changes}
            if "output" in changes:
                record["args"] = ["-o", record["output"], "@./args"]
            save(self.link, record)
            self.scan()
            # Force even excluded records into the CSV with their real digest.
            if not self.rows:
                self.csv([[TOOLS, binding.check_capture.case_id(record), sha(self.link.read_bytes()),
                           self.link.name, record["output"]]])
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()

    def test_inputs_and_responses(self):
        raw = read(self.link)
        item, = raw["inputs"]
        rsp, = raw["response_files"]
        for changes in [
            dict(inputs=[item, item]), dict(inputs=[dict(item, owner=BASE)]),
            dict(inputs=[dict(item, path="/tmp/unknown.o")]), dict(input_owners={}),
            dict(inputs=[dict(item, size=False)]), dict(inputs=[dict(item, real="relative")]),
            dict(inputs=[dict(item, path=raw["output"])]),
            dict(inputs=[item, dict(item, path="./obj/main.o", sha256="f" * 64)]),
            dict(inputs=[dict(item, path="/lib64/libc.so", real="/usr/lib64/libc.so")]),
            dict(response_files=[]), dict(response_files=[dict(rsp, owner=BASE)]),
            dict(response_files=[dict(rsp, sha256=item["sha256"])]),
            dict(args=raw["args"] + ["@more"], response_files=[dict(rsp, path="more"), rsp]),
        ]:
            save(self.link, {**raw, **changes})
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()
        self.add(TOOLS, shared=True)
        installed = read(self.installed)
        installed["input_owners"]["/lib64/libc.so"] = TOOLS
        save(self.installed, installed)
        self.scan()
        with self.assertRaisesRegex(ValueError, "conflicting owner"):
            self.verify()

    def test_effective_metadata_and_snapshot(self):
        original = read(self.effective)
        for changes in [
            dict(LICENSE="GPL-3+"), dict(USE=original["USE"] + " test"), dict(PF="other-1"),
            dict(A=original["A"].split()[0]), dict(A=original["A"] + " extra.tar"),
            dict(RESTRICT=None), dict(RESTRICT="   "),
            *[dict(RESTRICT=f"flag? ( {r} )") for r in ("fetch", "mirror", "bindist")],
        ]:
            save(self.effective, {**original, **changes})
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()
        save(self.effective, original)
        draft = self.scan()
        save(self.args.draft, dict(draft, snapshot="1" * 64))
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.verify()
        save(self.args.draft, draft)
        (self.effective.parent / "status").write_text("1\n")
        with self.assertRaisesRegex(ValueError, "failed build"):
            self.verify()

    def test_installed_metadata(self):
        self.add(TOOLS, shared=True)
        original = read(self.installed)
        target = dict(cpv=TOOLS, LICENSE=read(self.effective)["LICENSE"])
        for changes in (dict(LICENSE="MIT"), dict(RESTRICT="test"), dict(RESTRICT="bindist")):
            save(self.installed, dict(original, packages=[*original["packages"], target | changes]))
            self.scan()
            with self.subTest(changes=changes), self.assertRaisesRegex(ValueError, "conflicting"):
                self.verify()
        for restrict in ("fetch", "mirror", "flag? ( bindist )", None):
            data = deepcopy(original)
            data["packages"][0]["RESTRICT"] = restrict
            save(self.installed, data)
            self.scan()
            with self.subTest(restrict=restrict), self.assertRaisesRegex(ValueError, "RESTRICT"):
                self.verify()
        save(self.installed, dict(original, target_distfiles=["other.tar"]))
        draft = self.scan()
        with self.assertRaisesRegex(ValueError, "distfiles"):
            self.verify()
        save(self.installed, dict(original, target=GST))
        draft["packages"][TOOLS]["installed_sha256"] = sha(self.installed.read_bytes())
        save(self.args.draft, draft)
        with self.assertRaisesRegex(ValueError, "installed metadata"):
            self.verify()

    def test_shared_restrictions_do_not_fill_gaps(self):
        self.add(TOOLS, shared=True)
        other = self.add(GST, shared=True).parents[1] / "installed.json"
        blocked = ("mirror", "bindist", "flag? ( fetch )")
        for pair in product((None, "", "test", "userpriv", *blocked), repeat=2):
            with self.subTest(restrict=pair):
                for path, value in zip((self.installed, other), pair):
                    inst = read(path)
                    package = inst["packages"][0]
                    if value is None:
                        package.pop("RESTRICT", None)
                    else:
                        package["RESTRICT"] = value
                    save(path, inst)
                self.scan(TOOLS, GST)
                if any(v in blocked for v in pair) or (None not in pair and pair[0] != pair[1]):
                    with self.assertRaisesRegex(ValueError, "blocked|conflicting installed"):
                        self.verify()
                    continue
                evidence, _, base, gaps, _ = self.verify()
                missing = []
                for cpv, value in zip((TOOLS, GST), pair):
                    observation = evidence["packages"][cpv]["observations"][BASE]
                    self.assertEqual(observation["restrict"], value)
                    if value is None:
                        missing.append(cpv)
                if missing:
                    self.assertEqual(gaps["unknown_restrict"], {BASE: missing})
                    self.assertNotIn("restrict", evidence["owners"][BASE])
                    self.assertNotIn("RESTRICT", base[0]["flags"])
                else:
                    self.assertEqual(gaps["unknown_restrict"], {})
                    self.assertEqual(evidence["owners"][BASE]["restrict"], pair[0])
                    self.assertEqual(base[0]["flags"]["RESTRICT"], pair[0])


class Offline(Fixtures):
    @classmethod
    def setUpClass(cls):
        if CACHE is None:
            raise unittest.SkipTest("pass the populated extract.py cache for source checks")
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "extracted"
        with patch("sources.urlopen", side_effect=AssertionError("network")), \
                patch("subprocess.check_output", side_effect=AssertionError("curl")):
            cls.owners = extract.prepare(CACHE, cls.work)["owners"]
        cls.members = read(cls.work / "members.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def cli(self, expected):
        command = [sys.executable, "-B", binding.__file__]
        for name, path in vars(self.args).items():
            command.extend(["--" + name, path])
        proc = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(proc.returncode, expected, proc.stderr)
        self.assertEqual(proc.stdout, "")
        self.assertNotIn("Traceback", proc.stderr)
        if expected == 1:
            self.assertIn("gaps.json", proc.stderr)

    def test_all_targets_and_private_output(self):
        record = read(self.link)
        record.pop("response_files")
        record["args"] = ["--output=" + record["output"], "obj/main.o"]
        save(self.link, record)
        for cpv in self.owners.keys() - {TOOLS}:
            self.add(cpv)
        self.scan(*self.owners)
        self.cli(0)
        out = self.args.out
        evidence, gaps = read(out / "evidence.json"), read(out / "gaps.json")
        self.assertEqual(set(evidence["packages"]), set(self.owners))
        self.assertTrue(evidence["review_required"] and gaps["review_required"])
        self.assertTrue(gaps["snapshot_checked"])
        self.assertEqual(gaps["issues"], [])
        self.assertEqual(gaps["unselected_targets"], [])
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        for name, digest in evidence["extractor_sha256"].items():
            self.assertEqual(digest, sha((self.work / name).read_bytes()))
        for cpv, info in self.owners.items():
            self.assertEqual(evidence["owners"][cpv], dict(info, restrict="", redistributable=False))
            self.assertIs(gaps["owners"][cpv]["redistributable"], False)
            audit = self.members[cpv]
            self.assertEqual(evidence["packages"][cpv]["archives"], audit["archives"])
            source = gaps["source_gaps"][cpv]
            self.assertEqual(source["unselected"], audit["unselected"])
            self.assertEqual(source["source_only"], sorted(audit["source_only"]))
            self.assertEqual(source["obligations"], audit["obligations"])
            for token, item in info["texts"].items():
                self.assertEqual(gaps["files"][f"notices/{token}.txt"], item["sha256"])
            pieces = [cpv.encode(), info["license"].encode()]
            for item in info["upstream"]:
                path = self.work / "sources" / item["path"]
                pieces.extend([path.name.encode(), path.read_bytes()])
            notice = out / "notice-stage/notices" / (cpv.replace("/", "__") + ".txt")
            self.assertEqual(notice.read_bytes(), b"\n\n".join(pieces))
        for path, digest in gaps["files"].items():
            self.assertEqual(sha((out / "notice-stage" / path).read_bytes()), digest)
        for path in [out, *out.rglob("*")]:
            self.assertEqual(path.stat().st_mode & 0o777, 0o700 if path.is_dir() else 0o600)
        self.cli(2)
        self.assertEqual(gaps, read(out / "gaps.json"))

    def test_all_indexed_use_variants(self):
        for cpv, audit in self.members.items():
            effective = self.add(cpv).parents[2] / "effective.json"
            for use in audit["use"]:
                save(effective, dict(read(effective), USE=" ".join(reversed(use.split()))))
                draft = self.scan(cpv)
                with self.subTest(cpv=cpv, use=use):
                    binding.metadata(effective.parent, cpv, draft["packages"][cpv], audit, [])

    def test_missing_effective_restrict_is_unknown(self):
        license = self.owners[TOOLS]["license"]
        save(self.effective, dict(LICENSE=license))
        (self.effective.parent / "status").unlink()
        inst = read(self.installed)
        inst["packages"].append(dict(cpv=TOOLS, LICENSE=license, RESTRICT=""))
        save(self.installed, inst)
        self.scan()
        self.cli(1)
        out = self.args.out
        self.assertEqual(read(out / "recipes.json"), [dict(cpv=TOOLS, effective={"LICENSE": license})])
        self.assertNotIn("restrict", read(out / "evidence.json")["owners"][TOOLS])
        gaps = read(out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {TOOLS: [TOOLS]})
        self.assertEqual(gaps["issues"], [f"{TOOLS}: unknown RESTRICT"])
        self.assertEqual({item[-1] for item in gaps["uncovered"][TOOLS]}, {"obj/main.o", "./args"})
        self.assertIn(f"{TOOLS}: no build status", gaps["warnings"])
        for key in ("A", "USE"):
            self.assertIn(f"{TOOLS}: no captured {key} to compare with source", gaps["warnings"])

    def test_libnice_archive_does_not_transfer_plugin_notices(self):
        library = "net-libs/libnice-0.1.24"
        archive, = self.members[GST]["archives"]
        release = extract.Release(CACHE, offline=True)
        plugin, shared = (release.sources[cpv, archive] for cpv in (GST, library))
        for key in ("sha256", "license"):
            self.assertEqual(plugin[key], shared[key])
        link = self.add(GST)
        path = "/usr/lib64/libnice.so"
        installed = link.parents[1] / "installed.json"
        data = read(installed)
        data["packages"].append(dict(cpv=library, LICENSE=shared["license"], RESTRICT=""))
        data["input_owners"][path] = library
        save(installed, data)
        raw = read(link)
        raw["inputs"].append(dict(path=path, sha256="d" * 64, size=64))
        save(link, raw)
        self.scan(GST)
        self.assertEqual(binding.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        owners = read(self.args.out / "evidence.json")["owners"]
        self.assertEqual(owners[GST]["upstream"], self.owners[GST]["upstream"])
        self.assertNotIn("upstream", owners[library])
        self.assertEqual(gaps["unknown_restrict"], {})
        self.assertEqual(gaps["shared_owners"], [library])
        self.assertIn(f"{library}: missing upstream attribution", gaps["issues"])
        self.assertEqual(gaps["uncovered"][library], [[GST, self.rows[0][2], "inputs", path]])

    def test_subset_and_shared_response(self):
        rsp = "/usr/lib64/libc.args"
        raw = read(self.link)
        raw["args"] = ["@" + rsp]
        raw["response_files"][0]["path"] = rsp
        save(self.link, raw)
        inst = read(self.installed)
        inst["input_owners"][rsp] = BASE
        save(self.installed, inst)
        self.add(TOOLS, "second", shared=True)
        self.add(TOOLS, "omit")
        other = self.add(OTHER)
        self.scan(TOOLS, OTHER)
        self.csv([row for row in reversed(self.rows) if row[3] != "omit.json"])
        other.parents[2].rename(self.root / "not-in-batch")
        self.cli(1)
        out = self.args.out
        evidence = read(out / "evidence.json")
        gaps = read(out / "gaps.json")
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertEqual(gaps["unselected_targets"], sorted(self.owners.keys() - {TOOLS}))
        self.assertEqual(gaps["shared_owners"], [BASE])
        self.assertEqual(gaps["unknown_restrict"], {BASE: [TOOLS]})
        self.assertIn(f"{BASE}: missing upstream attribution", gaps["issues"])
        self.assertIn(f"{BASE}: unknown RESTRICT", gaps["issues"])
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        digest = sha(self.link.read_bytes())
        second = sha(self.link.with_name("second.json").read_bytes())
        self.assertCountEqual(gaps["uncovered"][BASE], [
            [TOOLS, digest, "response_files", rsp], [TOOLS, second, "inputs", "/lib64/libc.so"],
        ])
        self.assertEqual(set(evidence["packages"]), {TOOLS})
        cases = evidence["packages"][TOOLS]["approved"]
        self.assertEqual(set(cases), {digest, second})
        self.assertEqual(cases[digest]["response_files"], [rsp])
        self.assertEqual(cases[digest]["input_owners"], {"obj/main.o": TOOLS, rsp: BASE})
        self.assertEqual(cases[digest]["inputs"][rsp], "c" * 64)
        self.assertNotIn("role", cases[digest])

    def test_changed_extraction_and_duplicate_capture_leave_no_output(self):
        self.scan()
        work = self.args.work = self.root / "copy"
        shutil.copytree(self.work, work)
        info = self.owners[TOOLS]
        supplemental = next(iter(self.members[TOOLS]["source_only"].values()))
        items = [info["upstream"][0], info["texts"]["MIT"], next(iter(supplemental.values()))]
        for path in [work / "owners.json", work / "members.json",
                     *(work / "sources" / item["path"] for item in items)]:
            data = path.read_bytes()
            path.write_bytes(data + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                binding.stage(self.args)
            self.assertFalse(self.args.out.exists())
            path.write_bytes(data)
        shutil.copyfile(self.link, self.link.with_name("copy.json"))
        self.cli(2)
        self.assertFalse(self.args.out.exists())

    def check_pilot_link(self, row, effective, base, sizes):
        # The public table combines both input groups and omits some raw
        # fields. Reconstruct a fixture under its own CPV and hash it afresh.
        cpv = row["cpv"]
        root = self.args.captures / cpv.replace("/", "__")
        link = root / "records/links-bfd/pilot.json"
        link.parent.mkdir(parents=True)
        raw = {k: row[k] for k in ("argv0", "args", "cwd", "flavor", "exit", "output",
                                   "output_sha256", "output_size", "output_kind", "output_build_id")}
        raw.update(env=dict(parse(row["env"]), EBUILD_PHASE=row["ebuild_phase"]), depfile=True,
                   mode="bfd", inputs=[], response_files=[])
        installed = dict(target=cpv, input_owners={},
                         packages=[dict(cpv=c, **flags) for c, flags in base.items()])
        for item in row["inputs"]:
            arg = {k: item[k] for k in ("path", "sha256", "size")}
            if item["real_path"]:
                arg["real"] = item["real_path"]
            raw["response_files" if item["response_file"] else "inputs"].append(arg)
            # Leave generated configuration files to the reviewer's hints.
            if item["owner"] != cpv and not item["path"].startswith("/etc/ld.so.conf"):
                installed["input_owners"][item["path"]] = item["owner"]
        save(link, raw)
        save(root / "records/installed.json", installed)
        save(root / "effective.json", effective)
        draft, inventory = scan(self.args.captures, [cpv])
        digest = sha(link.read_bytes())
        rows = {link.name: (row["case_id"], digest, row["output"])}
        cases = binding.links(root, draft["packages"][cpv], rows, installed, inventory[cpv], sizes, [])
        self.assertEqual(cases[digest]["input_owners"], {i["path"]: i["owner"] for i in row["inputs"]})
        self.select(draft)
        with self.assertRaisesRegex(ValueError, "no wave35part01 candidates"):
            binding.selection(self.args.candidates.read_bytes())

    @unittest.skipUnless(os.getenv("BIND_W35_01_OBJECTS"), "requires complete pilot and root objects")
    def test_pilot_and_reviewer_clis(self):
        import validate

        pilot = CACHE / extract.PUBLIC / extract.PART
        objects = Path(os.environ["BIND_W35_01_OBJECTS"])
        stats = validate.validate(pilot, extract.PART_SUM, CACHE / extract.REV / "sources.parquet", objects)
        self.assertEqual(stats, dict(packages=2, cases=2, objects=20, direct=2))
        targets = {r["cpv"]: r["effective"] for r in read(pilot / "recipes.json")}
        base = {r["cpv"]: r["flags"] for r in read(pilot / "base-recipes.json")}
        self.assertEqual(set(targets), {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        self.assertTrue((targets.keys() | base.keys()).isdisjoint(self.owners))
        self.assertTrue(all("RESTRICT" not in flags for flags in base.values()))
        sizes = {}
        for row in validate.table(pilot, "invocations"):
            self.check_pilot_link(row, targets[row["cpv"]], base, sizes)
        self.assertEqual(len(sizes), stats["objects"])
        for token in ("BSD", "GPL-2", "GPL-3", "LGPL-2.1", "LGPL-3"):
            text = self.work / "sources/wave35part01/gentoo/licenses" / token
            self.assertEqual(text.read_bytes(), (pilot / f"notices/{token}.txt").read_bytes())

        # Use the published installed fields in a synthetic case. Neither
        # published case is reassigned to a wave 35 target.
        inst = read(self.installed)
        inst["packages"] = [dict(cpv=cpv, **flags) for cpv, flags in base.items()]
        save(self.installed, inst)
        raw = read(self.link)
        raw["inputs"].append(dict(path="/etc/ld.so.conf", size=17, sha256="d" * 64))
        save(self.link, raw)
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py", "--cpv", TOOLS,
                        "--captures", args.captures, "--out", args.draft,
                        "--release-objects", objects], check=True)
        self.select(read(args.draft))
        self.cli(1)
        gaps = read(args.out / "gaps.json")
        self.assertIn("verify generator", " ".join(gaps["warnings"]))
        self.assertEqual(gaps["unknown_restrict"], {GENERATOR: [TOOLS]})
        self.assertEqual(gaps["uncovered"][GENERATOR],
                         [[TOOLS, self.rows[0][2], "inputs", "/etc/ld.so.conf"]])
        repeat = subprocess.run([sys.executable, "-B", DEBUG / "review_notices.py",
                                 "--captures", args.captures, "--sources", self.work / "sources",
                                 "--recipes", args.out / "recipes.json",
                                 "--base-recipes", args.out / "base-recipes.json",
                                 "--evidence", args.out / "evidence.json",
                                 "--out", self.root / "repeat"], capture_output=True)
        self.assertEqual(repeat.returncode, 1, repeat.stderr)
        result = parse(repeat.stdout)
        for key in ("issues", "files", "owners", "uncovered", "review_required"):
            self.assertEqual(gaps[key], result[key])


if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        CACHE = Path(sys.argv.pop(1))
    unittest.main()
