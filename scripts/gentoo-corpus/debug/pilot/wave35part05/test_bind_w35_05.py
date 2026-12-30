"""Offline wave 35 part 05 binding tests. See binding.md for public fixtures."""

import argparse
from contextlib import chdir
from copy import deepcopy
import csv
import importlib.util
import io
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
from pilot.wave35part05 import bind_captures as binder, extract
import review_owners
from review_owners import parse, sha

CACHE = None
PUBLIC = os.getenv("BIND_W35_05_PUBLIC")
EDITOR = "dev-util/editorconfig-geany-0.2.1"
HOME = "app-office/homebank-5.9.7"
SANE = "media-gfx/sane-backends-1.3.1-r2"
QTRACTOR = "media-sound/qtractor-1.6.0"
WM = "x11-wm/windowmaker-0.96.0-r1"
SHARED = "sys-libs/glibc-2.43-r7"
OTHER = "test/unrelated-1"
COMMON = "abi_x86_64 amd64 elibc_glibc kernel_linux"


def read(path):
    return parse(path.read_bytes())


def save(path, data):
    path.write_text(json.dumps(data, sort_keys=True) + "\n", encoding="utf-8")


def csv_bytes(rows, header=binder.HEADER):
    text = io.StringIO(newline="")
    csv.writer(text).writerows([header, *rows])
    return text.getvalue().encode()


class Batch(unittest.TestCase):
    """Synthetic ld-capture, collect and compile files. No private data."""

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name)
        self.args = argparse.Namespace(captures=root / "recaptured", draft=root / "draft.json",
                                       candidates=root / "candidates.csv", out=root / "bound")
        self.link = self.add(EDITOR)
        self.package = self.link.parents[2]
        self.installed = self.package / "records/installed.json"
        self.effective = self.package / "effective.json"

    def add(self, cpv, name="first", shared=False):
        folder = self.args.captures / cpv.replace("/", "__")
        links = folder / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        if not (folder / "effective.json").exists():
            target = extract.TARGETS.get(cpv, {"license": "MIT", "archives": {}})
            archives = " ".join(Path(p).name for p in reversed(target["archives"]))
            save(folder / "effective.json", dict(LICENSE=target["license"], RESTRICT="", A=archives,
                                                 CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe"))
            (folder / "status").write_text("0\n")
            (folder / "archives").write_text(archives + "\n")
            save(links.parent / "installed.json", dict(
                target=cpv, packages=[dict(cpv=SHARED, LICENSE="LGPL-2.1+")],
                input_owners={"/usr/lib64/libc.so.6": SHARED}, target_elf=[],
            ))
        inputs = [dict(path="./plugin.o", sha256="a" * 64, size=17)]
        if shared:
            inputs.append(dict(path="/lib64/libc.so.6", real="/usr/lib64/libc.so.6",
                               sha256="b" * 64, size=23))
        output = f"bin/{name},plugin.so"
        category, pf = cpv.split("/")
        record = dict(
            argv0="ld", args=["-o", output, "./plugin.o", "@./link.args"],
            cwd=f"/var/tmp/portage/{cpv}/work/{pf}", mode="bfd", flavor="bfd",
            env=dict(CATEGORY=category, PF=pf, EBUILD_PHASE="compile", LDEMULATION="elf_x86_64"),
            output=output, output_kind="dyn", output_sha256="d" * 64, output_size=1024,
            stderr="fixture diagnostic", depfile=True, exit=0, inputs=inputs,
            response_files=[dict(path="./link.args", sha256="c" * 64, size=7)],
        )
        path = links / (name + ".json")
        save(path, record)
        return path

    def scan(self, *targets):
        draft, inventory = review_owners.scan(self.args.captures, targets or [EDITOR])
        draft["release_matches"] = []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.select(draft)
        return draft

    def select(self, draft):
        self.rows = [[cpv, row["case_id"], digest, row["record"], row["output"]]
                     for cpv, pkg in draft["packages"].items()
                     for digest, row in pkg["candidates"].items()]
        self.args.candidates.write_bytes(csv_bytes(self.rows))


class Guards(Batch):
    def verify(self, rows=None):
        selected, _ = binder.selection(csv_bytes(self.rows if rows is None else rows))
        audit = {c: dict(archives=t["archives"], use=[COMMON]) for c, t in extract.TARGETS.items()}
        sources = {c: {"license": t["license"]} for c, t in extract.TARGETS.items()}
        return binder.bind(self.args.captures, read(self.args.draft), selected, sources, audit)

    def test_exact_csv(self):
        self.scan()
        row, = self.rows
        selected, outside = binder.selection(csv_bytes([row, [OTHER, *row[1:]]]))
        self.assertEqual(outside, 1)
        self.assertEqual(selected[EDITOR][row[3]], (row[1], row[2], "bin/first,plugin.so"))
        for raw in [csv_bytes([row], binder.HEADER[::-1]), csv_bytes([]), csv_bytes([row[:-1]]),
                    csv_bytes([row + [""]]), csv_bytes([row, row]), csv_bytes([[OTHER, *row[1:]]]),
                    csv_bytes([]) + b'"unfinished', csv_bytes([]) + b"\xff"]:
            with self.subTest(raw=raw), self.assertRaises((ValueError, csv.Error)):
                binder.selection(raw)
        for i, value in [(0, "dev-util/editorconfig-geany"), (1, "A" * 24), (1, "a" * 23),
                         (2, "b" * 63), (2, "G" * 64), (3, "../first.json"), (3, "dir/first.json"),
                         (3, r"dir\first.json"), (3, "/first.json"), (3, "first"), (4, ""), (4, "\0")]:
            with self.subTest(column=i, value=value), self.assertRaises(ValueError):
                binder.selection(csv_bytes([row[:i] + [value] + row[i+1:]]))

    def test_verbatim_identity_and_original_bytes(self):
        self.scan()
        self.verify()
        for i, value in enumerate([HOME, "1" * 24, "e" * 64, "missing.json", "first,plugin.so"]):
            row = self.rows[0].copy()
            row[i] = value
            with self.subTest(column=i), self.assertRaises((KeyError, ValueError, OSError)):
                self.verify([row])
        for path in (self.link, self.installed, self.effective):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.subTest(file=path.name), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.verify()
            path.write_bytes(raw)

    def test_same_case_distinct_bytes(self):
        save(self.link.with_name("again.json"), dict(read(self.link), seconds=0.5))
        self.scan()
        first, second = self.rows
        self.assertEqual(first[1], second[1])
        self.assertNotEqual(first[2], second[2])
        with self.assertRaisesRegex(ValueError, "duplicate selection"):
            self.verify()
        evidence, *_ = self.verify([second])
        self.assertEqual(list(evidence["packages"][EDITOR]["approved"]), [second[2]])

    def test_edited_draft_even_in_subset(self):
        self.add(OTHER)
        original = self.scan(EDITOR, OTHER)
        digest = self.rows[0][2]
        for scope, changes in [
            ("candidate", dict(case_id="0" * 24, record="other.json", output="other",
                               input_owners={}, inputs={}, evidence={}, role="shipped", owners_reviewed=True)),
            ("package", dict(approved={digest: {}}, cp="dev-util/other", excluded={"first.json": {}})),
            ("owner", dict(license="MIT", notices=["notice"], redistributable=True, missing_restrict={},
                           observations={}, restrictions_reviewed=True, notices_reviewed=True)),
        ]:
            for key, value in changes.items():
                draft = deepcopy(original)
                package = draft["packages"][EDITOR]
                row = {"candidate": package["candidates"][digest], "owner": draft["owners"][EDITOR],
                       "package": package}[scope]
                row[key] = value
                save(self.args.draft, draft)
                with self.subTest(scope=scope, key=key), self.assertRaises((ValueError, KeyError)):
                    self.verify()

    def test_invalid_link_in_fresh_draft(self):
        raw = read(self.link)
        local, = raw["inputs"]
        for changes in [
            dict(cpv=HOME), dict(cp="dev-util/other"), dict(env=dict(PF="other-1")),
            dict(cwd=raw["cwd"].replace(EDITOR, EDITOR + "0")), dict(case_id="1" * 24),
            dict(record="other.json"), dict(configuration="release"), dict(mode="lld"),
            dict(flavor="lld"), dict(argv0="ld.lld"), dict(depfile=False), dict(exit=1), dict(exit=False),
            dict(output_kind="rel"), dict(output_error="failed"), dict(output_size=True),
            dict(output_sha256="a" * 63), dict(args=["-o", "other", "@./link.args"]),
            dict(response_files=[]), dict(response_files=[dict(raw["response_files"][0], owner=SHARED)]),
            dict(input_owners={}), dict(inputs=[local, local]), dict(inputs=[dict(local, owner=SHARED)]),
            dict(inputs=[dict(local, path="/tmp/unknown.o")]), dict(inputs=[dict(local, size=False)]),
            dict(inputs=[dict(local, error="")]), dict(inputs=[dict(local, path=raw["output"])]),
            dict(inputs=[dict(local, path="/usr/lib64/libc.so.6")]),
            dict(inputs=[dict(local, real="relative.o")]),
            dict(args=raw["args"] + ["@second"], response_files=[
                dict(raw["response_files"][0], path="second"), *raw["response_files"]]),
            dict(inputs=[local, dict(local, path="plugin.o", sha256="f" * 64)]),
            dict(inputs=[local, dict(local, path="other.o", size=1)]),
        ]:
            with self.subTest(changes=changes):
                self.reject_record({**raw, **changes})

    def reject_record(self, record, error=None):
        save(self.link, record)
        self.scan()
        # Also try to select records the ownership scanner excluded up front.
        row = [EDITOR, review_owners.dataset.case_id(record), sha(self.link.read_bytes()),
               self.link.name, record["output"]]
        with self.assertRaisesRegex(ValueError, error or "."):
            self.verify([row])

    def test_probes_even_with_installed_build_id(self):
        save(self.installed, dict(read(self.installed), target_elf=[dict(output_build_id="1234")]))
        raw = dict(read(self.link), output_build_id="1234")
        for changes in [
            dict(output="conftest"), dict(output="cmTC_Ab123"), dict(output="a.out"),
            dict(output="//dev/null"), dict(output="dir/../meson-private/check"),
            dict(cwd=raw["cwd"] + "/CMakeFiles/CMakeScratch/link", output="/bin/tool"),
            dict(env={"EBUILD_PHASE": "configure"}), dict(ebuild_phase="configure"),
            dict(role="configure-probe"), dict(role="probe"),
        ]:
            with self.subTest(changes=changes):
                self.reject_record({**raw, **changes}, "configure probe")

    def test_metadata_and_terms(self):
        flags = read(self.effective)
        for changes in [
            dict(PF="wrong"), dict(CPV=HOME), dict(LICENSE="GPL-2"), dict(USE=COMMON + " test"),
            dict(A="other.tar"), dict(CFLAGS="-O0 -g -O3"), dict(CXXFLAGS="-O0 -g0"),
            dict(RESTRICT=None), dict(RESTRICT=" "), dict(RESTRICT="test? ( fetch )"),
            dict(RESTRICT="mirror"), dict(RESTRICT="bindist"),
        ]:
            save(self.effective, {**flags, **changes})
            self.scan()
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                self.verify()
        save(self.effective, flags)
        installed = read(self.installed)
        for old in [dict(LICENSE="MIT"), dict(LICENSE="GPL-2+", RESTRICT="test"),
                    dict(LICENSE="GPL-2+", RESTRICT="bindist")]:
            save(self.installed, dict(installed, packages=[dict(cpv=EDITOR, **old)]))
            self.scan()
            with self.subTest(old=old), self.assertRaisesRegex(ValueError, "conflicting installed"):
                self.verify()
        save(self.installed, installed)
        draft = self.scan()
        save(self.args.draft, dict(draft, snapshot="0" * 64))
        with self.assertRaisesRegex(ValueError, "snapshot"):
            self.verify()
        save(self.args.draft, draft)
        for file, bad in [("status", "1"), ("archives", "wrong.tar.gz")]:
            path = self.package / file
            before = path.read_bytes()
            path.write_text(bad)
            with self.subTest(file=file), self.assertRaises(ValueError):
                self.verify()
            path.write_bytes(before)

    def test_shared_owner_conflicts(self):
        self.add(EDITOR, shared=True)
        other = self.add(HOME, shared=True)
        shared = read(self.installed)
        shared["packages"][0]["RESTRICT"] = ""
        save(self.installed, shared)
        for fields in [dict(RESTRICT="test"), dict(RESTRICT="fetch"), dict(LICENSE="MIT")]:
            installed = read(other.parents[1] / "installed.json")
            installed["packages"] = [dict(shared["packages"][0], **fields)]
            save(other.parents[1] / "installed.json", installed)
            self.scan(EDITOR, HOME)
            with self.subTest(fields=fields), self.assertRaises(ValueError):
                self.verify()

    def test_unsafe_files_and_duplicate_keys(self):
        self.scan()
        sibling = self.link.with_name("sibling.json")
        sibling.symlink_to(self.link)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.verify()
        sibling.unlink()
        self.link.write_bytes(b'{"output":"other",' + self.link.read_bytes()[1:])
        self.rows[0][2] = sha(self.link.read_bytes())
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.verify()


class Pinned(Batch):
    @classmethod
    def setUpClass(cls):
        if CACHE is None:
            raise unittest.SkipTest("supply the offline wave35part05 cache")
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name) / "extracted"
        with patch("sources.urlopen", side_effect=AssertionError("source download")), \
             patch("subprocess.check_output", side_effect=AssertionError("pilot download")):
            cls.sources = extract.prepare(CACHE, cls.work)["owners"]
        cls.members = read(cls.work / "members.json")

    def setUp(self):
        super().setUp()
        self.args.work = self.work

    def cli(self, status):
        command = [sys.executable, "-B", binder.__file__]
        for key, value in vars(self.args).items():
            command.extend(["--" + key, str(value)])
        proc = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(proc.returncode, status, proc.stderr)
        self.assertEqual(proc.stdout, "")
        self.assertNotIn("Traceback", proc.stderr)
        if status == 1:
            self.assertIn("gaps.json", proc.stderr)

    def test_all_five_and_both_use_variants(self):
        self.assertEqual(set(self.sources), {HOME, EDITOR, SANE, QTRACTOR, WM})
        for name, digest in binder.EXTRACTOR.items():
            self.assertEqual(sha((self.work / name).read_bytes()), digest)
        for cpv, info in self.members.items():
            link = self.add(cpv)
            flags = link.parents[2] / "effective.json"
            use = " ".join(reversed(info["use"][0].split()))
            save(flags, dict(read(flags), USE=use, RESTRICT="test"))
            raw = read(link)
            del raw["response_files"]
            save(link, dict(raw, args=["--output=" + raw["output"], "./plugin.o"]))
        self.scan(*self.sources)
        self.cli(0)
        out = self.args.out
        self.assertTrue(all(path.stat().st_mode & 0o077 == 0 for path in [out, *out.rglob("*")]))
        evidence = read(out / "evidence.json")
        gaps = read(out / "gaps.json")
        self.assertEqual(set(evidence["packages"]), self.sources.keys())
        self.assertEqual(evidence["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(evidence["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        self.assertEqual(evidence["extractor_sha256"], binder.EXTRACTOR)
        self.assertEqual((evidence["public_revision"], evidence["part"], evidence["source_revision"]),
                         (extract.PILOT, extract.PART, extract.REV))
        self.assertTrue(evidence["review_required"] and gaps["review_required"] and gaps["snapshot_checked"])
        self.assertEqual(gaps["issues"], [])
        self.assertEqual(gaps["unselected_targets"], [])
        self.assertEqual(read(out / "base-recipes.json"), [])
        self.assertEqual(len(gaps["files"]), 21)
        for path, digest in gaps["files"].items():
            self.assertEqual(sha((out / "notice-stage" / path).read_bytes()), digest)
        for cpv, owner in self.sources.items():
            self.assertEqual(evidence["owners"][cpv], dict(owner, restrict="test", redistributable=False))
            self.assertFalse(gaps["owners"][cpv]["redistributable"])
            for note in owner["exceptions"]:
                self.assertTrue(any(note in warning for warning in gaps["warnings"]))
            for name, archive in self.members[cpv]["archives"].items():
                self.assertEqual(evidence["packages"][cpv]["archives"][name]["sha256"], archive["sha256"])
                for key in ("unselected", "no_terms_marker", "no_credit_marker"):
                    self.assertEqual(gaps["source_gaps"][cpv][name][key], archive[key])
        self.assertEqual(len(gaps["source_gaps"][WM]), 2)
        sane, = gaps["source_gaps"][SANE].values()
        self.assertIn("backend/st400.c", sane["sane_exception_markers"])
        self.cli(2)
        self.assertEqual(gaps, read(out / "gaps.json"))
        for cpv in (SANE, QTRACTOR):
            flags = self.args.captures / cpv.replace("/", "__") / "effective.json"
            save(flags, dict(read(flags), USE=self.members[cpv]["use"][1]))
        self.scan(SANE, QTRACTOR)
        self.args.out = self.root / "other-use"
        self.cli(0)

    def test_mixed_selection_preserves_each_unknown(self):
        shared = self.add(EDITOR, name="second", shared=True)
        self.add(EDITOR, name="unselected")
        home = self.add(HOME, shared=True)
        other = self.add(OTHER)
        # An older installed target and another build's glibc both have
        # explicit empty restrictions. Neither covers the missing fields.
        installed = read(self.installed)
        installed["packages"].append(dict(cpv=EDITOR, LICENSE="GPL-2+", RESTRICT=""))
        save(self.installed, installed)
        flags = read(self.effective)
        del flags["RESTRICT"]
        save(self.effective, flags)
        path = home.parents[1] / "installed.json"
        installed = read(path)
        installed["packages"][0]["RESTRICT"] = ""
        save(path, installed)
        self.scan(EDITOR, HOME, OTHER)
        self.args.candidates.write_bytes(csv_bytes([r for r in self.rows if r[3] != "unselected.json"]))
        other.parents[2].rename(self.root / "unavailable")
        self.cli(1)
        out = self.args.out
        gaps, evidence = read(out / "gaps.json"), read(out / "evidence.json")
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["outside_part_rows"], 1)
        self.assertEqual(gaps["unknown_restrict"], {EDITOR: [EDITOR], SHARED: [EDITOR]})
        self.assertEqual(gaps["shared_owners"], [SHARED])
        self.assertIn(f"{EDITOR}: unknown RESTRICT", gaps["issues"])
        self.assertIn(f"{SHARED}: unknown RESTRICT", gaps["issues"])
        self.assertIn(f"{SHARED}: missing upstream attribution", gaps["issues"])
        self.assertEqual(gaps["uncovered"][SHARED], [
            [target, sha(link.read_bytes()), "inputs", "/lib64/libc.so.6"]
            for target, link in [(HOME, home), (EDITOR, shared)]
        ])
        self.assertEqual(set(evidence["owners"]), {EDITOR, HOME, SHARED})
        self.assertEqual(set(evidence["packages"]), {EDITOR, HOME})
        self.assertFalse(any(o["redistributable"] for o in evidence["owners"].values()))
        self.assertNotIn("restrict", evidence["owners"][SHARED])
        self.assertNotIn("restrict", evidence["owners"][EDITOR])
        self.assertEqual(evidence["owners"][HOME]["restrict"], "")
        self.assertNotIn("RESTRICT", read(out / "base-recipes.json")[0]["flags"])
        flags = {r["cpv"]: r["effective"] for r in read(out / "recipes.json")}
        self.assertNotIn("RESTRICT", flags[EDITOR])
        self.assertNotIn("USE", flags[EDITOR])
        self.assertIn("no captured USE", " ".join(gaps["warnings"]))
        cases = evidence["packages"][EDITOR]["approved"]
        self.assertEqual(set(cases), {sha(link.read_bytes()) for link in (shared, self.link)})
        for row in cases.values():
            self.assertNotIn("role", row)
            self.assertNotIn("env", row)
            self.assertNotIn("stderr", row)
            self.assertEqual(row["input_owners"]["./link.args"], EDITOR)
            self.assertEqual(row["inputs"]["./link.args"], "c" * 64)
            self.assertEqual(row["response_files"], ["./link.args"])

    def test_shared_response_and_missing_output_argument(self):
        name = "/etc/generated.args"
        raw = read(self.link)
        raw["response_files"][0]["path"] = name
        save(self.link, dict(raw, args=["@" + name]))
        installed = read(self.installed)
        installed["input_owners"][name] = SHARED
        installed["packages"][0]["RESTRICT"] = ""
        save(self.installed, installed)
        self.scan()
        self.assertEqual(binder.stage(self.args), 1)
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["unknown_restrict"], {})
        self.assertEqual(gaps["uncovered"][SHARED],
                         [[EDITOR, sha(self.link.read_bytes()), "response_files", name]])
        self.assertIn("response file expansion", " ".join(gaps["warnings"]))

    @unittest.skipUnless(all(shutil.which(c) for c in ("gcc", "ld.bfd", "zstd")),
                         "requires gcc, ld.bfd and zstd")
    def test_gnu_link_through_capture_shim(self):
        # Exercise the real writer in scratch with a tiny local object.
        # Omit host loader configuration and inherit no build environment.
        spec = importlib.util.spec_from_file_location("shim", DEBUG.parent / "ld-capture.py")
        shim = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(shim)
        shim.MODE_FILE = self.root / "mode"
        shim.MODE_FILE.write_text("bfd")
        shim.OUTPUTS_ONLY_FILE = self.root / "outputs-only"
        shim.BFD = shutil.which("ld.bfd")
        shim.RECORDS = self.package / "records"
        shim.STORE = self.package / "store"
        shim.HCACHE = self.package / "hcache"
        shim.ld_so_conf_files = lambda: []
        (self.root / "link.args").write_text("-shared -o plugin.so ./plugin.o\n")
        subprocess.run(["gcc", "-O0", "-g", "-fPIC", "-x", "c", "-c", "-", "-o", "plugin.o"],
                       input=b"int sample(void) { return 42; }\n", cwd=self.root, check=True)
        with chdir(self.root), patch.object(sys, "argv", ["ld.bfd", "@./link.args"]), \
             patch.dict(os.environ, {"PATH": os.environ["PATH"]}, clear=True):
            self.assertEqual(shim.main(), 0)
        capture, = (shim.RECORDS / "links").glob("*.json")
        # Substitute the simulated Portage cwd before generating either digest.
        save(self.link, dict(read(capture), cwd=read(self.link)["cwd"]))
        self.scan()
        self.cli(0)
        cases = read(self.args.out / "evidence.json")["packages"][EDITOR]["approved"]
        row = cases[sha(self.link.read_bytes())]
        self.assertEqual(row["output_sha256"], sha((self.root / "plugin.so").read_bytes()))
        self.assertEqual(row["response_files"], ["./link.args"])
        self.assertEqual(row["inputs"], {name: sha((self.root / name).read_bytes())
                                         for name in ("./plugin.o", "./link.args")})

    def test_pins_and_transactional_failures(self):
        self.scan()
        owner = self.sources[EDITOR]
        for path in [self.work / "members.json", self.work / "owners.json",
                     self.work / "sources" / owner["upstream"][0]["path"],
                     self.work / "sources" / owner["texts"]["GPL-2"]["path"]]:
            raw = path.read_bytes()
            try:
                path.write_bytes(raw + b" ")
                with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                    binder.stage(self.args)
                self.assertFalse(self.args.out.exists())
            finally:
                path.write_bytes(raw)
        self.link.with_name("copy.json").write_bytes(self.link.read_bytes())
        self.cli(2)
        self.assertFalse(self.args.out.exists())
        self.args.out.symlink_to(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "output must be new"):
            binder.stage(self.args)
        self.assertTrue(self.args.out.is_symlink())

    def test_windowmaker_compile_observations(self):
        link = self.add(WM)
        flags = link.parents[2] / "effective.json"
        path = flags.with_name("archives")
        archives = path.read_text()
        path.write_text(archives * 2)
        self.scan(WM)
        self.cli(0)
        self.args.out = self.root / "rejected"
        path.write_text(archives + "WindowMaker-0.96.0.tar.gz\n")
        with self.assertRaisesRegex(ValueError, "inconsistent compile archives"):
            binder.stage(self.args)
        path.write_text(archives)
        save(flags, dict(read(flags), A="WindowMaker-0.96.0.tar.gz"))
        self.scan(WM)
        with self.assertRaisesRegex(ValueError, "source A mismatch"):
            binder.stage(self.args)
        self.assertFalse(self.args.out.exists())

    @unittest.skipUnless(PUBLIC, "set BIND_W35_05_PUBLIC to the public fixture directory")
    def test_pilot_and_reviewer_clis(self):
        import validate

        part = Path(PUBLIC) / "part-01"
        index = Path(PUBLIC) / "objects.parquet"
        self.assertEqual(validate.file_hash(index), validate.PINS["release_files"]["objects.parquet"])
        counts = validate.validate(part, extract.MANIFEST, CACHE / extract.REV / "sources.parquet")
        self.assertEqual(counts, dict(packages=2, cases=2, objects=20, direct=2))
        pilots = {row["cpv"] for row in read(part / "recipes.json")}
        self.assertEqual(pilots, {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        self.assertTrue(pilots.isdisjoint(self.sources))
        # Use only a shared input's public metadata in the synthetic fixture.
        # Neither pilot case is a capture of a wave 35 target.
        for row in validate.table(part, "invocations"):
            row["env"] = parse(row["env"])
            self.assertEqual(review_owners.dataset.case_id(row), row["case_id"])
            libc, = (i for i in row["inputs"] if i["path"] == "/lib64/libc.so.6")
            self.assertEqual(libc["owner"], SHARED)
        record = read(self.link)
        record["inputs"].append(dict(path=libc["path"], real="/usr/lib64/libc.so.6",
                                     size=libc["size"], sha256=libc["sha256"]))
        record["inputs"].append(dict(path="/etc/ld.so.conf", size=5, sha256="1" * 64))
        save(self.link, record)
        installed = read(self.installed)
        generator = "sys-apps/portage-3.0.83-r1"
        installed["packages"].append(dict(cpv=generator, LICENSE="GPL-2", RESTRICT="test"))
        save(self.installed, installed)
        args = self.args
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py", "--captures", args.captures,
                        "--cpv", EDITOR, "--release-objects", index, "--out", args.draft], check=True)
        draft = read(args.draft)
        self.assertEqual(draft["release_matches"], [libc["sha256"]])
        self.select(draft)
        self.cli(1)
        gaps = read(args.out / "gaps.json")
        self.assertIn("verify generator", " ".join(gaps["warnings"]))
        self.assertEqual(gaps["uncovered"][generator],
                         [[EDITOR, sha(self.link.read_bytes()), "inputs", "/etc/ld.so.conf"]])
        proc = subprocess.run([sys.executable, "-B", DEBUG / "review_notices.py",
                               "--captures", args.captures, "--sources", self.work / "sources",
                               "--recipes", args.out / "recipes.json",
                               "--base-recipes", args.out / "base-recipes.json",
                               "--evidence", args.out / "evidence.json",
                               "--out", self.root / "repeat"], capture_output=True)
        self.assertEqual(proc.returncode, 1, proc.stderr)
        repeated = parse(proc.stdout)
        for key in ("issues", "uncovered", "owners", "files", "review_required"):
            self.assertEqual(repeated[key], gaps[key])


if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        CACHE = Path(sys.argv.pop(1))
    unittest.main()
