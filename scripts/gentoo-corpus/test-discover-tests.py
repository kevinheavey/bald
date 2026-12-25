#!/usr/bin/env python3
"""Exercise the upstream selector against tiny synthetic build and package records."""
import hashlib
import io
import json
from pathlib import Path
import runpy
import tarfile
import tempfile
from types import SimpleNamespace
from unittest.mock import patch
import unittest
import zipfile

HERE = Path(__file__).resolve().parent
SCAN = runpy.run_path(str(HERE / "discover-tests.py"))
RUN = runpy.run_path(str(HERE / "run-tests.py"))
from suite_selection import has_tests, read_upstream, restricted, selection  # noqa: E402


class Candidates(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.cpv = "app-test/foo-1.0"
        self.cp = "app-test/foo"

    def test_tests_disabled_independent_of_discovery(self):
        confirmed = {self.cpv: "linked"}
        for r in ("test", "mirror test", "foo? ( test )", "bindist test? ( test )"):
            meta = {"RESTRICT": r, "IUSE": "+test", "DEFINED_PHASES": "compile test"}
            self.assertTrue(restricted(meta))
            self.assertFalse(has_tests(meta))
            self.assertIsNone(selection(meta, self.cpv, confirmed))
        self.assertTrue(has_tests({"RESTRICT": "!test? ( test )", "IUSE": "-test examples"}))
        self.assertTrue(has_tests({"DEFINED_PHASES": "compile test"}))
        self.assertEqual(selection({}, self.cpv, confirmed), "linked")
        self.assertIsNone(selection({}, "app-test/foo-1.1", confirmed))

    def test_candidates_require_a_build_and_installed_output(self):
        args = SimpleNamespace(full=self.root, root=self.root, packages=[self.cp])
        pkg = self.root / "pkgs/app-test__foo"
        (pkg / "records").mkdir(parents=True)
        meta = self.root / RUN["rb"].BASE_DIR / "var/db/repos/gentoo/metadata/md5-cache" / self.cpv
        meta.parent.mkdir(parents=True)
        meta.write_text("DEFINED_PHASES=compile install\n")
        row = dict(cp=self.cp, cpv=self.cpv, lld_exit=0, links_lld=5, keyword="amd64")
        (pkg / "done.json").write_text(json.dumps(row))
        installed = pkg / "records/installed.json"
        installed.write_text('{"target_elf": ["foo"]}')
        args.upstream = self.root / "index"
        args.upstream.write_text(json.dumps(dict(cpv=self.cpv, evidence="make-target")))
        self.assertEqual(RUN["candidates"](args), [])
        args.include_make_targets = True
        self.assertEqual(RUN["candidates"](args)[0]["test_selection"], "make-target")
        args.upstream.write_text(json.dumps(dict(cpv=self.cpv, evidence="linked")))
        args.include_make_targets = False
        self.assertEqual(RUN["candidates"](args)[0]["test_selection"], "linked")
        installed.write_text('{"target_elf": []}')
        self.assertEqual(RUN["candidates"](args), [])
        installed.write_text('{"target_elf": ["foo"]}')
        (pkg / "done.json").write_text(json.dumps({**row, "lld_exit": 1}))
        self.assertEqual(RUN["candidates"](args), [])

    def test_test_path_hint_is_separate_and_optional(self):
        hint = SCAN["with_link_hint"]
        job = (self.cp, self.cpv, {"check"})
        status, row = hint(job, ("no marker found", None))
        self.assertEqual(status, "link-hint")
        self.assertEqual(row["matched_names"], [])
        self.assertEqual(row["link_names"], ["check"])
        p = self.root / "index"
        p.write_text(json.dumps(row))
        self.assertEqual(read_upstream(p, include_make=True), {})
        self.assertEqual(read_upstream(p, include_links=True), {self.cpv: "link-hint"})
        for why in ("metadata or restriction", "unverified archive", "unreadable archive"):
            self.assertEqual(hint(job, (why, None)), (why, None))

    def test_invalid_index(self):
        p = self.root / "index"
        p.write_text(json.dumps(dict(cpv=self.cpv, evidence="unknown")))
        with self.assertRaises(ValueError):
            read_upstream(p)
        p.write_text((json.dumps(dict(cpv=self.cpv, evidence="linked")) + "\n") * 2)
        with self.assertRaises(ValueError):
            read_upstream(p)

        p.write_text((json.dumps(dict(cpv=self.cpv, evidence="make-target")) + "\n") * 2)
        with self.assertRaises(ValueError):
            read_upstream(p)

    def test_plan_and_resume(self):
        path = self.root / "sample.jsonl"
        rows = [dict(cp=f"x/foo{n}", cpv=f"x/foo{n}-1", links=n, build_system="cmake") for n in range(273)]
        args = SimpleNamespace(packages=None, all=False, seed=2, sample=None, upstream=None)
        select = RUN["select_rows"]
        with patch.dict(select.__globals__, {"candidates": lambda a: [r.copy() for r in rows]}):
            planned = select(args, None)
            self.assertEqual(len(planned), 250)
            self.assertEqual(select(args, None), planned)
            args.all = True
            self.assertEqual(len(select(args, None)), 273)
            args.all = False
            args.packages = ["x/foo5", "x/foo2"]
            selected = select(args, None)
            self.assertEqual([r["cp"] for r in selected], args.packages)
            self.assertFalse(path.exists())
            path.write_text("".join(json.dumps(r) + "\n" for r in selected))
            self.assertEqual(select(args, path), selected)
            args.packages = ["x/missing"]
            with self.assertRaisesRegex(ValueError, "ineligible"):
                select(args, None)
            args.packages = None
            self.assertEqual(select(args, path), selected)
            args.all = True
            with self.assertRaisesRegex(ValueError, "different package list"):
                select(args, path)

    def test_additional_cache_and_all_digests(self):
        other = self.root / "cache"
        other.mkdir()
        src = other / "foo.tar.gz"
        src.write_bytes(b"abc")
        meta = {"SRC_URI": "https://example.invalid/foo.tar.gz"}
        self.assertEqual(SCAN["source"](meta, [self.root, other], 4), src)
        (self.root / "bar.tar.gz").write_bytes(b"abc")
        meta["SRC_URI"] += " https://example.invalid/bar.tar.gz"
        self.assertIsNone(SCAN["source"](meta, [self.root, other], 4))
        manifest = self.root / "Manifest"
        line = "DIST foo.tar.gz 3 SHA512 " + hashlib.sha512(b"abc").hexdigest() + " BLAKE2B "
        manifest.write_text(line + hashlib.blake2b(b"abc").hexdigest())
        self.assertTrue(SCAN["verified"](src, manifest))
        manifest.write_text(line + "0" * 128)
        self.assertFalse(SCAN["verified"](src, manifest))

    def test_automake(self):
        names = SCAN["test_names"]("TESTS = $(a) \\\n  beta$(EXEEXT)\na = first $(b)\nb = $(a)\nTESTS += more\n")
        self.assertEqual(names, {"first", "beta", "more"})

    def test_no_extraction_or_bundled_suite(self):
        p = self.root / "x.zip"
        with zipfile.ZipFile(p, "w") as archive:
            archive.writestr("a/vendor/lib/Makefile.am", "TESTS = vendor\n")
            archive.writestr("a/tests/meson.build", "# test('foo', bar)\n")
            archive.writestr("a/Makefile", "check:\n\t@echo testing\n")
        self.assertEqual(SCAN["inspect"](p, {"vendor"}), (set(), set(), True))
        self.assertEqual(list(self.root.iterdir()), [p])

    def test_go_modules_and_dependency_archives(self):
        main = self.root / "foo.tar.gz"
        with zipfile.ZipFile(self.root / "foo.zip", "w") as z:
            fn = "func TestRow(t *testing.T) {}\n"
            for folder in ("project", "project/pkg", "project/pkg/sub", "project/vendor/code",
                           "project/testdata", "project/third_party", "other/sub/folder"):
                z.writestr(folder + "/a_test.go", fn)
            z.writestr("project/pkg/examples_test.go", "// " + fn + "func Testmain(t *testing.T) {}\n")
            z.writestr("project/go.mod", "module example.org/project\n")
            z.writestr("project/pkg/sub/go.mod", "module example.org/sub\n")
        self.assertEqual(SCAN["go_tests"](self.root / "foo.zip"), 2)
        main.write_bytes(b"main")
        (self.root / "foo-deps.tar.xz").write_bytes(b"deps")
        meta = {"SRC_URI": "https://example.invalid/foo.tar.gz https://example.invalid/foo-deps.tar.xz"}
        self.assertIsNone(SCAN["source"](meta, self.root, 10))
        self.assertEqual(SCAN["source"](meta, self.root, 10, go=True), main)
        meta["SRC_URI"] += " https://example.invalid/missing.tar.gz"
        self.assertIsNone(SCAN["source"](meta, self.root, 10, go=True))

    def test_source_and_manifest(self):
        archive = self.root / "a.tar.bz2"
        with tarfile.open(archive, "w:bz2") as z:
            source = b"TESTS = $(bins)\nbins = alpha beta\n"
            item = tarfile.TarInfo("x/tests/Makefile.am")
            item.size = len(source)
            z.addfile(item, io.BytesIO(source))
        meta = self.root / "metadata/md5-cache" / self.cpv
        meta.parent.mkdir(parents=True)
        meta.write_text("SRC_URI=https://example.invalid/x.tar.bz2 -> a.tar.bz2\n")
        manifest = self.root / self.cp / "Manifest"
        manifest.parent.mkdir(parents=True)
        text = f"DIST a.tar.bz2 {archive.stat().st_size} SHA512 "
        manifest.write_text(text + hashlib.sha512(archive.read_bytes()).hexdigest())
        job = (self.cp, self.cpv, {"alpha", "gamma"}, self.root, self.root, 100000)
        level, row = SCAN["scan"](job)
        self.assertEqual(level, "linked")
        self.assertEqual(row["matched_names"], ["alpha"])
        self.assertEqual(SCAN["scan"]((*job[:2], set(), *job[3:]))[0], "declaration")
        self.assertIsNone(SCAN["scan"]((*job[:-1], 10))[1])
        manifest.write_text(text + "0" * 128)
        self.assertEqual(SCAN["scan"](job), ("unverified archive", None))


if __name__ == "__main__":
    unittest.main()
