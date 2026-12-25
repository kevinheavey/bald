#!/usr/bin/env python3
"""Tests for the selection and verdicts of relink.py and check-inputs.py."""
import argparse
import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import relink  # noqa: E402

_spec = importlib.util.spec_from_file_location("check_inputs", HERE / "check-inputs.py")
check_inputs = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(check_inputs)

LINK = {"exit": 0, "output": "a", "output_build_id": "11", "inputs": [{"path": "/a.o", "sha256": "ab" * 32}]}


class Relink(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.top = Path(tmp.name)
        self.store = self.top / "store"
        (self.store / "ab").mkdir(parents=True)
        (self.store / "ab" / f"{'ab' * 32}.zst").touch()

    def loose(self, run, lld_exit, links):
        """A package as run-builds.py leaves it."""
        package = self.top / run / "pkgs/cat__name"
        records = package / "records/links-lld"
        records.mkdir(parents=True)
        for i, link in enumerate(links):
            (records / f"{i}.json").write_text(json.dumps(link))
        (package / "done.json").write_text(json.dumps({"lld_exit": lld_exit, "bfd_exit": 1}))
        return package

    def packed(self, run, status, links, separator="\n"):
        """A package as rebuild.py leaves it."""
        package = self.top / run / "pkgs/cat__name"
        (package / "ref").mkdir(parents=True)
        subprocess.run(["zstd", "-q", "-o", str(package / "ref/links-lld.jsonl.zst")],
                       input=separator.join(json.dumps(r) for r in links).encode(), check=True)
        (package / "result.json").write_text(json.dumps({"status": status}))
        return package

    def test_a_build_that_stopped_early_does_not_count(self):
        self.assertTrue(relink.finished(self.loose("a", 0, [LINK])))
        self.assertFalse(relink.finished(self.loose("b", 1, [LINK])))
        self.assertTrue(relink.finished(self.packed("c", "captured", [LINK])))
        self.assertFalse(relink.finished(self.packed("d", "reference-failed", [LINK])))

    def test_packed_records_need_no_newlines(self):
        for i, separator in enumerate(("\n", "")):
            path = self.packed(str(i), "captured", [LINK, LINK], separator) / "ref/links-lld.jsonl.zst"
            self.assertEqual(relink.read_records(path), [LINK, LINK])

    def test_shipped_links_are_found_by_build_id(self):
        probe = {**LINK, "output_build_id": "22"}
        installed = json.dumps({"target_elf": [{"path": "/usr/bin/a", "output_build_id": "11"}]})
        loose = self.loose("a", 0, [probe, LINK])
        (loose / "records/installed.json").write_text(installed)
        packed = self.packed("b", "captured", [probe, LINK])
        (packed / "ref/installed.json").write_text(installed)
        relink.ARGS = argparse.Namespace(shipped=True)
        for package in (loose, packed):
            links = relink.list_links(("cat/name", package, self.store))
            self.assertEqual([link[0] for link in links], ["cat/name/links-lld/1"])

    def test_only_links_that_got_worse_are_reported(self):
        ok, bad = {"status": "linked"}, {"status": "exit-mismatch", "exit": 1}
        extra = {"status": "exit-mismatch", "exit": 0}  # the reference rejected it
        results = {"new": bad, "old": bad, "fine": ok, "extra": extra}
        self.assertEqual(relink.worse(results, None), [bad, bad])
        self.assertEqual(relink.worse(results, {"new": ok, "old": bad}), [bad])

    def test_missing_inputs(self):
        absent = {**LINK, "inputs": [{"path": "/b.o", "sha256": "cd" * 32}]}
        failed = {"exit": 1, "inputs": [{"path": "/none.o", "error": "No such file"}]}
        package = self.loose("a", 0, [LINK, absent, failed])
        self.assertEqual(check_inputs.check(("cat/name", package, self.store)), ("cat/name", 3, 1))


if __name__ == "__main__":
    unittest.main()
