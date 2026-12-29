"""Offline checks."""
from pathlib import Path
import json
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.extend([str(HERE.parents[1]), str(HERE.parents[2])])
import stage
import verify


class Checks(unittest.TestCase):
    def test_targets(self):
        self.assertEqual(stage.LOCK.keys(), verify.OUTPUTS.keys())
        self.assertEqual(len(stage.LOCK), 5)
        self.assertEqual(sum(len(p["deps"]) for p in stage.LOCK.values()), 33)

    def test_selection(self):
        cpv = "dev-util/maxcso-1.13.0"
        row = dict(output="maxcso", cwd=f"/var/tmp/portage/{cpv}/work/src",
                   exit=0, flavor="bfd", output_kind="exec", depfile=True,
                   output_size=123, output_sha256="a" * 64)
        self.assertTrue(verify.candidate(row, cpv))
        for update in [dict(output="conftest"), dict(env={"EBUILD_PHASE": "configure"}),
                       dict(output="setup"), dict(exit=1), dict(output_kind="rel")]:
            self.assertFalse(verify.candidate(row | update, cpv))

    def test_capture_contract(self):
        cpv = "dev-embedded/picp-0.6.8"
        recipe = stage.LOCK[cpv]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            links = root / "records/links-bfd"
            links.mkdir(parents=True)
            (root / "status").write_text("0")
            (root / "records/installed.json").write_text(json.dumps(dict(target=cpv, packages=[])))
            metadata = dict(CFLAGS=verify.gate.DEFAULT, CXXFLAGS=verify.gate.DEFAULT,
                            LDFLAGS=verify.gate.LDFLAGS, USE=recipe["use"],
                            A=Path(recipe["archive"]["file"]).name)
            (root / "effective.json").write_text(json.dumps(metadata))
            (root / "archives").write_text("wrong.tar.gz")
            with self.assertRaisesRegex(ValueError, "wrong compile archives"):
                verify.verify(root, cpv, root)
            (root / "archives").write_text(metadata["A"] + "\n")
            (links / "probe.json").write_text(json.dumps(dict(output="conftest")))
            with self.assertRaisesRegex(ValueError, "missing targets"):
                verify.verify(root, cpv, root)
            for name in verify.OUTPUTS[cpv]:
                row = dict(output=name, cwd=f"/var/tmp/portage/{cpv}/work/src",
                           exit=0, flavor="bfd", output_kind="exec", depfile=True,
                           output_size=123, output_sha256="a" * 64)
                (links / (name + ".json")).write_text(json.dumps(row))
            with patch.object(verify.gate, "inspect_inputs", return_value=[{"path": "file.o"}]) as inspect:
                report = verify.verify(root, cpv, root)
                self.assertEqual(inspect.call_count, 3)
                self.assertEqual(report["excluded"], 1)
                self.assertEqual(report["replay"], "not run")

    def test_last_flags(self):
        for flags, ok in [("-O0 -g", True), ("-O0 -g -O2", False),
                          ("-O0 -g -g0", False), ("-g", False), ("-O0", False)]:
            data = f"] .debug_info PROGBITS 00 00 12\n(DW_TAG_compile_unit)\nDW_AT_producer : GNU C {flags}\n"
            result = subprocess.CompletedProcess([], 0, data.encode(), b"")
            with patch.object(subprocess, "run", return_value=result):
                if ok:
                    self.assertEqual(verify.gate.dwarf("test.o")[0], 18)
                else:
                    with self.assertRaises(ValueError):
                        verify.gate.dwarf("test.o")

    def test_offline_corruption(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(subprocess, "run") as run:
            (Path(tmp) / "archive").write_bytes(b"wrong")
            with self.assertRaises(ValueError):
                stage.obtain(Path(tmp), "archive", "", "0" * 64, False)
            run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
