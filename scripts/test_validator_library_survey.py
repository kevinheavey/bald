"""Portable replay checks, independent of the installed linker and libraries."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from script_support import require_linux_x86_64, save_json, sha256_file
import validator_library_survey as survey


class Replay(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "capture"
        cases = {}
        self.manifest = dict(version=survey.VERSION, cases=cases)
        for case in survey.CASES:
            dest = self.root / case
            dest.mkdir(parents=True)
            hashes = {}
            for name in survey.artifacts(case):
                path = dest / name
                path.write_text(f"{case} {name}")
                hashes[name] = sha256_file(path)
            if survey.history(case):
                (dest / "history.tsv").write_text(survey.history(case))
            cases[case] = dict(sha256=hashes, status="verified" if case in survey.BASELINE else "unsupported")
        self.save()

    def save(self):
        save_json(self.root / "manifest.json", self.manifest)

    def rejected(self, reason):
        with patch.object(survey, "check") as check:
            with self.assertRaisesRegex(ValueError, reason):
                survey.replay(self.root, "validator")
            check.assert_not_called()

    def test_move_preserves_ordered_history_and_verdicts(self):
        self.root = self.root.rename(self.root.with_name("relocated survey"))
        with patch.object(survey, "check", side_effect=lambda _, path, case, strict: self.manifest["cases"][case]) as check:
            survey.replay(self.root, "validator")
            self.assertEqual(check.call_count, 16)
            check.assert_any_call("validator", self.root / "brotli/cold/0", "brotli/cold/0", False)
            with self.assertRaisesRegex(ValueError, "required library cases unsupported"):
                survey.replay(self.root, "validator", require_all=True)
        rows = (self.root / "brotli/selection/3/history.tsv").read_text().splitlines()
        self.assertEqual(len(rows), 3)
        for stage, row in enumerate(rows):
            self.assertEqual(row.split("\t"), [f"../{stage}/{name}" for name in
                                                 ("out", "entry.o", "probe.o", "libbrotlicommon.a")])
        with patch.object(survey, "check", return_value={"status": "unsupported"}):
            with self.assertRaisesRegex(ValueError, "zlib/selection/1"):
                survey.replay(self.root, "validator")

    def test_missing_case(self):
        del self.manifest["cases"]["brotli/selection/3"]
        self.save()
        self.rejected("wrong library capture case set")

    def test_stale_digest(self):
        self.manifest["cases"]["brotli/selection/3"]["sha256"]["probe.o"] = "0" * 64
        self.save()
        self.rejected("stale or missing probe.o")

    def test_missing_image(self):
        (self.root / "brotli/selection/3/out").unlink()
        self.rejected("stale or missing out")

    def test_short_history(self):
        (self.root / "brotli/selection/3/history.tsv").write_text(survey.history("brotli/selection/2"))
        self.rejected("stale or missing history")

    def test_duplicate_member_identity_and_missing_member(self):
        require_linux_x86_64(self)
        archive = self.root / "brotli/selection/3/libbrotlicommon.a"
        archive.unlink()
        for value in (1, 2):
            subprocess.run(["as", "-o", "same.o"], cwd=self.root, check=True, text=True, input=f"""
                .section .rodata.str1.1,"aMS",@progbits,1
                .asciz "abc"
                .text
                .weak probe
                .hidden probe
                .type probe,@function
                probe: call target
                .byte {value}
            """)
            subprocess.run(["ar", "qc", archive, "same.o"], cwd=self.root, check=True)
        first, second = survey.archive_inventory(archive.read_bytes())
        self.assertEqual(first["name"], second["name"])
        self.assertLess(first["data_offset"], second["data_offset"])
        self.assertNotEqual(first["sha256"], second["sha256"])
        sections = {s["name"]: s for s in second["sections"]}
        self.assertEqual(sections[".rodata.str1.1"]["flags"], "AMS")
        self.assertEqual(sections[".rela.text"]["relocations"], {4: 1})
        self.assertIn("WEAK FUNC HIDDEN .text", second["symbol_policies"])
        self.manifest["cases"]["brotli/selection/3"]["sha256"][archive.name] = sha256_file(archive)
        self.save()
        subprocess.run(["ar", "d", archive, "same.o"], check=True)
        self.assertEqual(len(survey.archive_inventory(archive.read_bytes())), 1)
        self.rejected("stale or missing libbrotlicommon.a")

    def test_no_survey_pass_for_contradictions_crashes_or_empty_verdicts(self):
        for status, stderr in ((1, "contradiction: bad"), (-11, ""), (0, ""), (2, "wrong status")):
            result = subprocess.CompletedProcess([], status, "", stderr)
            with self.subTest(status=status), patch.object(subprocess, "run", return_value=result):
                with self.assertRaisesRegex(ValueError, "validator exit"):
                    survey.check("validator", self.root, "zlib/cold/0", False)


if __name__ == "__main__":
    unittest.main()
