"""Run with NOTICES4_CACHE for the pinned release and reviewer checks."""

import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

from extract_wave30part4 import HERE, TARGETS, prepare, selected, sha


class Notices4(unittest.TestCase):
    def test_ambiguous_or_linked_member(self):
        row = {"root": "pkg", "members": {"a": "all"}}
        for kinds in [(tarfile.SYMTYPE,), (tarfile.REGTYPE,) * 2]:
            data = io.BytesIO()
            with tarfile.open(fileobj=data, mode="w") as archive:
                for kind in kinds:
                    item = tarfile.TarInfo("pkg/a")
                    item.type = kind
                    archive.addfile(item)
            with self.assertRaises(ValueError):
                list(selected(row, data.getvalue()))

    def test_bad_pin(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SHA256SUMS").write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                prepare(root, root / "out")

    @unittest.skipUnless(os.getenv("NOTICES4_CACHE"), "requires verified inputs")
    def test_release(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cache = Path(os.environ["NOTICES4_CACHE"])
            source = root / "source"
            repeat = root / "repeat"
            prepare(cache, source)
            prepare(cache, repeat)

            def snapshot(folder):
                return {p.relative_to(folder): sha(p.read_bytes())
                        for p in folder.rglob("*") if p.is_file()}

            files = snapshot(source)
            self.assertEqual(files, snapshot(repeat))
            # Pin all original members, ranges, extracted bytes and review notes.
            self.assertEqual(files[Path("provenance.json")],
                             "6d5fa4c57685b12349685073187535d7b9e7ba3a1bda01a6e2378e3c4d5466b2")
            self.assertEqual(files[Path("owners.json")],
                             "89228462c0cb20de0a50a5c4e2e2f939f521a0adfdb034b17b6f70419e017102")
            evidence = json.loads((source / "owners.json").read_bytes())
            self.assertEqual(set(evidence), {"owners"})
            self.assertEqual(len(evidence["owners"]), 11)
            evidence["packages"] = {}
            recipes = [{"cpv": r["cpv"], "effective": {"LICENSE": r["license"]}}
                       for r in TARGETS]
            stage = root / "stage"
            args = [sys.executable, HERE.parent.parent / "review_notices.py",
                    "--sources", source, "--captures", root, "--out", stage]
            for name, value in (("recipes", recipes), ("base-recipes", []),
                                ("evidence", evidence)):
                path = root / name
                path.write_text(json.dumps(value))
                args.extend(["--" + name, path])
            result = subprocess.run(args, stdout=subprocess.PIPE)
            self.assertEqual(result.returncode, 1)
            report = json.loads(result.stdout)
            self.assertTrue(report["review_required"])
            self.assertCountEqual(report["issues"], [
                f"{cpv}: {issue}" for cpv in evidence["owners"]
                for issue in ("unknown RESTRICT", "no selected records")
            ])
            for cpv, owner in evidence["owners"].items():
                self.assertFalse(report["owners"][cpv]["redistributable"])
                parts = [cpv.encode(), owner["license"].encode()]
                for item in owner["upstream"]:
                    path = source / item["path"]
                    parts.extend([path.name.encode(), path.read_bytes()])
                notices = stage / "notices"
                notice = notices / (cpv.replace("/", "__") + ".txt")
                self.assertEqual(notice.read_bytes(), b"\n\n".join(parts))
                for token, item in owner["texts"].items():
                    self.assertEqual(sha((notices / (token + ".txt")).read_bytes()),
                                     item["sha256"])
                for note in owner["exceptions"]:
                    self.assertIn(f"{cpv}: reviewed exception requires verification: {note}",
                                  report["warnings"])


if __name__ == "__main__":
    unittest.main()
