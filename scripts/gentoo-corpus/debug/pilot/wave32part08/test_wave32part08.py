"""Exercise all nine real inputs. See README for offline use."""

import json
import os
import tarfile
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path

import extract


class Wave32Part08(unittest.TestCase):
    def test_bad_index(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "SHA256SUMS").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                extract.prepare(root / "out", root)

    def test_sources(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            out = root / "evidence"
            mirror = os.getenv("WAVE32PART08_MIRROR")
            evidence = extract.prepare(out, Path(mirror) if mirror else None)
            path = out / "owners.json"
            self.assertEqual(
                extract.sha(path.read_bytes()),
                "b41d20436dc95fef3b65de84783d72969dc20ac98c616dd42d63554a6b0d90f1",
            )
            self.assertEqual(evidence["packages"], {})
            self.assertEqual(len(evidence["owners"]), 9)
            for owner in evidence["owners"].values():
                for item in owner["upstream"] + list(owner["texts"].values()):
                    data = (out / "sources" / item["path"]).read_bytes()
                    self.assertEqual(extract.sha(data), item["sha256"])
            if mirror:
                self.check_members(out, Path(mirror))
            for ext in ("c", "h"):
                exception = out / "sources" / f"oidentd-3.1.0/src/cfg_parse.{ext}.L21-32"
                self.assertIn(b"version 2.2 of Bison.", exception.read_bytes())
            self.check_review(root, path, evidence["owners"])

    def check_members(self, out, mirror):
        members = json.loads((out / "members.json").read_bytes())
        self.assertEqual(sum(map(len, members.values())), 471)
        self.assertEqual(sum("gap" in row for group in members.values()
                             for row in group.values()), 53)
        for cpv, records in members.items():
            target = extract.TARGETS[cpv]
            with tarfile.open(mirror / target["archive"]) as tar:
                for name, record in records.items():
                    path = target["root"] + "/" + name
                    if "symlink" in record:
                        self.assertEqual(tar.getmember(path).linkname, record["symlink"])
                        continue
                    original = tar.extractfile(path).read()
                    self.assertEqual(extract.sha(original), record["sha256"])
                    for part in record["parts"]:
                        suffix = part["path"].removeprefix(path)
                        expected = original
                        if suffix:
                            first, last = map(int, suffix.removeprefix(".L").split("-"))
                            expected = b"".join(original.splitlines(True)[first - 1:last])
                        self.assertEqual((out / "sources" / part["path"]).read_bytes(), expected)
                        self.assertEqual(extract.sha(expected), part["sha256"])

    def test_bad_member_pin(self):
        target = next(iter(extract.TARGETS.values()))
        with tempfile.TemporaryDirectory() as folder:
            archive = Path(folder) / "fixture.tar"
            with tarfile.open(archive, "w") as tar:
                for name in target["whole"]:
                    tar.addfile(tarfile.TarInfo(target["root"] + "/" + name))
            with self.assertRaisesRegex(ValueError, "member inventory"):
                extract.collect(archive.read_bytes(), target, lambda name, data: name)

    def check_review(self, root, path, owners):
        import sys
        sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
        import review_notices

        recipes = [
            {"cpv": cpv, "effective": {"LICENSE": owner["license"]}}
            for cpv, owner in owners.items()
        ]
        (root / "recipes").write_text(json.dumps(recipes))
        (root / "base").write_text("[]")
        result = review_notices.review(
            Namespace(
                recipes=root / "recipes",
                base_recipes=root / "base",
                captures=root / "empty",
                sources=path.parent / "sources",
                evidence=path,
                public_part=None,
                out=root / "draft",
            )
        )
        self.assertCountEqual(
            result["issues"],
            [f"{cpv}: {issue}" for cpv in owners
             for issue in ("no selected records", "unknown RESTRICT")],
        )
        self.assertTrue(result["review_required"])
        for cpv in owners:
            self.assertFalse(result["owners"][cpv]["redistributable"])
            self.assertIn(f"notices/{cpv.replace('/', '__')}.txt", result["files"])


if __name__ == "__main__":
    unittest.main()
