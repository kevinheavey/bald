"""Run against a populated, offline sources.py cache."""

import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
from types import SimpleNamespace
import unittest

from extract import TARGETS, prepare, selections
from review_notices import review


class Wave32Part01(unittest.TestCase):
    def test_members(self):
        target = dict(root="root", ranges={"1-1": "notice"}, members_sha256="0" * 64)
        for kinds, error in [("0", "hash mismatch"), ("00", "duplicate"), ("2", "regular")]:
            with self.subTest(kinds=kinds), io.BytesIO() as data:
                with tarfile.open(fileobj=data, mode="w") as archive:
                    for kind in kinds:
                        item = tarfile.TarInfo("root/notice")
                        item.type = kind.encode()
                        archive.addfile(item)
                data.seek(0)
                with tarfile.open(fileobj=data) as archive, self.assertRaisesRegex(ValueError, error):
                    selections(archive, target)

    def test_review(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "private"
            evidence = prepare(CACHE, out)
            self.assertEqual(evidence["packages"], {})
            self.assertEqual(evidence["owners"].keys(), TARGETS.keys())
            audit = json.loads((out / "members.json").read_bytes())
            self.assertEqual([len(a["members"]) for a in audit.values()],
                             [6, 14, 49, 33, 4, 108, 32, 18, 5])
            self.assertIn("src/random.c", audit["net-misc/axel-2.17.14"]["unselected"])
            recipes = [dict(cpv=c, effective={"LICENSE": t["license"]})
                       for c, t in TARGETS.items()]
            (root / "recipes").write_text(json.dumps(recipes))
            (root / "base").write_text("[]")
            args = SimpleNamespace(recipes=root / "recipes", base_recipes=root / "base",
                                   sources=out / "sources", evidence=out / "owners.json",
                                   captures=root, public_part=None, out=root / "draft")
            result = review(args)
            self.assertCountEqual(result["issues"], [
                f"{c}: {issue}" for c in TARGETS
                for issue in ("no selected records", "unknown RESTRICT")
            ])
            self.assertTrue(result["review_required"])
            self.assertFalse(any(o["redistributable"] for o in result["owners"].values()))
            notices = args.out / "notices"
            axel = (notices / "net-misc__axel-2.17.14.txt").read_bytes()
            self.assertEqual(axel.count(b"as a special exception"), 24)
            self.assertIn(b"iSEC Partners", axel)
            self.assertIn(b"modified files may not be distributed",
                          (notices / "games-action__transcend-0.3-r2.txt").read_bytes())
            self.assertIn(b"OpenSSL toolkit",
                          (notices / "net-mail__courier-common-3.3.0-r1.txt").read_bytes())
            self.assertIn(b"promotional advertising",
                          (notices / "net-misc__igmpproxy-0.4.txt").read_bytes())
            (args.sources / "wave32part01/gentoo/licenses/GPL-2").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                review(args)


if __name__ == "__main__":
    CACHE = Path(sys.argv.pop(1))
    unittest.main()
