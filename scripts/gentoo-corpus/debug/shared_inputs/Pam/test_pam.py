"""Integration tests on the public mirror prepared by fetch.sh."""

import json
import os
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

from extract import CRYPT, PAM, extract, sha
from review_notices import review


class PamEvidence(unittest.TestCase):
    def test_release(self):
        mirror = Path(os.environ["PAM_MIRROR"])
        with tempfile.TemporaryDirectory() as tmp:
            stage = Path(tmp) / "stage"
            extract(mirror, stage)
            rows = json.loads((stage / "ownership.json").read_bytes())["inputs"]
            self.assertEqual(len(rows), 13)
            totals = {}
            for r in rows:
                key = (r["owner"], r["real_path"])
                totals[key] = totals.get(key, 0) + r["occurrences"]
            self.assertEqual(
                totals,
                {
                    (PAM, "/usr/lib64/libpam.so.0.85.1"): 2098,
                    (PAM, "/usr/lib64/libpam_misc.so.0.82.1"): 94,
                    (CRYPT, "/usr/lib64/libcrypt.so.2.0.0"): 6067,
                },
            )
            evidence = stage / "evidence.json"
            draft = json.loads(evidence.read_bytes())
            self.assertEqual(draft["packages"], {})
            self.assertEqual(
                {k: v["restrict"] for k, v in draft["owners"].items()},
                {PAM: "", CRYPT: "test"},
            )
            # Supply a synthetic consumer solely to exercise the reviewer interface.
            target = "test/consumer-1"
            recipes = stage / "recipes.json"
            recipes.write_text(json.dumps([{"cpv": target, "effective": {}}]))
            record = json.dumps(
                {"inputs": [{"path": r["path"], "sha256": r["sha256"]} for r in rows]}
            ).encode()
            folder = stage / "test__consumer-1/records/links-bfd"
            folder.mkdir(parents=True)
            (folder / "test.json").write_bytes(record)
            draft["packages"][target] = {
                "approved": {
                    sha(record): {"input_owners": {r["path"]: r["owner"] for r in rows}}
                }
            }
            evidence.write_text(json.dumps(draft))
            args = SimpleNamespace(
                recipes=recipes,
                base_recipes=stage / "base-recipes.json",
                captures=stage,
                sources=stage / "sources",
                evidence=evidence,
                public_part=None,
                out=stage / "review",
            )
            result = review(args)
            self.assertEqual(set(result["uncovered"]), {target})
            self.assertTrue(all(i.startswith(target + ":") for i in result["issues"]))
            for cpv in (PAM, CRYPT):
                self.assertFalse(result["owners"][cpv]["redistributable"])
            notices = args.out / "notices"
            pam = (notices / "sys-libs__pam-1.7.2.txt").read_bytes()
            self.assertIn(b"ALTERNATIVELY", pam)
            self.assertIn(b"Copyright Theodore Ts'o", pam)
            crypt = (notices / "sys-libs__libxcrypt-4.5.2-r1.txt").read_bytes()
            self.assertIn(b"deemed null and void", crypt)
            self.assertIn(b"waived all", crypt)
            self.assertIn(b"special exception to the GNU General Public License", crypt)
            (args.sources / "gentoo/licenses/BSD").write_bytes(b"changed")
            args.out = stage / "second"
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                review(args)

    def test_wrong_pilot(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "pilot").mkdir()
            (root / "pilot/SHA256SUMS").write_bytes(b"other revision")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                extract(root, root / "out")
            self.assertFalse((root / "out").exists())


if __name__ == "__main__":
    unittest.main()
