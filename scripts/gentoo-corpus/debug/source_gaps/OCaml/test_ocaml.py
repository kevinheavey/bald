"""Focused checks for the pinned dev-ml resolver."""

from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import resolve


class ResolverTests(unittest.TestCase):
    def test_exact_gap(self):
        a, b, c = (f"dev-ml/p-{n}" for n in (1, 2, 3))
        release = [dict(cpv=p) for p in (a, b, c, c, "dev-lang/p-3")]
        debug = [dict(cpv=a, exit=0, replay_status=None), dict(cpv=c, exit=1)]
        self.assertEqual(resolve.gap(release, debug, [dict(cpv=b)]), [c])

    def test_rename_and_no_evaluation(self):
        package = dict(cpv="dev-ml/p-1-r1", cp="dev-ml/p")
        recipe = 'SRC_URI="https://example.org/${PV}.tar.gz\n -> ${P}.gh.tar.gz"'
        self.assertEqual(resolve.distfile(package, recipe),
                         ("p-1.gh.tar.gz", "https://example.org/1.tar.gz"))
        with self.assertRaises(ValueError):
            resolve.distfile(package, 'SRC_URI="https://example.org/$(run)"')

    def test_manifest_and_index(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "p"
            path.write_bytes(b"abc")
            b = resolve.digest(path, "blake2b")
            s = resolve.digest(path, "sha512")
            record = resolve.manifest(f"DIST p 3 BLAKE2B {b} SHA512 {s}", "p")
            self.assertEqual(resolve.verify(path, record), resolve.digest(path))
            with self.assertRaisesRegex(ValueError, "index"):
                resolve.verify(path, record, "wrong")
            with self.assertRaisesRegex(ValueError, "sha512"):
                resolve.verify(path, dict(record, sha512="wrong"))
            path.write_bytes(b"xyz")
            with self.assertRaisesRegex(ValueError, "blake2b"):
                resolve.verify(path, record)
            path.write_bytes(b"")
            with self.assertRaisesRegex(ValueError, "size"):
                resolve.verify(path, record)

    @patch("resolve.subprocess.run")
    def test_no_download_for_restricted_or_incomplete(self, run):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            package = dict(cpv="dev-ml/p-1", cp="dev-ml/p", restrict="")
            directory = root / package["cp"]
            directory.mkdir(parents=True)
            recipe = directory / "p-1.ebuild"
            for text, status in [('RESTRICT="mirror"', "restricted"), ("", "partial")]:
                recipe.write_text(text)
                self.assertEqual(resolve.resolve(root, root, package, {})["status"], status)
            package["restrict"] = "fetch"
            self.assertEqual(resolve.resolve(root, root, package, {})["status"], "restricted")
            run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
