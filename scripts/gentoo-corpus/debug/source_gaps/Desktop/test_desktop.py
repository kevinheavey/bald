"""Offline checks for the pinned Desktop resolver."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import resolve as desktop


class DesktopTests(unittest.TestCase):
    def test_exact_gap(self):
        release = [{"cpv": c} for c in ("x11-wm/a-1", "x11-wm/a-1", "x11-wm/a-2",
                                      "gui-libs/b-1", "x11-misc/c-1", "x11-libs/d-1")]
        debug = [{"cpv": "x11-wm/a-1", "exit": 0}, {"cpv": "gui-libs/b-1", "exit": 1}]
        self.assertEqual(desktop.gap(release, debug, [{"cpv": "x11-misc/c-1"}]),
                         ["gui-libs/b-1", "x11-wm/a-2"])

    def test_exact_names(self):
        fields = desktop.distfiles("x11-wm/wmii-3.9.2-r8", "",
                                   "DIST wmii+ixp-3.9.2.tbz 5\nDIST wmii+ixp-3.9.3.tbz 6")
        self.assertEqual(fields[0][1], "wmii+ixp-3.9.2.tbz")
        with self.assertRaises(ValueError):
            desktop.distfiles("x11-wm/a-1", "", "DIST a-1.tar.gz 5\nDIST a-1.tar.xz 6")

    def test_require_signature(self):
        recipe = 'SRC_URI="${P}.tar.gz ${P}.tar.gz.sig"'
        manifest = "DIST a-1.tar.gz 5\n"
        with self.assertRaises(ValueError):
            desktop.distfiles("gui-libs/a-1", recipe, manifest)
        self.assertEqual(len(desktop.distfiles("gui-libs/a-1", recipe,
                                               manifest + "DIST a-1.tar.gz.sig 2")), 2)

    def test_local_stage(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            cpv = "x11-wm/a-1"
            files = [Path("x11-wm/a/a-1.ebuild"), Path("x11-wm/a/Manifest")]
            for path in files:
                target = root / "recipes" / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text("test fixture")
            row = dict(cpv=cpv, cp="x11-wm/a", license="MIT", use="", restrict="")
            self.assertTrue(desktop.lib.restricted(row, "RESTRICT=mirror"))
            name = "a-1.tar.gz"
            url = next(desktop.lib.locations(name, {}))
            cached = desktop.lib.cached(root, url, name)
            cached.parent.mkdir(parents=True)
            cached.write_bytes(b"abc")
            fields = ["DIST", name, "3", "BLAKE2B", hashlib.blake2b(b"abc").hexdigest(),
                      "SHA512", hashlib.sha512(b"abc").hexdigest()]
            with self.assertRaises(ValueError):
                desktop.lib.verify(cached, fields[:-1] + ["bad"], None)
            with patch("subprocess.run", side_effect=AssertionError):
                item = desktop.lib.archive(root, name, {}, fields)
            dest = root / "out" / cpv
            archives = desktop.stage(root, root / "out", row, files, [item])
            self.assertEqual((dest / "build/distfiles" / name).read_bytes(), b"abc")
            self.assertEqual(desktop.pq.read_table(dest / "sources.parquet").to_pylist(), archives)
            record = json.loads((dest / "recipe.json").read_text())
            self.assertEqual(record["configurations"][0]["files"], [name])


if __name__ == "__main__":
    unittest.main()
