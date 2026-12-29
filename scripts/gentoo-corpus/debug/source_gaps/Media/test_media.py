"""Offline tests for the pinned Media recovery."""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from source_gaps.Media import resolve as media


class MediaTests(unittest.TestCase):
    def test_gap(self):
        release = ["media-libs/a-1", "media-libs/a-2", "media-gfx/b-1", "media-gfx/c-1",
                   "media-gfx/d-1", "media-libs-extra/e-1"]
        debug = [dict(cpv=c, build_ok=True, bfd_exit=exit_code, cases=count)
                 for c, exit_code, count in zip(release, [0, 1, 0], [1, 1, 0])]
        self.assertEqual(media.gap(release + release, debug, {"media-gfx/c-1"}),
                         {"media-libs/a-2", "media-gfx/b-1", "media-gfx/d-1"})

    @patch.object(media.lib, "archive")
    def test_restricted_before_fetch(self, archive):
        row = dict(cp="media-libs/a", cpv="media-libs/a-1", tree_commit=media.lib.TREE, restrict="")
        files = {"media-libs/a/a-1.ebuild": b'RESTRICT="test\n mirror"'}
        self.assertEqual(media.stage(row, files, {}, None, None)["status"], "restricted")
        archive.assert_not_called()


    def test_dependency_lists(self):
        for name, key, suffix, dep in [
            ("pinta", "NUGETS", ".gh.tar.gz", "foo.1.2.nupkg"),
            ("oxipng", "CRATES", ".tar.gz", "foo-1.2.crate"),
        ]:
            cp = "media-gfx/" + name
            row = dict(cp=cp, cpv=cp + "-1-r1", use="")
            text = f'{key}="\nfoo@1.2\n"'
            dist = [name + "-1" + suffix, dep]
            self.assertEqual(media.select(row, text, dist + ["old.tar.gz"]), dist)
            with self.assertRaises(ValueError):
                media.select(row, text, dist[:1])

    def test_complete_only(self):
        row = dict(cp="media-gfx/xfig", cpv="media-gfx/xfig-1-r1", use="", license="MIT",
                   tree_commit=media.lib.TREE, restrict="")
        names = ["xfig-1.tar.xz", "xfig-1-modern-c.patch"]
        data = b"verified"
        hashes = "BLAKE2B " + media.hashlib.blake2b(data).hexdigest()
        hashes += " SHA512 " + media.hashlib.sha512(data).hexdigest()
        files = {"media-gfx/xfig/xfig-1-r1.ebuild": b"exit 1",
                 "media-gfx/xfig/Manifest": "".join(
                     f"DIST {name} {len(data)} {hashes}\n" for name in names).encode()}

        def download(url, path):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data if path.name == names[0] else b"tampered")

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            dest = root / row["cpv"]
            with patch.object(media.lib, "download", download):
                result = media.stage(row, files, {}, root, root)
            self.assertEqual(result["status"], "partial")
            self.assertFalse(dest.exists())
            with patch.object(media.lib, "download", lambda url, path: path.write_bytes(data)):
                result = media.stage(row, files, {}, root, root)
            self.assertEqual(result["status"], "staged")
            table = media.pq.read_table(dest / "sources.parquet")
            self.assertEqual(table.schema, media.sources.SOURCE_SCHEMA)
            self.assertEqual(table["file"].to_pylist(), names)
            for name in names:
                self.assertEqual((dest / "build/distfiles" / name).read_bytes(), data)


if __name__ == "__main__":
    unittest.main()
