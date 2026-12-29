"""Offline checks for the Networks resolver."""

from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import resolve as net


class NetworksTests(unittest.TestCase):
    def test_exact_versions(self):
        release = {"net-libs/a-1", "net-libs/a-1-r1", "net-dns/b-2", "net-mail/c-3",
                   "net-mailbox/d-1"}
        debug = [{"cpv": "net-libs/a-1", "exit": 0}, {"cpv": "net-mail/c-3", "exit": 1}]
        self.assertEqual(net.gap(release, debug, {"net-dns/b-2", "net-mail/c-2"}),
                         ["net-libs/a-1-r1", "net-mail/c-3"])

    def test_crate_subset(self):
        recipe = 'CRATES="\n${PN}@${PV}\nfoo-bar@1.2\n"'
        manifest = "DIST quiche-0.30.0.crate\nDIST quiche-0.30.1.crate\nDIST foo-bar-1.2.crate"
        selected = net.select(dict(cp="net-libs/quiche", restrict=""), recipe, manifest)
        self.assertEqual(list(selected), ["quiche-0.30.0.crate", "foo-bar-1.2.crate"])

    def test_restrictions(self):
        for flags, recipe in [("mirror", ""), ("", 'RESTRICT+=" bindist"'),
                              ("", 'RESTRICT="fetch"')]:
            self.assertFalse(net.select(dict(restrict=flags), recipe, "DIST hidden.tar.gz"))

    def test_complete_sets_only(self):
        row = dict(cp="net-mail/safecat", cpv="net-mail/safecat-1.13-r2",
                   use="", license="test", restrict="")
        with TemporaryDirectory() as tmp, ThreadPoolExecutor(2) as pool:
            root = Path(tmp)
            directory = root / row["cp"]
            directory.mkdir(parents=True)
            (directory / "safecat-1.13-r2.ebuild").write_text("# inert")
            extra = Path(row["cp"], "files/fix")
            (root / extra).parent.mkdir()
            (root / extra).write_bytes(b"x")
            hashes = f"BLAKE2B {hashlib.blake2b(b'x').hexdigest()} SHA512 {hashlib.sha512(b'x').hexdigest()}"
            names = ["safecat-1.13.tar.gz", "safecat-1.13-clang-fixes.patch"]
            (directory / "Manifest").write_text("".join(f"DIST {n} 1 {hashes}\n" for n in names))

            def download(url, path):
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"x" if path.name == names[0] else b"y")

            out = root / "out"
            out.mkdir()
            dest = out / row["cpv"]
            with patch.object(net.lib, "download", download):
                result = net.resolve(root, out, row, [extra], {}, pool)
            self.assertEqual(result["status"], "partial")
            self.assertFalse(dest.exists())
            with patch.object(net.lib, "download", lambda url, path: path.write_bytes(b"x")):
                result = net.resolve(root, out, row, [extra], {}, pool)
            self.assertEqual(result["status"], "staged")
            table = net.pq.read_table(dest / "sources.parquet")
            self.assertEqual(table.schema, net.SOURCE_SCHEMA)
            self.assertEqual(table["file"].to_pylist(), names)
            record = json.loads((dest / "recipe.json").read_text())
            self.assertEqual(record["configurations"][0]["files"], names)
            self.assertEqual((dest / "tree" / extra).read_bytes(), b"x")


if __name__ == "__main__":
    unittest.main()
