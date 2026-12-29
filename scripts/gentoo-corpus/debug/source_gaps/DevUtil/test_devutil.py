import hashlib
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import pyarrow.parquet as pq

import resolve as du


def row(pn="act"):
    return dict(cp="dev-util/" + pn, cpv=f"dev-util/{pn}-1-r2", use="amd64",
                tree_commit=du.snapshot.TREE, restrict="", license="MIT")


class DevUtil(unittest.TestCase):
    def test_exact_gap(self):
        release = ["dev-util/a-1", "dev-util/a-2", "dev-util/a-2", "dev-util/b-1",
                   "dev-util/c-1", "dev-util/d-1", "dev-utils/a-2"]
        debug = [
            dict(cpv="dev-util/a-1", cases=1, build_ok=True, bfd_exit=0),
            dict(cpv="dev-util/c-1", cases=0, build_ok=True, bfd_exit=0),
            dict(cpv="dev-util/d-1", cases=2, build_ok=False, bfd_exit=124),
        ]
        self.assertEqual(du.gap(release, debug, [{"cpv": "dev-util/b-1"}]),
                         {"dev-util/a-2", "dev-util/c-1", "dev-util/d-1"})

    def test_reviewed_names(self):
        self.assertEqual(du.select(row("hip"), ""), ["hip-1.tar.gz", "rocm-clr-1.tar.gz"])
        with self.assertRaises(ValueError):
            du.select(dict(row("hip"), use="test"), "")
        recipe = 'CRATES="a-b@1.0.1"\nSRC_URI="${CARGO_CRATE_URIS}"'
        self.assertEqual(du.select(row("watchman"), recipe),
                         ["watchman-1.tar.gz", "a-b-1.0.1.crate"])
        self.assertEqual(du.select(row("cargo-tarpaulin"), 'SRC_URI+=" tarpaulin-1-crates.tar.xz"'),
                         ["cargo-tarpaulin-1.gh.tar.gz", "tarpaulin-1-crates.tar.xz"])

    def test_restricted_before_download(self):
        for restriction, text in [("bindist", b""), ("", b'RESTRICT+="\n mirror"')]:
            files = {"dev-util/act/act-1-r2.ebuild": text}
            self.assertEqual(du.plan([dict(row(), restrict=restriction)], files), ({}, {}))

    def test_cached_stage_and_corruption(self):
        names = ["act-1.tar.gz", "act-1-deps.tar.xz"]
        data = b"archive"
        hashes = f"BLAKE2B {hashlib.blake2b(data).hexdigest()} SHA512 {hashlib.sha512(data).hexdigest()}"
        manifest = "".join(f"DIST {name} 7 {hashes}\n" for name in names)
        files = {"dev-util/act/act-1-r2.ebuild": b'SRC_URI="${P}-deps.tar.xz"',
                 "dev-util/act/Manifest": manifest.encode(), "dev-util/act/files/fix.patch": b"patch"}
        with tempfile.TemporaryDirectory() as tmp, du.ThreadPoolExecutor(2) as pool, patch(
            "subprocess.run", side_effect=AssertionError("unexpected network")
        ):
            cache = Path(tmp)
            for name in names:
                for url in du.mirrors.locations(name, {}):
                    path = du.mirrors.cached(cache, url, name)
                    path.parent.mkdir(parents=True)
                    path.write_bytes(data)
            out = cache / "ok"
            self.assertEqual(du.resolve(cache, out, [row()], files, {}, pool), 0)
            dest = out / row()["cpv"]
            table = pq.read_table(dest / "sources.parquet")
            self.assertEqual(table.schema, du.sources.SOURCE_SCHEMA)
            self.assertEqual(table["file"].to_pylist(), names)
            self.assertEqual((dest / "build/distfiles" / names[1]).read_bytes(), data)
            record = json.loads((dest / "recipe.json").read_text())
            self.assertEqual(record["configurations"][0]["files"], names)
            self.assertIn("dev-util/act/files/fix.patch", record["files"])
            for url in du.mirrors.locations(names[1], {}):
                du.mirrors.cached(cache, url, names[1]).write_bytes(b"corrupt")
            bad = cache / "bad"
            self.assertEqual(du.resolve(cache, bad, [row()], files, {}, pool), 1)
            self.assertFalse((bad / row()["cpv"]).exists())
            self.assertEqual(json.loads((bad / "report.json").read_text())[0]["status"], "partial")
            self.assertEqual(pq.read_table(bad / "sources.parquet").num_rows, 0)


if __name__ == "__main__":
    unittest.main()
