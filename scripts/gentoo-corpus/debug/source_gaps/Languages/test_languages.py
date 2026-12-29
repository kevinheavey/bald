import hashlib
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import pyarrow.parquet as pq

import resolve as lang


class Languages(unittest.TestCase):
    def test_exact_gap(self):
        a, b, c, d = "dev-lang/a-1", "dev-ruby/b-2", "dev-go/c-1", "dev-go/d-2"
        debug = [dict(cpv=cpv, build_ok=True, bfd_exit=exit_code, cases=cases)
                 for cpv, exit_code, cases in [(a, 0, 1), (b, 0, 0), (c, 1, 2)]]
        self.assertEqual(lang.gap([a, b, b, c, d, "dev-golang/x-1"], debug,
                                  {"dev-ruby/b-1", d}), {b, c})

    def test_inputs(self):
        def select(cp, version, recipe=""):
            return lang.select(dict(cp=cp, cpv=f"{cp}-{version}"), recipe)

        self.assertEqual(select("dev-ruby/ruby-ldap", "0.9.20-r5"), ["ruby-ldap-0.9.20.gem"])
        self.assertEqual(select("dev-go/gopls", "0.24.0"),
                         ["gopls-0.24.0.tar.gz", "tools-gopls-v0.24.0-deps.tar.xz"])
        self.assertEqual(select("dev-lang/grass", "0.13.4", 'CRATES="a-b@1.2.3"'),
                         ["grass-0.13.4.gh.tar.gz", "a-b-1.2.3.crate"])
        self.assertEqual(len(select("dev-lang/ghc", "9.8.4-r1")), 5)

    def test_restrictions_precede_manifest_and_fetch(self):
        row = dict(cp="dev-go/a", cpv="dev-go/a-1", restrict="")
        for restriction, recipe in [("bindist", b""), ("", b'RESTRICT+=" !test? ( mirror )"')]:
            row["restrict"] = restriction
            self.assertEqual(lang.plan([row], {"dev-go/a/a-1.ebuild": recipe}), ({}, {}))

    def test_verified_stage_and_tamper(self):
        row = dict(cp="dev-go/a", cpv="dev-go/a-1", restrict="test", use="amd64", license="MIT")
        data = b"archive"
        name = "a-1.tar.gz"
        manifest = (f"DIST {name} 7 BLAKE2B {hashlib.blake2b(data).hexdigest()} "
                    f"SHA512 {hashlib.sha512(data).hexdigest()}\n").encode()
        files = {"dev-go/a/a-1.ebuild": b"", "dev-go/a/Manifest": manifest,
                 "dev-go/a/files/a.patch": b"patch"}
        _, jobs = lang.plan([row], files)
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            dest = cache / "stage"
            url = next(lang.mirrors.locations(name, {}))
            path = lang.mirrors.cached(cache, url, name)
            path.parent.mkdir(parents=True)
            path.write_bytes(data)
            item = lang.mirrors.archive(cache, name, {}, jobs[name])
            archives = lang.stage(cache, dest, row, files, [item])
            table = pq.read_table(dest / "sources.parquet")
            self.assertEqual(table.schema, lang.sources.SOURCE_SCHEMA)
            self.assertEqual(table.to_pylist(), archives)
            record = json.loads((dest / "recipe.json").read_text())
            self.assertEqual(record["configurations"][0]["files"], [name])
            self.assertEqual((dest / "tree/dev-go/a/files/a.patch").read_bytes(), b"patch")
            path.write_bytes(b"corrupt")
            with patch.object(lang.mirrors, "locations", return_value=[url]):
                failed = lang.mirrors.archive(cache, name, {}, jobs[name])
            self.assertEqual(lang.mirrors.status([item, failed]), "partial")
            self.assertIn("BLAKE2B mismatch", failed["errors"])


if __name__ == "__main__":
    unittest.main()
