"""Offline tests for the pinned infrastructure resolver."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import pyarrow.parquet as pq

import infra


def package(name="example", version="1"):
    cp = "app-metrics/" + name
    return dict(cp=cp, cpv=cp + "-" + version, use="", restrict="", license="MIT")


def manifest(name):
    return (f"DIST {name} 3 BLAKE2B {hashlib.blake2b(b'abc').hexdigest()} "
            f"SHA512 {hashlib.sha512(b'abc').hexdigest()}\n")


class Infra(unittest.TestCase):
    def test_exact_versions(self):
        inv = ["dev-db/a-1", "dev-db/a-1", "dev-db/a-2", "dev-db/a-3",
               "app-metrics/b-4", "app-containers/c-1", "app-metrics-extra/d-1"]
        debug = [dict(cpv="dev-db/a-1", build_ok=True, cases=3),
                 dict(cpv="dev-db/a-2", build_ok=False, cases=2),
                 dict(cpv="app-metrics/b-4", build_ok=True, cases=0)]
        self.assertEqual(infra.gap(inv, debug, [dict(cpv="dev-db/a-3")]),
                         {"dev-db/a-2", "app-metrics/b-4", "app-containers/c-1"})

    def test_restrictions_precede_manifest(self):
        for flag in ("fetch", "mirror", "bindist"):
            with self.assertRaises(infra.sources.Restricted):
                infra.plan(package(), f'RESTRICT+="test\n {flag}"', "")
            with self.assertRaises(infra.sources.Restricted):
                infra.plan(dict(package(), restrict=flag), "", "")

    def test_special_names(self):
        def check(row, text, names):
            data = "".join(map(manifest, names))
            self.assertEqual([f[1] for f in infra.plan(row, text, data)], names)

        check(package("netavark"), "", ["netavark-1.crate", "netavark-v1-vendor.tar.gz"])
        check(package("pglogical", "2.4.4-r1"), "", ["REL2_4_4.tar.gz"])
        check(package("sqlite", "3.53.4"), "", ["sqlite-src-3530400.zip"])
        commit = "a" * 40
        check(package("unbound-telemetry", "1-r1"),
              f'CRATES="x@1 y@2"\nRUST_NATIVE_TLS_COMMIT="{commit}"',
              ["unbound-telemetry-1.tar.gz", "x-1.crate", "y-2.crate",
               f"rust-native-tls-{commit}.crate"])
        with self.assertRaises(ValueError):
            infra.plan(package(), '${P}-deps.tar.xz', manifest("example-1.tar.gz"))

    def test_only_complete_verified_sets_are_staged(self):
        row = package()
        names = ["example-1.tar.gz", "example-1-deps.tar.xz"]
        files = {row["cp"] + "/example-1.ebuild": b'SRC_URI="${P}-deps.tar.xz"',
                 row["cp"] + "/Manifest": "".join(map(manifest, names)).encode(),
                 row["cp"] + "/files/fix.patch": b"fix"}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tree = root / "tree.tar.gz"
            tree.write_bytes(b"")
            for complete in (False, True):
                def download(url, target):
                    if target == tree:
                        return tree
                    target.parent.mkdir(exist_ok=True, parents=True)
                    target.write_bytes(b"abc" if complete or target.name == names[0] else b"bad")
                    return target

                out = root / str(complete)
                with (patch.object(infra, "inventory", return_value=([row], {})),
                      patch.object(infra, "INPUTS", {"tree.tgz": ("test", infra.lib.digest(tree))}),
                      patch.object(infra, "recipes", return_value=files),
                      patch.object(infra.lib, "download", download)):
                    self.assertEqual(infra.run(root, out), int(not complete))
                dest = out / row["cpv"]
                self.assertEqual(dest.exists(), complete)
                table = pq.read_table(out / "sources.parquet")
                self.assertEqual(table.schema, infra.sources.SOURCE_SCHEMA)
                self.assertEqual(len(table), 2 if complete else 0)
                if complete:
                    evidence = json.loads((dest / "recipe.json").read_text())
                    self.assertEqual(evidence["archives"], table.to_pylist())
                    self.assertEqual(evidence["configurations"][0]["files"], names)
                    self.assertEqual(set(evidence["files"]), set(files))
                    for name in names:
                        self.assertEqual((dest / "build/distfiles" / name).read_bytes(), b"abc")


if __name__ == "__main__":
    unittest.main()
