"""Offline selection tests and optional independent checks of a complete run."""

import hashlib
import json
import os
import unittest
from pathlib import Path

import pyarrow.parquet as pq

import resolve as sound


class SoundSources(unittest.TestCase):
    def test_exact_gap(self):
        release = [{"cpv": c} for c in (
            "media-sound/a-1-r1", "media-sound/a-1-r1", "media-video/b-2",
            "dev-games/c-3", "app-emulation/d-4", "media-libs/e-5",
        )]
        debug = [dict(cpv="media-video/b-2", exit=0), dict(cpv="app-emulation/d-4", exit=1)]
        sources = [dict(cpv="media-sound/a-1"), dict(cpv="dev-games/c-3")]
        self.assertEqual(sound.gap(release, debug, sources), {"media-sound/a-1-r1", "app-emulation/d-4"})

    def test_restrictions(self):
        row = dict(cpv="app-emulation/xtrs-4.9d_p20250819", restrict="", use="amd64")
        recipe = 'RESTRICT="ls-dos? ( bindist )"'
        self.assertEqual(sound.select(row, recipe), ["xtrs-4.9d_p20250819.tar.gz"])
        self.assertFalse(sound.select(dict(row, use="ls-dos"), recipe))
        self.assertFalse(sound.select(dict(row, restrict="fetch"), recipe))
        self.assertFalse(sound.select(row, recipe + '\nRESTRICT+=" mirror"'))

    def test_archives(self):
        def names(cpv, crates):
            return sound.select(dict(cpv=cpv, restrict=""), f'CRATES="{crates}"\nSRC_URI="${{CARGO_CRATE_URIS}}"')

        self.assertEqual(names("media-sound/wiremix-0.11.0", "a@1 b@2"),
                         ["wiremix-0.11.0.tar.gz", "a-1.crate", "b-2.crate"])
        self.assertEqual(names("media-video/rav1e-0.8.1", ""),
                         ["rav1e-0.8.1.tar.gz", "rav1e-0.8.1-crates.tar.xz"])
        with self.assertRaises(ValueError):
            names("media-sound/wiremix-0.11.0", "../a@1")

    @unittest.skipUnless(os.getenv("SOUND_OUT"), "set SOUND_OUT to verify real output")
    def test_staged(self):
        out = Path(os.environ["SOUND_OUT"])
        report = json.loads((out / "report.json").read_text())
        self.assertEqual(len(report), 26)
        self.assertEqual({r["status"] for r in report}, {"staged"})
        combined = []
        for result in report:
            cpv = result["cpv"]
            dest = out / cpv
            record = json.loads((dest / "recipe.json").read_text())
            config, = record["configurations"]
            self.assertEqual(config["tree_commit"], sound.TREE)
            self.assertEqual(Path(config["ebuild"]).stem, Path(cpv).name)
            self.assertEqual(config["ebuild_sha256"], record["files"][config["ebuild"]])
            for name, expected in record["files"].items():
                self.assertEqual(sound.digest(dest / "tree" / name), expected)
            manifest = (dest / "tree" / config["cp"] / "Manifest").read_text().splitlines()
            rows = pq.read_table(dest / "sources.parquet").to_pylist()
            self.assertEqual(rows, result["archives"])
            self.assertEqual([r["file"] for r in rows], config["files"])
            for row in rows:
                name = row["file"]
                self.assertEqual(row["cpv"], cpv)
                self.assertEqual(name, Path(name).name)
                data = (dest / "build/distfiles" / name).read_bytes()
                self.assertEqual(len(data), row["size"])
                self.assertEqual(hashlib.sha256(data).hexdigest(), row["sha256"])
                self.assertIn(f"DIST {name} {len(data)} BLAKE2B {hashlib.blake2b(data).hexdigest()} "
                              f"SHA512 {hashlib.sha512(data).hexdigest()}", manifest)
            combined.extend(rows)
        self.assertEqual(len(combined), 364)
        self.assertEqual(pq.read_table(out / "sources.parquet").to_pylist(), combined)


if __name__ == "__main__":
    unittest.main()
