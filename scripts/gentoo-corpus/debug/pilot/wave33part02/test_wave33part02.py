"""Offline checks plus replay against the verified wave 33 part 02 cache."""

import argparse
import bz2
import hashlib
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import extract_wave33part02 as wave
import review_notices

# Regular inputs, selected members, unselected code, selected AUX, spans, distinct excerpts.
COUNTS = {
    "app-admin/gam-server-0.1.10-r3": (354, 56, 46, 5, 64, 48),
    "games-strategy/julius-1.7.0": (884, 39, 722, 1, 45, 45),
    "media-gfx/ttfautohint-1.8.4-r4": (333, 200, 2, 0, 216, 207),
    "media-plugins/calf-0.90.8": (944, 141, 11, 0, 243, 184),
    "media-sound/sox-14.7.0.9": (634, 299, 20, 0, 335, 245),
    "media-video/noad-0.8.8-r1": (67, 33, 10, 2, 42, 41),
    "sci-visualization/fityk-1.3.2-r1": (420, 182, 89, 0, 206, 88),
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


class RecipeTest(unittest.TestCase):
    def test_scope(self):
        self.assertEqual(wave.TARGETS.keys(), COUNTS.keys())
        files = [a["file"] for t in wave.TARGETS.values() for a in t["archives"]]
        self.assertEqual(len(files), 9)
        self.assertEqual(len(set(files)), 9)

    def test_duplicate_or_unsafe_archive(self):
        spec = {"file": "test.tar", "root": "root"}
        for name in ("else/file", "root/../file", "root/file", "root/link"):
            with self.subTest(name=name):
                data = io.BytesIO()
                with tarfile.open(fileobj=data, mode="w") as archive:
                    archive.addfile(tarfile.TarInfo("root/file"))
                    item = tarfile.TarInfo(name)
                    if name == "root/link":
                        item.type = tarfile.SYMTYPE
                        item.linkname = "file"
                    archive.addfile(item)
                with self.assertRaisesRegex(ValueError, "unexpected or duplicate"):
                    wave.members(spec, data.getvalue())

    def test_raw_patch_and_ranges(self):
        patch = b"first\r\nJos\xe9\r\nlast"
        data = wave.members({"file": "distfiles/ab/x.patch.bz2"}, bz2.compress(patch))
        self.assertEqual(data, {"x.patch": patch})
        result = wave.selections({"2-2 3-3": ["x.patch"]}, "", data, {}, lambda p, b: b)
        self.assertEqual(result, {"x.patch": {"2-2": sha(b"Jos\xe9\r\n"), "3-3": sha(b"last")}})
        for groups in ({"all": ["y"]}, {"1-1": ["x.patch"] * 2}, {"1-1 1-1": ["x.patch"]},
                       {"0-1": ["x.patch"]}, {"3-4": ["x.patch"]}, {"": ["x.patch"]}):
            with self.subTest(groups=groups), self.assertRaises(ValueError):
                wave.selections(groups, "", data, {}, lambda p, b: b)

    def test_invalid_cache_leaves_no_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "source").mkdir()
            (root / "source/SHA256SUMS").write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                wave.build(root, root / "out")
            self.assertFalse((root / "out").exists())


@unittest.skipUnless(os.environ.get("WAVE33PART02_CACHE"), "set WAVE33PART02_CACHE")
class PinnedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.cache = Path(os.environ["WAVE33PART02_CACHE"])
        cls.source = cls.cache / "source"
        cls.out = cls.root / "out"
        wave.build(cls.cache, cls.out)
        cls.draft = json.loads((cls.out / "owners.json").read_bytes())
        cls.provenance = json.loads((cls.out / "provenance.json").read_bytes())

    def test_release_rows(self):
        import pyarrow.parquet as pq

        def rows(name):
            path = self.source / (name + ".parquet")
            self.assertEqual(sha(path.read_bytes()), self.provenance["indexes"][path.name])
            return pq.read_table(path, filters=[("cpv", "in", list(COUNTS))]).to_pylist()

        self.assertCountEqual(rows("sources"), [
            dict(cpv=cpv, license=t["license"], file=a["file"], size=a["size"], sha256=a["sha256"])
            for cpv, t in wave.TARGETS.items() for a in t["archives"]
        ])
        configs = rows("configurations")
        self.assertEqual(len(configs), 10)
        self.assertEqual({r["cpv"] for r in configs}, COUNTS.keys())
        for row in configs:
            target = self.provenance["targets"][row["cpv"]]
            self.assertFalse(row["base_recipe"])
            self.assertEqual(row["files"], list(target["archives"]))
            self.assertEqual(row["ebuild_sha256"], target["tree"][row["ebuild"]])

    def test_stale_recipe(self):
        target = wave.TARGETS["app-admin/gam-server-0.1.10-r3"]
        spec = target["archives"][0]
        for ref, key, value, message in (
            (target, "license", "LGPL-2+", "LICENSE mismatch"),
            (spec, "size", 0, "source index mismatch"),
            (spec, "members_sha256", "0" * 64, "member inventory mismatch"),
        ):
            with self.subTest(key=key), patch.dict(ref, {key: value}):
                with self.assertRaisesRegex(ValueError, message):
                    wave.build(self.cache, self.root / "bad")
                self.assertFalse((self.root / "bad").exists())

    def test_all_members_and_excerpts(self):
        for cpv, target in self.provenance["targets"].items():
            items = self.draft["owners"][cpv]["upstream"]
            actual = {}
            for item in items:
                digest = item["sha256"]
                actual[digest] = review_notices.checked(self.out / "sources", item["path"], digest)
            self.assertEqual(len(actual), len(items))
            seen = []
            counts = [0, 0, 0]

            def verify(name, raw, spans):
                for span, digest in spans.items():
                    body = raw
                    if span != "all":
                        first, last = map(int, span.split("-"))
                        body = b"".join(raw.splitlines(True)[first - 1:last])
                    self.assertEqual(body, actual[digest], (name, span))
                    seen.append(digest)

            for path, digest in target["tree"].items():
                self.assertEqual(sha((self.source / path).read_bytes()), digest)
            for path, spans in target["aux"].items():
                verify(path, (self.source / path).read_bytes(), spans)
            for path, archive in target["archives"].items():
                original = self.source / path
                self.assertEqual(sha(original.read_bytes()), archive["sha256"])
                if path.endswith(".patch.bz2"):
                    with bz2.open(original) as patch_file:
                        raw = {original.stem: patch_file.read()}
                else:
                    with tarfile.open(original) as stream:
                        raw = {m.name: stream.extractfile(m).read() for m in stream if m.isfile()}
                self.assertEqual({n: sha(b) for n, b in raw.items()}, archive["members"])
                for name, spans in archive["excerpts"].items():
                    verify(name, raw[name], spans)
                gaps = archive["unselected_code"]
                unselected = raw.keys() - archive["excerpts"].keys()
                self.assertEqual(gaps, sorted(n for n in unselected if n.endswith(wave.CODE)))
                counts[0] += len(raw)
                counts[1] += len(archive["excerpts"])
                counts[2] += len(gaps)
            self.assertEqual(set(seen), actual.keys())
            self.assertEqual((*counts, len(target["aux"]), len(seen), len(items)), COUNTS[cpv])

    def test_repeat(self):
        repeat = self.root / "repeat"
        wave.build(self.cache, repeat)
        for folder in (self.out, repeat):
            self.assertEqual(sha((folder / "owners.json").read_bytes()),
                             "1f3635e034d97df9b37b6458ed03863adf7e8421c7306fb802ca7a50d1801f17")
            self.assertEqual(sha((folder / "provenance.json").read_bytes()),
                             "6af6a27b55d8bb9387025e1d96e6740a1772fcb87a42a57bf9383e32bb51ae36")
        for file in self.out.rglob("*"):
            if file.is_file():
                self.assertEqual(file.read_bytes(), (repeat / file.relative_to(self.out)).read_bytes())

    def test_review(self):
        self.assertEqual(self.draft["packages"], {})
        owners = self.draft["owners"]
        self.assertEqual(owners.keys(), COUNTS.keys())
        recipes = [{"cpv": c, "effective": {"LICENSE": r["license"]}} for c, r in owners.items()]
        (self.root / "recipes").write_text(json.dumps(recipes))
        (self.root / "base").write_text("[]")
        stage = self.root / "stage"
        result = review_notices.review(argparse.Namespace(
            recipes=self.root / "recipes", base_recipes=self.root / "base", captures=self.root,
            sources=self.out / "sources", evidence=self.out / "owners.json", public_part=None,
            out=stage,
        ))
        self.assertTrue(result["review_required"])
        self.assertCountEqual(result["issues"], [
            f"{cpv}: {issue}" for cpv in owners
            for issue in ("unknown RESTRICT", "no selected records")
        ])
        self.assertEqual(len(result["files"]), 23)
        for cpv, owner in owners.items():
            self.assertNotIn("restrict", owner)
            self.assertFalse(result["owners"][cpv]["redistributable"])
            for note in owner["exceptions"]:
                self.assertTrue(any(note in warning for warning in result["warnings"]))
            parts = [cpv.encode(), owner["license"].encode()]
            for item in owner["upstream"]:
                file = self.out / "sources" / item["path"]
                parts.extend([file.name.encode(), file.read_bytes()])
            notice = stage / "notices" / (cpv.replace("/", "__") + ".txt")
            self.assertEqual(notice.read_bytes(), b"\n\n".join(parts))
            for token, item in owner["texts"].items():
                path = item["path"].removeprefix("wave33part02/")
                cache = self.source if path.startswith("gentoo/") else self.cache / "pilot"
                text = (stage / "notices" / (token + ".txt")).read_bytes()
                self.assertEqual(text, (cache / path).read_bytes())
                self.assertEqual(sha(text), item["sha256"])
        for name, phrases in (
            ("app-admin__gam-server-0.1.10-r3", [b"Patent licenses", b"John McCutchan",
                b"2006 Alex Dupre", b"configuration script generated by Autoconf",
                b"directly borrowed from DBus code"]),
            ("games-strategy__julius-1.7.0", [b"Bianca van Schaik", b"Jos\xe9 Cadete",
                b"Guillaume Vareille", b"common-law trademark protection"]),
            ("media-gfx__ttfautohint-1.8.4-r4", [b"modify the bytecode", b"2006-Jan-27",
                b"Neither the name of Redis", b"version 2.2 of Bison", b'include "sds.c"']),
            ("media-plugins__calf-0.90.8", [b"Julien Pommier", b"Fedor Uporov",
                b"All advertising materials", b"This work is in public domain", b"Jason Jang"]),
            ("media-sound__sox-14.7.0.9", [b"Apple Computer", b"Except for synth types",
                b"Wide Open License", b"Zope Public License", b"Ken Arnold", b"Quake source"]),
            ("media-video__noad-0.8.8-r1", [b"Thorsten Janke", b"Martin Dummer",
                b"Michel Lespinasse", b"Timo Bingmann", b"libavutil/intreadwrite.h"]),
            ("sci-visualization__fityk-1.3.2-r1", [b"$ROOTSYS/LICENSE", b"file DISCLAIMER",
                b"University of Chicago", b"Bob Wells", b"only code, not the tabular data"]),
            ("wxWinLL-3.1", [b"EXCEPTION NOTICE", b"binary object code versions"]),
        ):
            notice = (stage / "notices" / (name + ".txt")).read_bytes()
            for phrase in phrases:
                self.assertTrue(phrase in notice, (name, phrase))


if __name__ == "__main__":
    unittest.main()
