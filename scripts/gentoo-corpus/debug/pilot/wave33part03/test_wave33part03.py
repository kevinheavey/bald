"""Run directly. See README.md for the two pinned, offline integration checks."""

import argparse
import bz2
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest

import extract_wave33part03 as wave
import review_notices

# Regular files (including supplements), ranges or whole files, unique excerpts, review gaps.
COUNTS = {
    "app-admin/hddtemp-0.3_beta15-r29": (172, 158, 132, 26),
    "media-gfx/fbida-2.14_p20241216-r1": (169, 64, 56, 140),
    "media-libs/libcanberra-0.30-r8": (108, 72, 31, 7),
    "media-plugins/qmmp-plugin-pack-2.4.0": (503, 157, 40, 325),
    "media-sound/xwax-1.9": (83, 77, 10, 8),
    "media-video/untrunc-0_pre20261202": (56, 20, 19, 37),
    "x11-themes/adwaita-qt-1.4.2-r2": (115, 92, 33, 19),
}


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Wave33Part03(unittest.TestCase):
    def test_scope(self):
        self.assertEqual(wave.TARGETS.keys(), COUNTS.keys())
        self.assertEqual(wave.SOURCE, "d816a027f196fc4fa25e17e3fa50815deac0e394")
        self.assertEqual(wave.PUBLIC, "74401795299e7be1654b8dd0f72a8b41ab0f639e")
        self.assertEqual(wave.PART, "gentoo-debug/recovery-20261230/w001/part-01")

    def test_corrupt_index(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "SHA256SUMS").write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                wave.build(root, root / "out")
            self.assertFalse((root / "out").exists())

    def test_bad_members(self):
        alias = tarfile.TarInfo("root/alias")
        alias.type, alias.linkname = tarfile.SYMTYPE, "file"
        regular = tarfile.TarInfo("root/file")
        for entries, links in (
            ([regular, regular], {}),
            ([tarfile.TarInfo("root/../file")], {}),
            ([tarfile.TarInfo("other/name")], {}),
            ([regular, alias], {}),
            ([alias], {"root/alias": "file"}),
            ([regular], {"root/alias": "file"}),
        ):
            with self.subTest(entries=entries):
                buf = io.BytesIO()
                with tarfile.open(fileobj=buf, mode="w") as tar:
                    for item in entries:
                        tar.addfile(item)
                with self.assertRaises(ValueError):
                    wave.unpack(buf.getvalue(), "root", links)

    def test_bad_selectors(self):
        for specs, gaps in (
            (["a:0-1"], {}), (["a:1-2"], {}), (["a:"], {}),
            (["a", "*"], {}), (["b"], {}), ([], {"b": "missing"}),
        ):
            row = {"root": "r", "members": specs, "gaps": gaps}
            with self.subTest(specs=specs), self.assertRaises(ValueError):
                wave.select("a/b-1", row, {"r/a": b"line\n"}, lambda *_: {})

    @unittest.skipUnless(os.getenv("WAVE33PART03_RELEASE"), "set WAVE33PART03_RELEASE")
    def test_indexes(self):
        import sources

        release = sources.Release(Path(os.environ["WAVE33PART03_RELEASE"]), offline=True)
        self.assertEqual(sources.REV, wave.SOURCE)
        expected = {
            (cpv, path): {"cpv": cpv, "file": path, "license": row["license"],
                          "size": size, "sha256": sha}
            for cpv, row in wave.TARGETS.items()
            for path, (size, sha) in row["files"].items()
        }
        self.assertEqual(len(expected), 10)
        actual = {k: v for k, v in release.sources.items() if k[0] in COUNTS}
        self.assertEqual(actual, expected)
        self.assertEqual(sum(len(release.configs[c]) for c in COUNTS), 11)
        for cpv, row in wave.TARGETS.items():
            self.assertTrue(release.configs[cpv])
            for config in release.configs[cpv]:
                self.assertFalse(config["base_recipe"])
                self.assertCountEqual(config["files"], row["files"])
                release.get(config["ebuild"], config["ebuild_sha256"])

    @unittest.skipUnless(os.getenv("WAVE33PART03_CACHE"), "set WAVE33PART03_CACHE")
    def test_source_disagreements(self):
        cache = Path(os.environ["WAVE33PART03_CACHE"])
        cpv = "media-sound/xwax-1.9"
        row = wave.TARGETS[cpv]
        path, = row["files"]

        def source(name):
            return (cache / name).read_bytes()

        for overrides, reason in (
            ({"members_sha256": "0" * 64}, "member inventory"),
            ({"files": {path: (1, "0" * 64)}}, "distfile mismatch"),
            ({"license": "GPL-3"}, "LICENSE mismatch"),
        ):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                wave.inputs(cpv, row | overrides, source)
        with self.assertRaisesRegex(ValueError, "Manifest mismatch"):
            wave.inputs(cpv, row, lambda n: source(n) + (b"x" if n == path else b""))

    def check_origins(self, cache, root, archive, upstream):
        files, links = {}, {}
        for name, info in archive["files"].items():
            path = cache / name
            self.assertEqual(path.stat().st_size, info["size"])
            self.assertEqual(digest(path.read_bytes()), info["sha256"])
            if "root" in info:
                with tarfile.open(path) as tar:
                    for item in tar:
                        if item.isfile():
                            files[item.name] = tar.extractfile(item).read()
                        elif item.issym():
                            links[item.name] = item.linkname
                        else:
                            self.assertTrue(item.isdir())
            else:
                self.assertEqual(info["member"], path.stem)
                with (gzip if path.suffix == ".gz" else bz2).open(path) as stream:
                    files[path.stem] = stream.read()
        self.assertEqual(links, archive["links"])
        hashes = {n: digest(b) for n, b in files.items()}
        self.assertEqual(archive["members"], hashes)
        sums = b"".join(f"{hashes[n]}  {n}\n".encode() for n in sorted(files))
        self.assertEqual(digest(sums), archive["members_sha256"])
        for name, sha in archive["tree"].items():
            files[name] = (cache / name).read_bytes()
            self.assertEqual(digest(files[name]), sha)
        self.assertLessEqual(archive["gaps"].keys(), files.keys())
        paths = {}
        for entry in archive["excerpts"]:
            data = files[entry["member"]]
            if entry["lines"] != "all":
                start, end = map(int, entry["lines"].split("-"))
                data = b"".join(data.splitlines(True)[start - 1:end])
            self.assertEqual(data, (root / entry["path"]).read_bytes(), entry)
            self.assertEqual(digest(data), entry["sha256"])
            self.assertEqual(paths.setdefault(digest(data), entry["path"]), entry["path"])
        self.assertEqual(upstream, [{"path": p, "sha256": h} for h, p in paths.items()])
        selected = {e["member"] for e in archive["excerpts"]}
        for name in archive["members"].keys() - selected:
            if name.endswith(wave.CODE + wave.RESOURCES):
                self.assertIn(name, archive["gaps"])

    def check_review(self, root, owners):
        recipes = [{"cpv": cpv, "effective": {"LICENSE": owner["license"]}}
                   for cpv, owner in owners.items()]
        (root / "recipes").write_text(json.dumps(recipes))
        (root / "base").write_text("[]")
        (root / "captures").mkdir()
        stage = root / "stage"
        sources = root / "out/sources"
        draft = review_notices.review(argparse.Namespace(
            recipes=root / "recipes", base_recipes=root / "base",
            captures=root / "captures", evidence=root / "out/evidence.json",
            sources=sources, public_part=None, out=stage,
        ))
        self.assertCountEqual(draft["issues"], [
            f"{cpv}: {issue}" for cpv in COUNTS
            for issue in ("no selected records", "unknown RESTRICT")
        ])
        self.assertEqual(draft["uncovered"], {cpv: [] for cpv in COUNTS})
        self.assertTrue(draft["review_required"])
        self.assertEqual(len(draft["files"]), 13)
        for path, sha in draft["files"].items():
            self.assertEqual(digest((stage / path).read_bytes()), sha)
        notices = {}
        for cpv, owner in owners.items():
            self.assertIs(draft["owners"][cpv]["redistributable"], False)
            for note in owner["exceptions"]:
                self.assertTrue(any(note in w for w in draft["warnings"]))
            combined = [cpv.encode(), owner["license"].encode()]
            for item in owner["upstream"]:
                path = sources / item["path"]
                combined.extend([path.name.encode(), path.read_bytes()])
            path = stage / "notices" / (cpv.replace("/", "__") + ".txt")
            self.assertEqual(path.read_bytes(), b"\n\n".join(combined))
            notices[cpv.split("/")[0]] = path.read_bytes().decode("utf-8")
            for key, item in owner["texts"].items():
                data = (stage / "notices" / (key + ".txt")).read_bytes()
                self.assertEqual(data, (sources / item["path"]).read_bytes())
                self.assertEqual(digest(data), item["sha256"])
        for category, phrases in {
            "app-admin": ("Frederic LOCHON", "when this file is copied by Bison",
                          "debianized by Aurelien Jarno", "Bruno Haible"),
            "media-gfx": ("Chris D. Peterson", "the name of the X Consortium",
                          "The Open Group", "Guido Vollbeding", "Ben Jackson"),
            "media-libs": ("Nokia Corporation", "Joe Marcus Clarke", "GPLWithACException",
                           "constitutes the Autoconf Macro", "built using GNU Libtool"),
            "media-plugins": ("Massimino Pascal", "make my name being visible",
                              "LGPL Licence.", "when this file is copied by Bison",
                              "H. Dietz and R. Fisher", "from Dave Chapman"),
            "media-sound": ("Change to the license to GPL version 3", "Mark Hills",
                            "This requires a separate license."),
            "media-video": ("Federico Ponchio", "Copyright 2006 puck_lock",
                            "either version 2 or its successor", "stackoverflow.com"),
            "x11-themes": ("Thomas Luebking", "Version 2.1, February 1999",
                           "COPYING-CMAKE-SCRIPTS", "copied from kwin::geometry"),
        }.items():
            for phrase in phrases:
                self.assertIn(phrase, notices[category], (category, phrase))
        self.assertIn("jpeg__90__transupp.c", notices["media-gfx"])
        self.assertIn(b"this software is based in part", (stage / "notices/IJG.txt").read_bytes())

    @unittest.skipUnless(os.getenv("WAVE33PART03_CACHE"), "set WAVE33PART03_CACHE")
    def test_release(self):
        cache = Path(os.environ["WAVE33PART03_CACHE"])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            out = root / "out"
            wave.build(cache, out)
            wave.build(cache, root / "repeat")
            for path in out.rglob("*"):
                if path.is_file():
                    other = root / "repeat" / path.relative_to(out)
                    self.assertEqual(path.read_bytes(), other.read_bytes())
            data = (out / "evidence.json").read_bytes()
            self.assertEqual(digest(data),
                             "8e221d30ea927fb3177db17347c66393c869046074783abe349b91c5f9f75e4f")
            doc = review_notices.decode(data)
            self.assertEqual(doc["packages"], {})
            self.assertEqual(doc["owners"].keys(), COUNTS.keys())
            self.assertEqual(doc["archives"].keys(), COUNTS.keys())
            for cpv, owner in doc["owners"].items():
                self.assertNotIn("restrict", owner)
                archive = doc["archives"][cpv]
                self.assertEqual((len(archive["members"]), len(archive["excerpts"]),
                                  len(owner["upstream"]), len(archive["gaps"])), COUNTS[cpv])
                self.check_origins(cache, out / "sources", archive, owner["upstream"])
                for key, item in owner["texts"].items():
                    original = (cache / "gentoo/licenses" / key).read_bytes()
                    self.assertEqual((out / "sources" / item["path"]).read_bytes(), original)
                    if key in {"GPL-2", "GPL-3", "LGPL-2.1"}:
                        self.assertEqual(original, (cache / "part/notices" / (key + ".txt")).read_bytes())
            self.check_review(root, doc["owners"])


if __name__ == "__main__":
    unittest.main()
