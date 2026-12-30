"""Run with a cache populated by extract.py --fetch. Tests never download."""

import hashlib
import io
import json
from pathlib import Path
import re
import sys
import tarfile
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch
import zlib

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.wave35part03 import extract
import review_notices

CACHE = None
KLAVARO = "app-misc/klavaro-3.14"
GEAR = "dev-libs/libgaminggear-0.15.1"
DECODER = "games-util/wxchtdecoder-1.5a-r3"
OWNTONE = "media-sound/owntone-29.2"
GRSYNC = "x11-misc/grsync-1.3.1"


def sha(data):
    return hashlib.sha256(data).hexdigest()


class Selections(unittest.TestCase):
    def test_ranges(self):
        raw = b"first\r\n\xff\nlast"
        self.assertEqual(list(extract.slices(raw, "all")), [("", raw)])
        self.assertEqual(list(extract.slices(raw, "1-2 3-3")),
                         [(".L1-2", b"first\r\n\xff\n"), (".L3-3", b"last")])
        self.assertEqual(list(extract.slices(raw, "bytes 0-1 7-8")),
                         [(".B0-1", b"f"), (".B7-8", b"\xff")])
        for spans in ("", "0-1", "1-4", "1-2 2-3", "bytes ", "bytes 0-0", "bytes 8-99",
                      "bytes 0-4 3-5", "bytes 1-2 0-1"):
            with self.subTest(spans=spans), self.assertRaises(ValueError):
                list(extract.slices(raw, spans))

    def test_archive(self):
        notice = ("root/a", b"notice\nbody")
        other = ("root/b", b"else")
        selected = {"a": sha(notice[1])}
        target = dict(root="root", ranges={"1-1": "a"},
                      members_sha256=extract.digest(selected),
                      inventory_sha256=extract.digest({**selected, "b": sha(other[1])}))

        def read(*entries):
            with io.BytesIO() as data:
                with tarfile.open(fileobj=data, mode="w") as archive:
                    for name, content in entries:
                        item = tarfile.TarInfo(name)
                        if content is None:
                            item.type = tarfile.SYMTYPE
                            item.linkname = "b"
                            archive.addfile(item)
                        else:
                            item.size = len(content)
                            archive.addfile(item, io.BytesIO(content))
                data.seek(0)
                with tarfile.open(fileobj=data) as archive:
                    return extract.selections(archive, target)

        self.assertEqual(read(other, notice)[1], selected)
        for items, reason in [
            ([other], "missing"),
            ([notice, notice], "duplicate"),
            ([("root/a", None)], "regular"),
            ([("root/../a", b"")], "unsafe"),
            ([("wrong/a", b"")], "unsafe"),
            ([("root/a", b"notice\nchanged"), other], "hash mismatch"),
            ([notice, ("root/b", b"changed")], "hash mismatch"),
        ]:
            with self.subTest(items=items), self.assertRaisesRegex(ValueError, reason):
                read(*items)
        target["ranges"]["all"] = "a"
        with self.assertRaisesRegex(ValueError, "duplicate"):
            read(notice, other)

    def test_empty_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            with patch("sources.urlopen", side_effect=AssertionError("unexpected download")):
                with self.assertRaisesRegex(ValueError, "offline cache miss"):
                    extract.prepare(root / "absent", root / "out")
            self.assertEqual(list(root.iterdir()), [])


class PinnedEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if CACHE is None:
            raise unittest.SkipTest("pass the populated CACHE to exercise all five packages")
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.out = cls.root / "evidence"
        cls.sources = cls.out / "sources"
        with patch("sources.urlopen", side_effect=AssertionError("network")), \
                patch("subprocess.check_output", side_effect=AssertionError("curl")):
            evidence = extract.prepare(CACHE, cls.out)
        cls.audit = json.loads((cls.out / "members.json").read_bytes())
        cls.owners = evidence["owners"]
        cls.release = CACHE / extract.REV

    def test_pins(self):
        self.assertEqual(extract.REV, "d816a027f196fc4fa25e17e3fa50815deac0e394")
        self.assertEqual(extract.PUBLIC, "74401795299e7be1654b8dd0f72a8b41ab0f639e")
        self.assertEqual(extract.PART, "gentoo-debug/recovery-20261230/w001/part-01")
        readme = Path(__file__).with_name("README.md").read_text(encoding="utf-8")
        for name in ("owners.json", "members.json"):
            self.assertIn(f"{sha((self.out / name).read_bytes())}  {name}", readme)
        counts = {
            KLAVARO: ("GPL-3+", 1, 327, 119, 1, 162),
            GEAR: ("GPL-2", 2, 178, 152, 1, 174),
            DECODER: ("GPL-2+", 1, 37, 25, 1, 52),
            OWNTONE: ("GPL-2", 1, 344, 182, 101, 325),
            GRSYNC: ("GPL-2", 1, 65, 42, 4, 87),
        }
        self.assertEqual(self.audit.keys(), counts.keys())
        self.assertEqual(self.owners.keys(), counts.keys())
        for cpv, record in self.audit.items():
            owner = self.owners[cpv]
            self.assertEqual((owner["license"], len(record["configurations"]),
                              len(record["inventory"]), len(record["members"]),
                              len(record["unselected"]), len(owner["upstream"])), counts[cpv])
            self.assertEqual(set(owner), {"license", "upstream", "texts", "exceptions"})
            self.assertEqual(record["license"], owner["license"])
            self.assertEqual(record["use"] is None, cpv == GEAR)
            for path, digest in record["tree"].items():
                self.assertEqual(sha((self.release / path).read_bytes()), digest)
            for token, item in owner["texts"].items():
                self.assertEqual(self.checked(item), (self.release / "gentoo/licenses" / token).read_bytes())
        with self.assertRaisesRegex(ValueError, "output must be new"):
            extract.prepare(CACHE, self.out)

    def checked(self, item):
        return review_notices.checked(self.sources, item["path"], item["sha256"])

    def check_markers(self, cpv, record, data, untouched):
        marker = re.compile(rb"copyright\s+(?:\(c\)|[12]\d{3})|special exception|"
                            rb"SPDX-License-Identifier|public domain|general public licen[cs]e|"
                            rb"redistribution and use|permission is hereby|all rights reserved", re.I)
        for name, raw in data.items():
            if not name.endswith(extract.CODE):
                continue
            selected = set()
            for label in record["excerpts"].get(name, {}):
                if label.startswith(".L"):
                    lo, hi = map(int, label[2:].split("-"))
                    selected.update(range(lo, hi + 1))
            for i, line in enumerate(raw.splitlines(), 1):
                if marker.search(line):
                    self.assertIn(i, selected, (name, i))
        if cpv == OWNTONE:
            self.check_image_credits(data)
            generated = [data[k] for k in untouched if k.endswith((".pb-c.c", ".pb-c.h"))]
            self.assertEqual(len(generated), 42)
            self.assertTrue(all(b"Generated by the protocol buffer compiler" in b for b in generated))
            self.assertEqual(sum(b"Generated from:" in b for b in generated), 40)
            self.assertFalse(any(k.endswith(".proto") for k in data))

    def check_image_credits(self, data):
        # These compressed IPTC credits remain private review notes.
        credits = []
        for name, raw in data.items():
            if not name.endswith(".png"):
                continue
            _, tag, payload = raw.partition(b"zTXtRaw profile type iptc\x00\x00")
            if tag:
                profile = zlib.decompress(payload).splitlines()
                fields = bytes.fromhex(b"".join(profile[3:]).decode("ascii"))
                self.assertIn(b"\x1c\x02\x6e\x00\x03RFG", fields)  # IPTC 2:110, Credit
                credits.append(Path(name).stem)
        self.assertCountEqual(credits, ["favicon-16x16", "favicon-32x32", "mstile-150x150",
                                        "android-chrome-192x192", "android-chrome-512x512"])
        notes = " ".join(self.owners[OWNTONE]["exceptions"])
        self.assertTrue(all(name in notes for name in credits))

    def test_every_excerpt(self):
        # Recompute independently from the two verified trees, including original line endings.
        for cpv, record in self.audit.items():
            with self.subTest(cpv=cpv), tarfile.open(self.release / record["archive"]) as archive:
                data = {e.name.removeprefix(record["root"] + "/"): archive.extractfile(e).read()
                        for e in archive if e.isfile()}
                self.assertEqual({k: sha(v) for k, v in data.items()}, record["inventory"])
                self.assertEqual({k: sha(data[k]) for k in record["members"]}, record["members"])
                names = set(record["members"])
                untouched = sorted(k for k in data if k.endswith(extract.CODE) and k not in names)
                self.assertEqual(untouched, record["unselected"])
                self.check_markers(cpv, record, data, untouched)
                directory = Path(record["configurations"][0]["ebuild"]).parent
                items = []
                for name, pieces in record["excerpts"].items():
                    if name in names:
                        raw = data[name]
                    else:
                        relative = name.removeprefix("gentoo/")
                        path = Path(name) if relative.startswith("eclass/") else directory / relative
                        self.assertIn(str(path), record["tree"])
                        raw = (self.release / path).read_bytes()
                    for label, digest in pieces.items():
                        path = "wave35part03/" + record["root"] + "/" + name.replace("/", "__")
                        expected = raw
                        if label != "all":
                            path += label
                            start, end = map(int, label[2:].split("-"))
                            expected = raw[start:end] if label.startswith(".B") else b"".join(
                                raw.splitlines(keepends=True)[start - 1:end])
                        item = {"path": path, "sha256": digest}
                        self.assertEqual(self.checked(item), expected, name)
                        items.append(item)
                self.assertEqual(items, self.owners[cpv]["upstream"])

    def test_wrong_metadata_and_damage(self):
        release = extract.Release(CACHE, offline=True)
        target = extract.TARGETS[GEAR]
        row = release.sources[GEAR, target["archive"]]
        for field in ("size", "sha256", "license"):
            with self.subTest(field=field), patch.dict(row, {field: "wrong"}):
                with self.assertRaisesRegex(ValueError, "source row"):
                    extract.recipe(release, GEAR, target)
        with patch.dict(row, license="GPL-3"):
            with self.assertRaisesRegex(ValueError, "unexpected LICENSE"):
                extract.recipe(release, GEAR, dict(target, license="GPL-3"))
        with patch.dict(release.configs, {GEAR: release.configs[GEAR][:1]}):
            with self.assertRaisesRegex(ValueError, "configuration"):
                extract.recipe(release, GEAR, target)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            pilot = root / extract.PUBLIC / extract.PART
            pilot.mkdir(parents=True)
            (pilot / "SHA256SUMS").write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                extract.pilot(root, release, False)
            release.root = root
            path = root / target["archive"]
            path.parent.mkdir(parents=True)
            path.write_bytes(bytes(target["size"]))
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                release.get(target["archive"], target["sha256"], target["size"])

    def test_manifest(self):
        release = extract.Release(CACHE, offline=True)
        target = extract.TARGETS[GEAR]
        manifest = "gentoo/dev-libs/libgaminggear/Manifest"
        lines = release.get(manifest).read_text().splitlines()
        real_get = release.get
        modified = self.root / "modified"

        def read(name, *args):
            return modified if name == manifest else real_get(name, *args)

        # Exercise the independent Gentoo checks even if the outer hash already passed.
        with patch.object(release, "get", read):
            for kind, column in (("EBUILD", 2), ("AUX", 4), ("DIST", 6), ("MISC", 4)):
                with self.subTest(kind=kind):
                    rows = [line.split() for line in lines]
                    next(r for r in rows if r[0] == kind)[column] = "0"
                    modified.write_text("\n".join(" ".join(r) for r in rows))
                    with self.assertRaisesRegex(ValueError, "Manifest mismatch"):
                        extract.recipe(release, GEAR, target)
            modified.write_text("\n".join([*lines, lines[0]]))
            with self.assertRaisesRegex(ValueError, "duplicate Manifest"):
                extract.recipe(release, GEAR, target)

    def test_late_failure(self):
        out = self.root / "partial"
        with patch.dict(extract.TARGETS[GRSYNC], members_sha256="0" * 64):
            with self.assertRaisesRegex(ValueError, "member hash mismatch: grsync"):
                extract.prepare(CACHE, out)
        self.assertFalse(out.exists())

    def test_review(self):
        evidence = self.out / "owners.json"
        self.assertEqual(json.loads(evidence.read_bytes()), {"packages": {}, "owners": self.owners})
        args = SimpleNamespace(recipes=self.root / "recipes", base_recipes=self.root / "base",
                               sources=self.sources, evidence=evidence, captures=self.root,
                               public_part=None, out=self.root / "draft")
        args.recipes.write_text(json.dumps([dict(cpv=c, effective={"LICENSE": owner["license"]})
                                            for c, owner in self.owners.items()]))
        args.base_recipes.write_text("[]")
        result = review_notices.review(args)
        self.assertCountEqual(result["issues"], [
            f"{c}: {issue}" for c in self.owners
            for issue in ("no selected records", "unknown RESTRICT")
        ])
        self.assertTrue(result["review_required"])
        self.assertFalse(any(o["redistributable"] for o in result["owners"].values()))
        for cpv, owner in self.owners.items():
            for note in owner["exceptions"]:
                self.assertTrue(any(note in warning for warning in result["warnings"]))
        notices = args.out / "notices"
        drafts = {c: (notices / (c.replace("/", "__") + ".txt")).read_bytes() for c in self.owners}
        for cpv, terms in {
            KLAVARO: (b"GPL-3.0+ and GFDL-1.3", b"CC0-1.0", b"Free Software Foundation 2008-2021"),
            GEAR: (b"Linux-3.8", b"Jiri Kosina", b"Frank Zhao", b"Mark James", b"roccat-tools"),
            DECODER: (b"emuWorks", b"Ratliff", b"Version 3, 29", b"Version 2, June"),
            OWNTONE: (b"Numerical Recipes", b"L-GPL 2.1", b"libevhtp", b"Denis Pushkarev",
                      b"librespot-c__src__commands.c", b"ffmpeg (rtmpdh.c)", b"Dr\xef\xbf\xbdge"),
            GRSYNC: (b"Army Research Laboratory", b"Gadotti", b"X Consortium", b"GPL v2", b"\r\n"),
        }.items():
            for term in terms:
                self.assertIn(term, drafts[cpv], (cpv, term))
        self.assertEqual(drafts[KLAVARO].count(b"Calamandrei"), 6)
        self.assertEqual(drafts[OWNTONE].count(b"Bison parser skeleton and distribute"), 8)
        self.assertEqual(drafts[OWNTONE].count(b"From librespot-golang"), 2)
        self.assertEqual(drafts[OWNTONE].count(b'beets plugin "mpdstats"'), 2)
        self.assertIn(b"EXCEPTION NOTICE", (notices / "wxWinLL-3.txt").read_bytes())
        for item in (self.owners[OWNTONE]["upstream"][0], self.owners[DECODER]["texts"]["wxWinLL-3"]):
            path = args.sources / item["path"]
            original = path.read_bytes()
            try:
                path.write_bytes(b"changed")
                with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                    review_notices.review(args)
            finally:
                path.write_bytes(original)


if __name__ == "__main__":
    if sys.argv[1:] and not sys.argv[1].startswith("-"):
        CACHE = Path(sys.argv.pop(1))
    unittest.main()
