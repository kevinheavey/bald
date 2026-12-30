"""Test the extractor with synthetic tars and, when supplied, an offline cache."""

from hashlib import sha256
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

import extract
from review_notices import review

CACHE = None
GNOME = "app-dicts/gnome-dictionary-40.0-r1"
PANGO = "dev-cpp/pangomm-2.56.2"
DFARC = "games-util/dfarc-3.14-r2"
GOGGLES = "media-sound/gogglesmm-1.2.5-r1"
XOSCOPE = "sci-electronics/xoscope-2.3"
# LICENSE, USE rows, regular members, selected members, unselected code, excerpts
EXPECTED = {
    GNOME: ("GPL-2+ LGPL-2.1+ FDL-1.1+", 2, 234, 197, 9, 385),
    PANGO: ("LGPL-2.1+", 2, 530, 156, 6, 240),
    DFARC: ("GPL-3 BZIP2", 1, 128, 93, 3, 152),
    GOGGLES: ("GPL-3", 2, 1221, 942, 100, 1050),
    XOSCOPE: ("GPL-2", 1, 62, 35, 7, 73),
}


def digest(data):
    return sha256(data).hexdigest()


class MemberTests(unittest.TestCase):
    def select(self, names=("r/a", "r/b"), kind=tarfile.REGTYPE, **changes):
        contents = b"credit\r\nmore\n"
        hashes = {key: digest(contents) for key in ("a", "b")}
        target = dict(root="r", ranges={"1-1": "a"},
                      members_sha256=extract.digest_map({"a": hashes["a"]}),
                      inventory_sha256=extract.digest_map(hashes))
        with io.BytesIO() as data:
            with tarfile.open(fileobj=data, mode="w") as archive:
                for name in names:
                    item = tarfile.TarInfo(name)
                    item.type = kind
                    item.size = len(contents) if item.isfile() else 0
                    archive.addfile(item, io.BytesIO(contents))
            data.seek(0)
            with tarfile.open(fileobj=data) as archive:
                return extract.selections(archive, target | changes)

    def test_reject_unsafe_or_ambiguous_input(self):
        for path in ("/r/a", "r/../a", "else/a", "r//a", "r/./a", "r/a\n", "r/a\\b"):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "member path"):
                self.select([path])
        for kind in (tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.FIFOTYPE):
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "regular"):
                self.select(kind=kind)
        with self.assertRaisesRegex(ValueError, "duplicate member"):
            self.select(["r/a", "r/a"])
        for names in ("a a", "missing"):
            with self.assertRaisesRegex(ValueError, "selection"):
                self.select(ranges={"all": names})

    def test_full_members_and_inventory(self):
        # Even a correct first line is insufficient to identify the full member.
        with self.assertRaisesRegex(ValueError, "member hash mismatch"):
            self.select(members_sha256=extract.digest_map({"a": digest(b"credit\r\n")}))
        with self.assertRaisesRegex(ValueError, "inventory hash mismatch"):
            self.select(["r/a", "r/b", "r/extra"])
        with self.assertRaisesRegex(ValueError, "member hash mismatch"):
            self.select(ranges={"1-1": "b"})
        files, spans, selected, other = self.select()
        self.assertEqual(set(selected), {"a"})
        self.assertEqual(set(other), {"b"})
        self.assertEqual(list(extract.excerpts(files["a"], spans["a"])), [(".L1-1", b"credit\r\n")])
        with self.assertRaisesRegex(ValueError, "invalid line range"):
            list(extract.excerpts(files["a"], "1-3"))

    def test_embedded_text(self):
        data = b"\x00AB\x00"
        self.assertEqual(list(extract.fragments(data, "B2-3.Title")), [(".B2-3.Title", b"AB")])
        for bad in ("B0-2.Title", "B3-2.Title", "B2-5.Title", "B2-3../Title"):
            with self.assertRaisesRegex(ValueError, "invalid byte"):
                list(extract.fragments(data, bad))

    def test_offline_cache_miss_and_existing_output(self):
        with tempfile.TemporaryDirectory() as tmp, patch("sources.urlopen") as network:
            root = Path(tmp)
            with self.assertRaisesRegex(ValueError, "offline cache miss"):
                extract.prepare(root, root / "out")
            self.assertFalse((root / "out").exists())
            with self.assertRaises(FileExistsError):
                extract.prepare(root, root)
            network.assert_not_called()


class CacheTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if CACHE is None:
            raise unittest.SkipTest("pass a populated cache for the five pinned owners")
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name)
        cls.out = cls.root / "review"
        with patch("sources.urlopen", side_effect=AssertionError("network access")), \
             patch("subprocess.check_output", side_effect=AssertionError("curl access")):
            cls.evidence = extract.prepare(CACHE, cls.out)
        cls.audit = json.loads((cls.out / "members.json").read_bytes())
        cls.release = extract.Release(CACHE, offline=True)

    def test_release_and_recipe_mismatches(self):
        release = self.release
        target = extract.TARGETS[GNOME]
        with self.assertRaisesRegex(ValueError, "configurations"):
            extract.inputs(release, GNOME, target | {"uses": target["uses"][:1]})
        with self.assertRaisesRegex(ValueError, "source row"):
            extract.inputs(release, GNOME, target | {"size": target["size"] + 1})
        with patch.dict(release.sources[GNOME, target["file"]], license="GPL-2"):
            with self.assertRaisesRegex(ValueError, "LICENSE"):
                extract.inputs(release, GNOME, target | {"license": "GPL-2"})
        with self.assertRaisesRegex(ValueError, "recipe files"):
            extract.inputs(release, GNOME, target | {"patches": {}})
        with self.assertRaisesRegex(ValueError, "inherit"):
            extract.inputs(release, GNOME, target | {"eclasses": {}})
        with patch.dict(release.hashes, {"sources.parquet": "0" * 64}):
            with self.assertRaisesRegex(ValueError, "pilot and source"):
                extract.pilot_index(CACHE, release, False)

    def test_changed_bytes_and_shortened_notice(self):
        # Use private copies for the damage tests. Never write to the input cache.
        pilot = self.root / extract.PUBLIC / extract.PART
        pilot.mkdir(parents=True)
        (pilot / "SHA256SUMS").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "cache mismatch"):
            extract.pilot_index(self.root, self.release, False)
        manifest, = [f for f in self.audit[GNOME]["tree"] if f.endswith("/Manifest")]
        path = self.release.get(extract.TARGETS[GNOME]["file"])
        data = path.read_bytes()
        with self.assertRaisesRegex(ValueError, "Manifest mismatch"):
            extract.check_manifest(self.release.get(manifest).read_text(), "DIST",
                                   path.name, data[:-1] + bytes([data[-1] ^ 1]))
        target = extract.TARGETS[GNOME]
        ranges = target["ranges"].copy()
        ranges["1-1"] = "COPYING"
        ranges["all"] = ranges["all"].removeprefix("COPYING ")
        with patch.dict(target, ranges=ranges), self.assertRaisesRegex(ValueError, "excerpt hash"):
            extract.prepare(CACHE, self.root / "invalid")
        self.assertFalse((self.root / "invalid").exists())

    def test_full_inventories_and_attribution(self):
        self.assertEqual(self.audit.keys(), EXPECTED.keys())
        self.assertEqual(self.evidence, json.loads((self.out / "owners.json").read_bytes()))
        self.assertEqual(self.evidence["owners"].keys(), EXPECTED.keys())
        self.assertEqual(self.evidence["packages"], {})
        self.assertEqual(len({t for o in self.evidence["owners"].values() for t in o["texts"]}), 15)
        for cpv, record in self.audit.items():
            with self.subTest(cpv=cpv):
                owner = self.evidence["owners"][cpv]
                self.assertEqual(set(owner), {"license", "upstream", "texts", "exceptions"})
                selected, other = record["members"], record["other_members"]
                self.assertFalse(selected.keys() & other.keys())
                self.assertEqual((owner["license"], len(record["uses"]), len(selected | other),
                                  len(selected), len(record["unselected"]), len(owner["upstream"])),
                                 EXPECTED[cpv])
                root = extract.TARGETS[cpv]["root"] + "/"
                archive = CACHE / record["revision"] / record["archive"]
                self.assertEqual(archive.stat().st_size, record["size"])
                self.assertEqual(digest(archive.read_bytes()), record["sha256"])
                with tarfile.open(archive) as tar:
                    members = {m.name: tar.extractfile(m).read() for m in tar if m.isfile()}
                self.assertEqual({n.removeprefix(root): digest(b) for n, b in members.items()},
                                 selected | other)
                for name, sha in record["tree"].items():
                    members[name] = (CACHE / record["revision"] / name).read_bytes()
                    self.assertEqual(digest(members[name]), sha)
                self.assertEqual({root + n for n in selected},
                                 record["excerpts"].keys() - record["tree"].keys())
                self.check_excerpts(record, members, owner)

    def check_excerpts(self, record, members, owner):
        markers = re.compile(
            rb"copyright (?:\(c\)|[0-9])|public domain\.|redistribute it|"
            rb"permission is (?:hereby )?granted|translator[-_]credits", re.I
        )
        expected = {}
        for name, data in members.items():
            lines = data.splitlines(keepends=True)
            covered = set()
            passages = []
            for span, sha in record["excerpts"].get(name, {}).items():
                if span == "all":
                    content, suffix = data, ""
                    covered.update(range(len(lines)))
                elif span.startswith("B"):
                    bounds, label = span[1:].split(".")
                    first, last = map(int, bounds.split("-"))
                    content, suffix = data[first - 1:last], "." + span
                    self.assertNotIn(b"\0", content)
                    if name.endswith(".png"):
                        field = label.encode() + b"\0" + content
                        self.assertIn(len(field).to_bytes(4, "big") + b"tEXt" + field, data)
                    elif name.endswith(".mo"):
                        catalog = members[name[:-3] + ".po"]
                        header = catalog.split(b'msgstr ""\n', 1)[1].split(b"\n\n")[0]
                        lines_po = [json.loads(line).encode() for line in header.splitlines()
                                    if not line.startswith(b'"POT-Creation-Date:')]
                        self.assertEqual(content, b"".join(lines_po))
                else:
                    first, last = map(int, span.split("-"))
                    content = b"".join(lines[first - 1:last])
                    suffix = f".L{span}"
                    covered.update(range(first - 1, last))
                passages.append(content)
                self.assertEqual(digest(content), sha, (name, span))
                path = "wave35part02/" + name.replace("/", "__") + suffix
                self.assertNotIn(path, expected)
                self.assertEqual((self.out / "sources" / path).read_bytes(), content)
                expected[path] = sha
            if name.endswith((".c", ".cc", ".h", ".hpp", ".cpp", ".hg", ".ccg", ".po", ".pot")):
                for i, line in enumerate(lines):
                    if markers.search(line):
                        self.assertIn(i, covered, (name, i + 1))
                if not name.endswith((".po", ".pot")):
                    for comment in re.findall(rb"/\*.*?\*/", data, re.S):
                        if markers.search(comment):
                            self.assertTrue(any(comment in part for part in passages), name)
        self.assertEqual(len(expected), len(owner["upstream"]))
        self.assertEqual({v["path"]: v["sha256"] for v in owner["upstream"]}, expected)

    def test_review(self):
        recipes = [dict(cpv=c, effective={"LICENSE": v[0]}) for c, v in EXPECTED.items()]
        args = SimpleNamespace(recipes=self.root / "recipes", base_recipes=self.root / "base",
                               captures=self.root / "empty", public_part=None,
                               sources=self.out / "sources", evidence=self.out / "owners.json",
                               out=self.root / "draft")
        args.recipes.write_text(json.dumps(recipes))
        args.base_recipes.write_text("[]")
        args.captures.mkdir()
        result = review(args)
        self.assertTrue(result["review_required"])
        self.assertCountEqual(result["issues"], [
            f"{cpv}: {issue}" for cpv in EXPECTED
            for issue in ("no selected records", "unknown RESTRICT")
        ])
        markers = {
            GNOME: (b"Red Hat", b"gtksourceview", b"GNU Library General Public",
                    b"GNOME Design Team", b"Internet Society", b"Attribution-ShareAlike 3.0",
                    b"Free Documentation License (GFDL)", b"Jan Beich"),
            PANGO: (b"gtkmm Development Team", b"gmmproc 2.86.0", b"Openismus",
                    b"Touch Punch", b"gtkmm_logo.png", b"generate_defs_pango.cc",
                    b"tagfile-to-devhelp2.xsl"),
            DFARC: (b"complete source code for the DB software", b"statement of intent",
                    b"Seth A. Robinson", b"bzip2/libbzip2 version 1.0.6",
                    b"wxWidgets-2.8.8/src/common/filefn.cpp", b"Ulrich Drepper"),
            GOGGLES: (b"Relinking Exemption", b"This software uses the FOX Toolkit Library",
                      b"LGPL3", b"Aladdin Enterprises", b"David Hammerton", b"Josh Coalson",
                      b"Xiph.Org Foundation", b"Markus G. Kuhn", b"Nicolas PARLANT",
                      b"Jakub Steiner", b"Lapo Calamandrei", b"GNOME-Colors", b"licenses/GPL/2.0/"),
            XOSCOPE: (b"Brent Baccala", b"Jeff Tranter", b"Philip VanBaren", b"NO WARRANTY",
                      b"GNU Libtool", b"supporting", b"As a special exception"),
        }
        for cpv, terms in markers.items():
            owner = self.evidence["owners"][cpv]
            self.assertFalse(result["owners"][cpv]["redistributable"])
            for note in owner["exceptions"]:
                self.assertTrue(any(note in w for w in result["warnings"]))
            notices = args.out / "notices"
            notice = (notices / (cpv.replace("/", "__") + ".txt")).read_bytes()
            for term in terms:
                self.assertTrue(term in notice, (cpv, term))
            if cpv == GNOME:
                self.assertEqual(notice.count(b"GNOME Design Team"), 4)
            if cpv == GOGGLES:
                self.assertEqual(notice.count(b".Header\n\nProject-Id-Version:"), 7)
            if cpv == XOSCOPE:
                self.assertEqual(notice.count(b"Public domain."), 2)
            for token in owner["texts"]:
                self.assertEqual((notices / (token + ".txt")).read_bytes(),
                                 self.release.get("gentoo/licenses/" + token).read_bytes())
        path = args.sources / self.evidence["owners"][GNOME]["upstream"][0]["path"]
        old = path.read_bytes()
        try:
            path.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                review(args)
        finally:
            path.write_bytes(old)


if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        CACHE = Path(sys.argv.pop(1))
    unittest.main()
