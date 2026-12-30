"""Offline unit tests, plus full archive and reviewer checks with a populated CACHE."""

import hashlib
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.wave35part07 import extract
from review_notices import review
import sources

CACHE = None
LCDF = "app-text/lcdf-typetools-2.110"
QGIT = "dev-vcs/qgit-2.13"
AUDACIOUS = "media-plugins/audacious-plugins-4.6.2"
YAROCK = "media-sound/yarock-1.5.1-r1"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def archive(path, entries):
    with tarfile.open(path, "w") as stream:
        for name, kind, data in entries:
            entry = tarfile.TarInfo(name)
            entry.type = kind
            entry.size = len(data)
            stream.addfile(entry, io.BytesIO(data))


class Wave35Part07(unittest.TestCase):
    def test_offline_and_new_output(self):
        with (tempfile.TemporaryDirectory() as tmp,
              patch("sources.urlopen", side_effect=AssertionError),
              patch("subprocess.check_output", side_effect=AssertionError)):
            root = Path(tmp)
            out = root / "new"
            with self.assertRaisesRegex(ValueError, "offline cache miss"):
                extract.prepare(root / "cache", out)
            self.assertFalse(out.exists())
            with self.assertRaisesRegex(ValueError, "OUT must be new"):
                extract.prepare(root / "cache", root)

    def test_members(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "test.tar"
            good = ("root/a", tarfile.REGTYPE, b"A")
            for name, kind in [
                ("root/a", tarfile.REGTYPE), ("root/a", tarfile.DIRTYPE),
                ("root/../x", tarfile.REGTYPE), ("root//x", tarfile.REGTYPE),
                ("/other", tarfile.DIRTYPE), ("other/a", tarfile.REGTYPE),
                ("root/link", tarfile.SYMTYPE), ("root/link", tarfile.LNKTYPE),
            ]:
                with self.subTest(name=name, kind=kind):
                    archive(path, [good, (name, kind, b"")])
                    with tarfile.open(path) as stream, self.assertRaises(ValueError):
                        extract.members(stream, "root")

    def test_selections(self):
        data = b"/* Author: \xff\r\n */\r\nint a;\n"
        header = b"/* Author: \xff\r\n */\r\n"
        selected = {"a.c": {"1-2": digest(header)}}
        spec = dict(root="", ranges={}, sha256="", size=0,
                    members_sha256=extract.pin({"a.c": digest(data), "b": digest(b"b")}),
                    excerpts_sha256=extract.pin(selected))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "test.tar"
            entry = ("a.c", tarfile.REGTYPE, data)
            archive(path, [entry, ("b", tarfile.REGTYPE, b"b")])

            def record(_, content):
                return digest(content)

            result = extract.selections(path, spec, record)
            self.assertEqual(result["excerpts"], selected)
            self.assertEqual(result["no_terms"], ["a.c"])
            for ranges, error in [
                ({"1-1": "absent"}, "missing selected"),
                ({"1-1": "a.c a.c"}, "duplicate key"),
                ({"2-4": "a.c"}, "invalid line range"),
                ({"all": "a.c"}, "excerpt hash mismatch"),
            ]:
                with self.subTest(ranges=ranges), self.assertRaisesRegex(ValueError, error):
                    extract.selections(path, dict(spec, ranges=ranges), record)
            archive(path, [entry, ("b", tarfile.REGTYPE, b"x")])
            with self.assertRaisesRegex(ValueError, "member hash mismatch"):
                extract.selections(path, spec, record)


class Wave35Part07Cache(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if CACHE is None:
            raise unittest.SkipTest("pass a populated CACHE to verify the four CPVs")
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.out = cls.root / "evidence"
        with (patch("sources.urlopen", side_effect=AssertionError),
              patch("subprocess.check_output", side_effect=AssertionError)):
            extract.prepare(CACHE, cls.out)
        cls.audit = json.loads((cls.out / "members.json").read_bytes())
        cls.evidence = json.loads((cls.out / "owners.json").read_bytes())

    def test_reject_inconsistent_inputs(self):
        release = sources.Release(CACHE, offline=True)
        target = extract.TARGETS[AUDACIOUS]
        with self.assertRaisesRegex(ValueError, "unexpected LICENSE"):
            extract.package(release, AUDACIOUS, dict(target, license="BSD"), None)
        with patch.dict(release.configs[AUDACIOUS][1], files=[]):
            with self.assertRaisesRegex(ValueError, "source configuration"):
                extract.package(release, AUDACIOUS, target, None)
        name = next(iter(target["archives"]))
        with patch.dict(release.sources[AUDACIOUS, name], size=1):
            with self.assertRaisesRegex(ValueError, "source row"):
                extract.package(release, AUDACIOUS, target, lambda _, data: digest(data))
        out = self.root / "invalid"
        pilot = self.root / extract.PUBLIC / extract.PART
        pilot.mkdir(parents=True)
        (pilot / "SHA256SUMS").write_bytes(b"changed")
        with patch.object(sources, "Release", return_value=release):
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                extract.prepare(self.root, out)
        self.assertFalse(out.exists())

    def test_manifest(self):
        release = sources.Release(CACHE, offline=True)
        original = release.get
        name = "gentoo/dev-vcs/qgit/Manifest"
        bad = self.root / "bad-manifest"
        manifest = original(name).read_bytes().replace(b"DIST qgit-2.13", b"DIST other-2.13")
        bad.write_bytes(manifest)

        def get(path, *args):
            return bad if path == name else original(path, *args)

        with patch.object(release, "get", side_effect=get):
            with self.assertRaisesRegex(ValueError, "Manifest mismatch: qgit-2.13.tar.gz"):
                extract.package(release, QGIT, extract.TARGETS[QGIT], lambda _, data: digest(data))

    def test_coverage(self):
        self.assertEqual(self.audit.keys(), {LCDF, QGIT, AUDACIOUS, YAROCK})
        self.assertEqual(self.evidence["owners"].keys(), self.audit.keys())
        self.assertEqual(self.evidence["packages"], {})
        for t in self.audit.values():
            pins = t["pins"]
            self.assertEqual(pins["source_revision"], "d816a027f196fc4fa25e17e3fa50815deac0e394")
            self.assertEqual(pins["public_revision"], "74401795299e7be1654b8dd0f72a8b41ab0f639e")
            self.assertEqual(pins["part"], "gentoo-debug/recovery-20261230/w001/part-01")
        self.assertEqual([len(t["configurations"]) for t in self.audit.values()], [1, 2, 2, 2])
        self.assertEqual([len(t["build_excerpts"]) for t in self.audit.values()], [3, 8, 10, 8])
        archives = [a for t in self.audit.values() for a in t["archives"].values()]
        self.assertEqual([
            (len(a["members"]), len(a["excerpts"]), sum(map(len, a["excerpts"].values())),
             len(a["unselected"]), len(a["no_terms"])) for a in archives
        ], [(202, 122, 173, 63, 4), (180, 60, 65, 2, 55), (952, 600, 681, 89, 22),
            (17, 1, 1, 0, 0), (420, 302, 343, 17, 4)])
        self.assertEqual([len(a["no_credit"]) for a in archives], [4, 2, 6, 0, 4])
        self.assertEqual([
            sum(p.endswith((".c", ".cc", ".cpp", ".mm")) for p in a["unselected"])
            for a in archives
        ], [1, 1, 10, 0, 11])
        self.assertIn("liblcdf/strtonum.c", archives[0]["unselected"])
        self.assertEqual(len(archives[1]["qt_resources"]["src/icons.qrc"]), 79)
        self.assertIn("src/inputdialog.cpp", archives[1]["unselected"])
        self.assertIn("src/psf/psx.cc", archives[2]["no_terms"])
        self.assertEqual(archives[3]["excerpts"].keys(), {"README"})
        self.assertIn("fonts/yarock-font.ttf", archives[4]["qt_resources"]["yarock.qrc"])

    def test_original_bytes(self):
        # Re-read the complete archives independently, including the unselected members.
        root = CACHE / sources.REV
        for cpv, t in self.audit.items():
            info = self.evidence["owners"][cpv]
            saved = {i["sha256"]: (self.out / "sources" / i["path"]).read_bytes()
                     for i in info["upstream"]}
            self.assertEqual(len(saved), len(info["upstream"]))
            used = set()

            def check(data, ranges):
                for span, key in ranges.items():
                    part = data
                    if span != "all":
                        start, end = map(int, span.split("-"))
                        part = b"".join(data.splitlines(keepends=True)[start - 1:end])
                    self.assertEqual(digest(part), key)
                    self.assertEqual(saved[key], part)
                    used.add(key)

            for name, key in t["tree"].items():
                data = (root / name).read_bytes()
                self.assertEqual(digest(data), key)
                check(data, t["build_excerpts"].get(name, {}))
            for name, a in t["archives"].items():
                self.assertEqual(digest((root / name).read_bytes()), a["sha256"])
                hashes = {}
                with tarfile.open(root / name) as stream:
                    for entry in stream:
                        if entry.isfile():
                            path = str(Path(entry.name).relative_to(a["root"]))
                            data = stream.extractfile(entry).read()
                            hashes[path] = digest(data)
                            check(data, a["excerpts"].get(path, {}))
                self.assertEqual(hashes, a["members"])
            self.assertEqual(used, saved.keys())
            for token, item in info["texts"].items():
                original = (root / "gentoo/licenses" / token).read_bytes()
                self.assertEqual(digest(original), item["sha256"])
                self.assertEqual((self.out / "sources" / item["path"]).read_bytes(), original)

    def test_review(self):
        args = SimpleNamespace(recipes=self.root / "recipes", base_recipes=self.root / "base",
                               captures=self.root, public_part=None, sources=self.out / "sources",
                               evidence=self.out / "owners.json", out=self.root / "draft")
        recipes = [dict(cpv=c, effective={"LICENSE": t["license"]}) for c, t in self.audit.items()]
        args.recipes.write_text(json.dumps(recipes))
        args.base_recipes.write_text("[]")
        draft = review(args)
        self.assertCountEqual(draft["issues"], [
            f"{cpv}: {issue}" for cpv in self.audit
            for issue in ("no selected records", "unknown RESTRICT")
        ])
        self.assertTrue(draft["review_required"])
        self.assertFalse(any(o["redistributable"] for o in draft["owners"].values()))
        self.assertEqual(len(draft["files"]), 20)
        for cpv, markers in {
            LCDF: [b"only Version 2", b"OtherSubrs", b"SuperFastHash", b"special exception"],
            QGIT: [b"COPYING.rtf", b"Breeze", b"section 5", b"Sebastian Pipping",
                   b"4. Combined Works", b"5. Combined Libraries"],
            AUDACIOUS: [b"Jamie McDonald", b"Artistic License", b"bios", b"Apple Inc.", b"MAME"],
            YAROCK: [b"Clementine", b"Vladimir Kuznetsov", b"COPYING-CMAKE-SCRIPTS",
                     b"S\xe9bastien"],
        }.items():
            notice = (args.out / "notices" / (cpv.replace("/", "__") + ".txt")).read_bytes()
            if cpv == LCDF:
                self.assertEqual(notice.lower().count(b"as a special exception"), 4)
            for marker in markers:
                self.assertTrue(marker in notice, (cpv, marker))
            for note in self.evidence["owners"][cpv]["exceptions"]:
                self.assertTrue(any(w.endswith(note) for w in draft["warnings"]))
        altered = args.sources / "wave35part07/gentoo/licenses/GPL-2"
        self.addCleanup(altered.write_bytes, altered.read_bytes())
        altered.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            review(args)


if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        CACHE = Path(sys.argv.pop(1))
    unittest.main()
