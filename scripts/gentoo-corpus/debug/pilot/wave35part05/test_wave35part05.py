"""Offline wave 35 part 05 checks. Pass the populated cache for real archives."""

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
from pilot.wave35part05 import extract
from review_notices import review

CACHE = None
HOME = "app-office/homebank-5.9.7"
EDITOR = "dev-util/editorconfig-geany-0.2.1"
SANE = "media-gfx/sane-backends-1.3.1-r2"
QTRACTOR = "media-sound/qtractor-1.6.0"
WM = "x11-wm/windowmaker-0.96.0-r1"
LICENSES = {HOME: "GPL-2", EDITOR: "GPL-2+", SANE: "GPL-2 public-domain",
            QTRACTOR: "GPL-2", WM: "GPL-2"}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sliced(data, span):
    if span == "all":
        return data
    if span.startswith("B"):
        start, end = map(int, span[1:].split(".")[0].split("-"))
        return data[start:end]
    first, last = map(int, span.split("-"))
    return b"".join(data.splitlines(keepends=True)[first - 1:last])


class Guards(unittest.TestCase):
    def test_pins_and_literals(self):
        self.assertEqual(extract.REV, "d816a027f196fc4fa25e17e3fa50815deac0e394")
        self.assertEqual(extract.PILOT, "74401795299e7be1654b8dd0f72a8b41ab0f639e")
        self.assertEqual(extract.PART, "gentoo-debug/recovery-20261230/w001/part-01")
        self.assertEqual({c: t["license"] for c, t in extract.TARGETS.items()}, LICENSES)
        literal = b'LICENSE="GPL-2+"\n'
        extract.check_license(literal, "GPL-2+", EDITOR)
        for bad in (b"# " + literal, literal * 2, literal + b'LICENSE+=" BSD"\n',
                    b'LICENSE="GPL-2"\n', b'LICENSE="$LICENSE"\n'):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "LICENSE"):
                extract.check_license(bad, "GPL-2+", EDITOR)

    def test_tar_and_selection_failures(self):
        payload = b"first\r\nlast\n"
        spec = dict(root="root", members_sha256=extract.fingerprint({"a": sha(payload)}),
                    ranges={"1-1": "a"}, excerpts_sha256="0" * 64)

        def check(items, message, **changes):
            with tempfile.TemporaryDirectory() as tmp:
                path = Path(tmp) / "test.tar"
                with tarfile.open(path, "w") as archive:
                    for name, kind in items:
                        info = tarfile.TarInfo(name)
                        info.type = kind
                        info.size = len(payload) if info.isfile() else 0
                        archive.addfile(info, io.BytesIO(payload))
                with self.assertRaisesRegex(ValueError, message):
                    extract.collect(path, {**spec, **changes}, lambda *_: None)

        regular = [("root/a", tarfile.REGTYPE)]
        check(regular * 2, "duplicate")
        for kind in (tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.FIFOTYPE):
            check([("root/a", kind)], "regular")
        for path in ("other/a", "root/../a", "/root/a", "root//a", "root/./a"):
            check([(path, tarfile.REGTYPE)], "member path")
        check(regular + [("root/unselected.c", tarfile.REGTYPE)], "member hash")
        check(regular, "one regular", ranges={"all": "missing"})
        check(regular, "one regular", ranges={"all": "a a"})
        check(regular, "invalid line range", ranges={"1-3": "a"})
        check(regular, "invalid byte range", ranges={"B1-20.Author": "a"})
        check(regular, "excerpt hash")

    def test_offline_miss_and_existing_output(self):
        with tempfile.TemporaryDirectory() as tmp, patch("sources.urlopen") as fetch:
            root = Path(tmp)
            with self.assertRaisesRegex(ValueError, "offline cache miss"):
                extract.prepare(root, root / "missing")
            self.assertFalse((root / "missing").exists())
            with self.assertRaises(FileExistsError):
                extract.prepare(root, root, fetch=True)
            fetch.assert_not_called()


class Pinned(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if CACHE is None:
            raise unittest.SkipTest("supply CACHE for pinned data checks")
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        root = Path(tmp.name)
        out = root / "extracted"
        with patch("sources.urlopen", side_effect=AssertionError("online source read")), \
             patch("subprocess.check_output", side_effect=AssertionError("online pilot read")):
            cls.evidence = extract.prepare(CACHE, out)
        cls.audit = json.loads((out / "members.json").read_bytes())
        cls.args = SimpleNamespace(recipes=root / "recipes", base_recipes=root / "base",
                                   sources=out / "sources", evidence=out / "owners.json",
                                   captures=root, public_part=None, out=root / "draft")
        recipes = [dict(cpv=c, effective={"LICENSE": v}) for c, v in LICENSES.items()]
        cls.args.recipes.write_text(json.dumps(recipes))
        cls.args.base_recipes.write_text("[]")
        cls.result = review(cls.args)

    def test_source_and_pilot_bindings(self):
        self.assertEqual(self.audit.keys(), LICENSES.keys())
        flags = {
            HOME: {"ofx"}, EDITOR: set(), WM: {"nls", "xpm"},
            SANE: {"usb", "zeroconf", "sane_backends_escl", "sane_backends_genesys",
                   "sane_backends_test"},
            QTRACTOR: {"cpu_flags_x86_sse", "zlib"},
        }
        for cpv, info in self.audit.items():
            uses = [set(u.split()) for u in info["use"]]
            self.assertTrue(all(flags[cpv] <= u for u in uses))
            if cpv in (SANE, QTRACTOR):
                self.assertEqual(len(uses), 2)
                self.assertEqual(uses[0] ^ uses[1], {"test"})
            else:
                self.assertEqual(len(uses), 1)
            self.assertEqual(len(info["files"]), {SANE: 15, WM: 4}.get(cpv, 3))
            for name, digest in info["files"].items():
                self.assertEqual(sha((CACHE / extract.REV / name).read_bytes()), digest)
            owner = self.evidence["owners"][cpv]
            self.assertEqual(set(owner), {"license", "texts", "upstream", "exceptions"})
            self.assertEqual(owner["license"], LICENSES[cpv])
            self.assertTrue(owner["exceptions"])
            for key, ref in owner["texts"].items():
                path = self.args.sources / ref["path"]
                original = (CACHE / extract.REV / "gentoo/licenses" / key).read_bytes()
                self.assertEqual(path.read_bytes(), original)
                self.assertEqual(ref["sha256"], sha(original))
                if key in info["pilot"]["matching_texts"]:
                    pilot = CACHE / extract.PILOT / extract.PART / "notices"
                    self.assertEqual((pilot / (key + ".txt")).read_bytes(), original)
        matches = {k for a in self.audit.values() for k in a["pilot"]["matching_texts"]}
        self.assertEqual(matches, {"BSD", "GPL-2", "GPL-3", "ISC", "LGPL-2.1"})

    def test_all_members_and_original_bytes(self):
        totals = {}
        for cpv, info in self.audit.items():
            refs = self.evidence["owners"][cpv]["upstream"]
            expected = {r["path"]: r["sha256"] for r in refs}
            self.assertEqual(len(expected), len(refs))

            def check(name, span, raw):
                suffix = "" if span == "all" else ("." if span.startswith("B") else ".L") + span
                key = "wave35part05/" + name.replace("/", "__") + suffix
                data = (self.args.sources / key).read_bytes()
                self.assertEqual(data, sliced(raw, span), key)
                self.assertEqual(expected.pop(key), sha(data))
                return sha(data)

            for name, ranges in info["ranges"].items():
                data = (CACHE / extract.REV / name).read_bytes()
                for span in ranges.split():
                    check(name, span, data)
            for filename, row in info["archives"].items():
                path = CACHE / extract.REV / filename
                self.assertEqual(row["sha256"], sha(path.read_bytes()))
                self.assertEqual(row["size"], path.stat().st_size)
                selected = row["excerpts"]
                hashes = {}
                with tarfile.open(path) as archive:
                    for item in archive:
                        if item.isdir():
                            continue
                        name = Path(item.name).relative_to(row["root"]).as_posix()
                        raw = archive.extractfile(item).read()
                        hashes[name] = sha(raw)
                        for span, digest in selected.get(name, {}).items():
                            self.assertEqual(check(item.name, span, raw), digest)
                self.assertEqual(row["members"], hashes)
                self.assertTrue(selected.keys() <= hashes.keys())
                unselected = sorted(n for n in hashes.keys() - selected.keys()
                                    if n.endswith(extract.CODE))
                self.assertEqual(row["unselected"], unselected)
                totals[row["root"]] = (len(hashes), len(selected), len(unselected))
            self.assertFalse(expected)
        self.assertEqual(totals, {
            "homebank-5.9.7": (766, 368, 1), "editorconfig-geany-0.2.1": (14, 4, 0),
            "backends-1.3.1": (1198, 774, 31), "qtractor-1.6.0": (922, 665, 63),
            "WindowMaker-0.96.0": (915, 429, 74), "WindowMaker-extra-0.1": (103, 14, 0),
        })

    def notice(self, cpv):
        name = cpv.replace("/", "__") + ".txt"
        return (self.args.out / "notices" / name).read_bytes()

    def test_draft_is_incomplete(self):
        self.assertEqual(self.evidence["packages"], {})
        self.assertCountEqual(self.result["issues"], [
            f"{cpv}: {issue}" for cpv in LICENSES
            for issue in ("no selected records", "unknown RESTRICT")
        ])
        self.assertTrue(self.result["review_required"])
        for cpv, owner in self.result["owners"].items():
            self.assertFalse(owner["redistributable"])
            for note in self.evidence["owners"][cpv]["exceptions"]:
                self.assertTrue(any(note in w for w in self.result["warnings"]))
        for path, digest in self.result["files"].items():
            self.assertEqual(sha((self.args.out / path).read_bytes()), digest)

    def code_notices(self, cpv):
        result = {}
        for row in self.audit[cpv]["archives"].values():
            for name, spans in row["excerpts"].items():
                if name.endswith(extract.CODE):
                    prefix = row["root"] + "__" + name.replace("/", "__")
                    base = self.args.sources / "wave35part05"
                    result[name] = b"\n".join(
                        (base / (prefix + ".L" + span)).read_bytes() for span in spans
                    ).lower()
        return result

    def test_per_file_versions(self):
        for cpv, prefix, count, version in (
            (HOME, "src/", 137, b"version 2"),
            (SANE, "backend/genesys/", 78, b"version 2"),
            (SANE, "backend/escl/", 14, b"version 3"),
            (QTRACTOR, "src/qtractor", 293, b"version 2"),
        ):
            notices = self.code_notices(cpv)
            matching = {n: v for n, v in notices.items() if n.startswith(prefix)}
            self.assertEqual(len(matching), count)
            for name, text in matching.items():
                self.assertIn(version, text, name)
                self.assertIn(b"later version", text, name)
        wm = self.code_notices(WM)
        self.assertIn(b"gnu general public license", wm["wrlib/wr_i18n.h"])
        self.assertIn(b"gnu library general public", wm["util/common.h"])

    def test_sane_file_exceptions(self):
        row, = self.audit[SANE]["archives"].values()
        markers = row["sane_exception_markers"]
        self.assertEqual(sum("opening" in v for v in markers.values()), 379)
        self.assertEqual(sum("submission" in v for v in markers.values()), 378)
        self.assertEqual(sum("modification" in v for v in markers.values()), 376)
        self.assertEqual([n for n in markers if "reference only" in markers[n]], [
            "backend/xerox_mfp-tcp.c", "backend/xerox_mfp-usb.c",
            "backend/xerox_mfp.c", "backend/xerox_mfp.h",
        ])
        self.assertEqual(markers["backend/st400.c"], ["opening"])
        self.assertEqual(markers["backend/avision.h"], ["opening", "submission"])
        self.assertFalse(any(n.startswith(("backend/genesys/", "backend/escl/")) for n in markers))
        self.assertIn("backend/kvs1025.c", row["no_terms_marker"])
        self.assertIn("backend/epson2_scsi.c", row["unselected"])
        wording = {n for n, text in self.code_notices(SANE).items()
                   if (b"version 2." in text or b"license: gplv2" in text)
                   and b"later version" not in text}
        self.assertEqual(len(wording), 28)
        self.assertIn("backend/epson2-cct.c", wording)
        text = self.notice(SANE)
        # The historical UMAX changelog contributes one more copy than the code.
        self.assertEqual(text.lower().count(b"delete this exception notice"), 377)
        for token in (b"Apple OS-Developed Software exception", b"LOCAL REVISIONS",
                      b"Independent JPEG Group", b"Scott Laird", b"Colin Plumb",
                      b"The genesys backend is now distributed", b"Peter Mattis", b"Zdenek Dohnal"):
            self.assertTrue(token in text, token)

    def test_other_attribution_and_conflicting_terms(self):
        checks = {
            HOME: (b"Adrien Dorsaz", b"Red Hat", b"Dieter Verfaillie",
                   b"licenses/by-sa/2.0/", b"licenses/by/2.0/", b"CC0-1.0"),
            EDITOR: (b"2011-2019 EditorConfig Team", b"2011-2012 EditorConfig Team",
                     b"2011-2018 EditorConfig Team", b"Andreas Wirooks"),
            QTRACTOR: (b"Robert Penner", b"redistributions in binary form",
                       b"prior written agreement", b"hexbinary.h.L1-33",
                       b"Particular Programs", b"Nokia Corporation", b"David Robillard",
                       b"Alexandre BIQUE", b"Andy Fitzsimon", b"Unlicense"),
            WM: (b"Banlu Kemiyatorn", b"Marco van Hylckama", b"Jef Poskanzer",
                 b"Dale Schumacher", b"XEmacs", b"WindowMaker-extra-0.1__COPYING",
                 b"wmlib__COPYING.LIB", b"wrlib__COPYING"),
        }
        for cpv, tokens in checks.items():
            notice = self.notice(cpv).lower()
            for token in tokens:
                self.assertTrue(token.lower() in notice, (cpv, token))
        self.assertEqual(self.notice(QTRACTOR).count(b"Henry S. Warren"), 4)
        self.assertEqual(self.notice(QTRACTOR).count(b"__LICENSE.txt"), 3)
        self.assertEqual(self.notice(WM).count(b"Todd C. Miller"), 2)

    def test_embedded_artwork_credits(self):
        bank = self.notice(HOME)
        self.assertEqual(bank.count(b".Author\n\nNathan M. Willard"), 6)
        self.assertIn(b"Andreas Nilsson", bank)
        self.assertIn(b"Lapo Calamandrei", bank)
        self.assertIn(b"Jakub Steiner", bank)
        wm = self.notice(WM)
        self.assertIn(b"WPrefs.tiff.B9502-9536.ImageDescription\n\nby largo", wm)
        self.assertIn(b"ergonomic.tiff.B1804-1909.Software\n\nLIBTIFF", wm)
        main, = (a for a in self.audit[WM]["archives"].values() if "COPYING.WTFPL" in a["members"])
        listed = (self.args.sources / "wave35part05" / "WindowMaker-0.96.0__COPYING.WTFPL")
        icons = [n for n in listed.read_text().splitlines() if n.endswith((".tiff", ".xpm", ".png"))]
        self.assertEqual(len(icons), 36)
        self.assertIn("WPrefs.tiff", icons)
        for icon in icons:
            self.assertEqual(sum(n.endswith("/" + icon) for n in main["members"]), 1, icon)

    def test_inconsistent_index_or_manifest(self):
        release = extract.Release(CACHE, offline=True)
        config, = release.configs[WM]
        with patch.dict(config, files=config["files"][:1]):
            with self.assertRaisesRegex(ValueError, "ebuild or distfiles"):
                extract.recipe(release, WM, extract.TARGETS[WM], lambda *_: None)

        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "bad"
            archive, = extract.TARGETS[HOME]["archives"]
            with patch.object(extract, "Release", return_value=release), \
                 patch.dict(release.sources[HOME, archive], license="GPL-2+"):
                with self.assertRaisesRegex(ValueError, "source row"):
                    extract.prepare(CACHE, out)
            self.assertFalse(out.exists())

            manifest = Path(tmp) / "Manifest"
            manifest.write_text("")
            get = release.get

            def changed(name):
                return manifest if name.endswith("/Manifest") else get(name)

            with patch.object(release, "get", side_effect=changed):
                with self.assertRaisesRegex(ValueError, "Manifest mismatch"):
                    extract.recipe(release, HOME, extract.TARGETS[HOME], lambda *_: None)

    def test_changed_notice_rejected(self):
        owner = self.evidence["owners"][QTRACTOR]
        ref = next(r for r in owner["upstream"] if "hexbinary.h" in r["path"])
        path = self.args.sources / ref["path"]
        original = path.read_bytes()
        self.addCleanup(path.write_bytes, original)
        path.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            review(self.args)


if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        CACHE = Path(sys.argv.pop(1))
    unittest.main()
