"""Offline checks. Pass a cache populated by extract.py --fetch for the five-CPV run."""

from copy import deepcopy
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.wave35part01.extract import (
    PART, PUBLIC, REV, TARGETS, collect, pilot, prepare, selections, slices,
)
from attachment_review import check_notices
from review_notices import review
from sources import Release

CACHE = None
LICENSES = {
    "app-admin/btrfs-assistant-3.0.0": "GPL-3",
    "dev-cpp/atkmm-2.36.3": "LGPL-2.1+",
    "games-engines/scummvm-tools-2.7.0_p1-r1": "GPL-3+ LGPL-2+ MIT",
    "media-plugins/gst-plugins-libnice-0.1.24": "|| ( MPL-1.1 LGPL-2.1 )",
    "sci-calculators/galculator-2.1.5_pre20150928": "GPL-2+",
}
BTR, ATK, SCUMM, GST, GAL = LICENSES


def digest(data):
    return hashlib.sha256(data).hexdigest()


class SelectionTests(unittest.TestCase):
    def test_ranges(self):
        data = b"first\r\nsecond\nthird"
        self.assertEqual(list(slices(data, "1-1 3-3")),
                         [(".L1-1", b"first\r\n"), (".L3-3", b"third")])
        self.assertEqual(list(slices(data, "B0-5 B7-13")),
                         [(".B0-5", b"first"), (".B7-13", b"second")])
        for bad in ("0-1", "3-2", "1-4", "B2-2", "B0-20", "B0-2 3-5"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                list(slices(data, bad))

    def test_archive(self):
        def read(*others, spans=None):
            hashes = {"notice": digest(b"text"), "other": digest(b"unused")}
            spec = dict(root="r", ranges=spans or {"all": "notice"},
                        members_sha256=digest(json.dumps(hashes, sort_keys=True).encode()))
            with io.BytesIO() as data:
                with tarfile.open(fileobj=data, mode="w") as tar:
                    for path, content, kind in [("r/notice", b"text", b"0"), *others]:
                        item = tarfile.TarInfo(path)
                        item.size, item.type = len(content), kind
                        tar.addfile(item, io.BytesIO(content))
                data.seek(0)
                with tarfile.open(fileobj=data, mode="r|") as tar:
                    return selections(tar, spec)

        good = ("r/other", b"unused", b"0")
        self.assertEqual(read(good)[1], {"notice": [("", b"text")]})
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            read(("r/other", b"changed", b"0"))
        with self.assertRaisesRegex(ValueError, "missing"):
            read(good, spans={"all": "missing"})
        with self.assertRaisesRegex(ValueError, "duplicate"):
            read(good, spans={"all": "notice notice"})
        with self.assertRaisesRegex(ValueError, "duplicate"):
            read(("r/notice", b"", b"0"))
        for path in ("r/../x", "/absolute", "r//x", "other/r"):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "unexpected member"):
                read((path, b"", b"0"))
        for kind in (tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.FIFOTYPE):
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "regular"):
                read(("r/link", b"", kind))

    def test_offline_miss(self):
        with tempfile.TemporaryDirectory() as tmp, patch("sources.urlopen") as download:
            out = Path(tmp) / "out"
            with self.assertRaisesRegex(ValueError, "offline cache miss"):
                prepare(Path(tmp), out)
            download.assert_not_called()
            self.assertFalse(out.exists())


class Wave35Part01(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if CACHE is None:
            raise unittest.SkipTest("pass the populated CACHE to run integration checks")
        work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(work.cleanup)
        cls.work = Path(work.name)
        cls.out = cls.work / "evidence"
        cls.sources = cls.out / "sources"
        with patch("sources.urlopen", side_effect=AssertionError("network")), \
                patch("subprocess.check_output", side_effect=AssertionError("curl")):
            cls.evidence = prepare(CACHE, cls.out)
        cls.audit = json.loads((cls.out / "members.json").read_bytes())
        cls.owners = cls.evidence["owners"]
        cls.raw = {}
        for cpv, audit in cls.audit.items():
            raw = cls.raw[cpv] = {}
            for name, spec in audit["archives"].items():
                if "root" in spec:
                    with tarfile.open(CACHE / REV / name) as archive:
                        for member in archive:
                            if member.isfile():
                                raw[member.name] = archive.extractfile(member).read()

    def test_pins(self):
        self.assertEqual(REV, "d816a027f196fc4fa25e17e3fa50815deac0e394")
        self.assertEqual(PUBLIC, "74401795299e7be1654b8dd0f72a8b41ab0f639e")
        self.assertEqual(PART, "gentoo-debug/recovery-20261230/w001/part-01")
        self.assertEqual(self.evidence, json.loads((self.out / "owners.json").read_bytes()))
        self.assertEqual(self.evidence["packages"], {})
        self.assertEqual({c: a["license"] for c, a in self.owners.items()}, LICENSES)
        self.assertEqual(list(self.audit), list(LICENSES))
        for key, counts in [
            ("use", [2, 2, 1, 2, 1]), ("archives", [1, 1, 3, 1, 1]),
            ("members", [131, 405, 657, 185, 111]), ("unselected", [77, 23, 63, 5, 2]),
        ]:
            self.assertEqual([len(a[key]) for a in self.audit.values()], counts)
        # Catch drift even if a selector changes to another valid range in the same file.
        self.assertEqual(digest((self.out / "members.json").read_bytes()),
                         "940319a371695148544ae20a1e50407c285a86f2cc5838302fb4b99b02b93ed7")
        self.assertEqual(digest((self.out / "owners.json").read_bytes()),
                         "e90c114d1e78261fb8269210ccee9854b3fa29c913aacdfdff9ba78569f10c82")
        with self.assertRaises(FileExistsError):
            prepare(CACHE, self.out)

    def test_every_member_and_excerpt(self):
        expected = set()

        def check(item, data):
            path = self.sources / item["path"]
            self.assertEqual(item["sha256"], digest(data), path)
            self.assertEqual(path.read_bytes(), data, path)
            expected.add(path)

        for cpv, audit in self.audit.items():
            owner = self.owners[cpv]
            self.assertEqual(set(owner), {"license", "texts", "exceptions", "upstream"})
            raw = self.raw[cpv]
            self.assertEqual({k: digest(v) for k, v in raw.items()}, audit["members"])
            for path, hexdigest in audit["gentoo"].items():
                self.assertEqual(digest((CACHE / REV / path).read_bytes()), hexdigest)
            for token, item in owner["texts"].items():
                data = (CACHE / REV / "gentoo/licenses" / token).read_bytes()
                check(item, data)
                if token in audit["pilot_matches"]:
                    shared = CACHE / PUBLIC / PART / f"notices/{token}.txt"
                    self.assertEqual(shared.read_bytes(), data)
            upstream = []
            for group in ("excerpts", "source_only"):
                for path, items in audit[group].items():
                    data = raw[path] if path in raw else (CACHE / REV / path).read_bytes()
                    for span, item in items.items():
                        if span == "all":
                            piece = data
                        else:
                            start, end = map(int, span[1:].split("-"))
                            if span.startswith("B"):
                                piece = data[start:end]
                            else:
                                piece = b"".join(data.splitlines(keepends=True)[start - 1:end])
                        check(item, piece)
                        if group == "excerpts":
                            upstream.append(item)
            self.assertEqual(owner["upstream"], upstream)
        self.assertEqual(expected, {p for p in self.sources.rglob("*") if p.is_file()})

    def test_license_variants(self):
        def text(token):
            return (CACHE / REV / "gentoo/licenses" / token).read_bytes()

        def comment_words(data, start, end):
            lines = data.splitlines()[start - 1:end]
            return b" ".join(re.sub(rb"^\s*\* ?", b"", line) for line in lines).split()

        self.assertNotIn(b"Garuda Linux", text("GPL-3"))
        raw = self.raw[SCUMM]

        def tools(name):
            return raw["scummvm-tools-2.7.0/" + name]

        self.assertEqual(tools("COPYING"), text("GPL-3"))
        self.assertNotEqual(tools("COPYING.BSD2"), text("BSD-2"))
        for name in ("diffr", "patchr"):
            header = tools("engines/grim/" + name + ".cpp")
            self.assertEqual(comment_words(header, 24, 46), tools("COPYING.BSD2").split())
        self.assertEqual(comment_words(tools("COPYING.LUA"), 7, 37),
                         comment_words(tools("engines/grim/lua/lua.h"), 193, 223))
        self.assertEqual(comment_words(tools("common/safe-bool.h"), 2, 24),
                         text("Boost-1.0").split())
        self.assertIn(b"advertising", text("MIT"))
        self.assertNotIn(b"advertising", tools("engines/petka/help/license.txt"))
        self.assertIn(b"AMENDMENTS", text("MPL-1.1"))
        self.assertNotIn(b"AMENDMENTS", self.raw[GST]["libnice-0.1.24/COPYING.MPL"])

    def test_generated_files_and_supplemental_notices(self):
        atk = self.audit[ATK]["excerpts"]
        templates = [n for n in atk if n.endswith((".ccg", ".hg"))]
        self.assertEqual(len(templates), 40)
        for name in templates:
            generated = name.replace("/atk/src/", "/untracked/atk/atkmm/").removesuffix("g")
            self.assertIn("L1-1", atk[generated])
            self.assertEqual([item["sha256"] for item in atk[name].values()],
                             [v["sha256"] for k, v in atk[generated].items() if k != "L1-1"])

        def supplemental(cpv, suffix):
            records = self.audit[cpv]["source_only"]
            return [(self.sources / item["path"]).read_bytes()
                    for k in records if k.endswith(suffix) for item in records[k].values()]

        self.assertEqual(len(supplemental(ATK, ".html")), 117)
        scripts = supplemental(ATK, "/jquery.js")
        self.assertEqual(len(scripts), 6)
        self.assertIn(b"MIT or GPL", b"".join(scripts))
        self.assertIn(b"libjingle", b"".join(supplemental(GST, "/pseudotcp.c")))
        self.assertIn(b"Gary S. Brown", b"".join(supplemental(GST, "/stuncrc32.c")))
        catalogs = supplemental(GAL, ".po")
        self.assertEqual(len(catalogs), 3 * 42)
        for marker, translated in ((b"#: ../src/main.c:61", 31), (b'msgid "Copyright (c)', 35)):
            messages = [data for data in catalogs if data.startswith(marker)]
            self.assertEqual(len(messages), 42)
            self.assertEqual(sum(b"2002-2014" in m.partition(b"msgstr ")[2] for m in messages),
                             translated)
        self.assertIn(b"Filippo", b"".join(supplemental(GAL, "/galculator.spec.in")))
        self.assertIn(b"Michael Madsen", b"".join(supplemental(SCUMM, "/doc.tex")))
        self.assertEqual(b"".join(supplemental(BTR, "/src/CMakeLists.txt")).count(b"CLI_SRC"), 2)
        self.assertIn(b"/ltask.o", b"".join(supplemental(SCUMM, "/Makefile.common")))
        self.assertTrue(any(n.endswith("/ltask.cpp") for n in self.audit[SCUMM]["unselected"]))

    def test_recipe_and_cache_mismatches(self):
        release = Release(CACHE, offline=True)
        target = deepcopy(TARGETS[BTR])
        for changes, message in [
            (dict(license="GPL-3+"), "LICENSE mismatch"),
            (dict(use=target["use"][:1]), "configuration mismatch"),
            (dict(eclasses={}), "inherit mismatch"),
        ]:
            with self.assertRaisesRegex(ValueError, message):
                collect(release, BTR, target | changes, lambda *_: None)
        filename = target["archives"][0]["file"]
        with patch.dict(release.sources[BTR, filename], license="GPL-3+"):
            with self.assertRaisesRegex(ValueError, "source row mismatch"):
                collect(release, BTR, target, lambda *_: None)

        # Use a separate cache and corrupt a same-size distfile. Never edit the input.
        scratch = self.work / "corrupt"
        release.root = scratch / REV
        for name in [*self.audit[BTR]["gentoo"], filename]:
            dest = release.root / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            data = (CACHE / REV / name).read_bytes()
            dest.write_bytes(data if name != filename else data[:-1] + bytes([data[-1] ^ 1]))
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            collect(release, BTR, target, lambda *_: None)
        manifest = scratch / PUBLIC / PART / "SHA256SUMS"
        manifest.parent.mkdir(parents=True)
        manifest.write_bytes(b"bad")
        with (self.assertRaisesRegex(ValueError, "cache mismatch"),
              patch("subprocess.check_output") as curl):
            pilot(scratch, fetch=True)
        curl.assert_not_called()

    def test_patch_order_and_notices(self):
        for cpv, count in ((SCUMM, 7), (GST, 1), (GAL, 2)):
            target, raw = TARGETS[cpv], self.raw[cpv]
            prefix = target["archives"][0]["root"] + "/"
            ebuild, = [k for k in self.audit[cpv]["gentoo"] if k.endswith(".ebuild")]
            text = (CACHE / REV / ebuild).read_text().replace("${PN}", Path(ebuild).parent.name)
            self.assertEqual(re.findall(r"[\w.-]+\.patch", text), list(target["patches"]))
            patches = []
            for filename in target["patches"]:
                key, = [k for k in self.audit[cpv]["gentoo"] if k.endswith("/" + filename)]
                patches.append((CACHE / REV / key).read_bytes())
            if cpv == SCUMM:
                for name in raw["debian/patches/series"].decode().splitlines():
                    patches.append(raw["debian/patches/" + name])
            self.assertEqual(len(patches), count)
            files = {name for data in patches
                     for name in re.findall(r"^\+\+\+ [^/]+/(\S+)", data.decode(), re.M)}
            self.assertTrue(files)
            root = self.work / "patched" / cpv
            for name in files:
                dest = root / name
                dest.resolve().relative_to(root.resolve())
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(raw[prefix + name])
            for data in patches:
                proc = subprocess.run(["patch", "-p1", "--batch", "--forward", "--fuzz=0"],
                                      input=data, cwd=root, capture_output=True)
                self.assertEqual(proc.returncode, 0, (proc.stdout, proc.stderr))
            for name in files:
                modified = (root / name).read_bytes()
                self.assertNotEqual(modified, raw[prefix + name], name)
                for item in self.audit[cpv]["excerpts"].get(prefix + name, {}).values():
                    self.assertIn((self.sources / item["path"]).read_bytes(), modified, name)

    def test_review(self):
        args = SimpleNamespace(recipes=self.work / "recipes", base_recipes=self.work / "base",
                               sources=self.sources, evidence=self.out / "owners.json",
                               captures=self.work, public_part=None, out=self.work / "draft")
        args.recipes.write_text(json.dumps([
            dict(cpv=cpv, effective={"LICENSE": value}) for cpv, value in LICENSES.items()
        ]))
        args.base_recipes.write_text("[]")
        result = review(args)
        self.assertCountEqual(result["issues"], [
            f"{cpv}: {issue}" for cpv in LICENSES
            for issue in ("no selected records", "unknown RESTRICT")
        ])
        self.assertTrue(result["review_required"])
        files = {k: (args.out / k).read_bytes().decode() for k in result["files"]}
        for cpv, expression in LICENSES.items():
            self.assertIs(result["owners"][cpv]["redistributable"], False)
            check_notices(cpv, expression, files, result["owners"])
            for note in self.owners[cpv]["exceptions"]:
                self.assertTrue(any(note in w for w in result["warnings"]))

        def notice(cpv):
            return files["notices/" + cpv.replace("/", "__") + ".txt"]

        self.assertIn("GPL-3.0-or-later", notice(BTR))
        self.assertIn("CC0-1.0", notice(BTR))
        self.assertEqual(notice(BTR).count("Garuda Linux / Applications"), 2)
        self.assertEqual(notice(ATK).count("gmmproc 2.78.0"), 40)
        self.assertIn("pangomm", notice(ATK))
        self.assertEqual(notice(SCUMM).count("See Copyright Notice in lua.h"), 49)
        self.assertEqual(notice(SCUMM).count("COPYRIGHT file of the ScummVM"), 23)
        self.assertEqual(notice(SCUMM).count("Autoconf"), 2)
        for phrase in (
            "Colin Percival", "Boost Software License", "TeCGraf", "Artifex Software",
            "Earle F. Ake",
            "Stuart Caie", "Rickard Lind", "License: LGPL-3.0", "petka__help__license.txt",
        ):
            self.assertIn(phrase, notice(SCUMM))
        self.assertEqual(notice(GST).count("License Version 2.1"), 6)
        self.assertIn("Müller", notice(GST))
        self.assertIn("gstmultiudpsink.c", notice(GST))
        self.assertNotIn("agent__pseudotcp.c", notice(GST))
        warranty = "GNU Library General Public License for more details"
        self.assertEqual(notice(GAL).count(warranty), 17)
        self.assertIn("gtk+-2.0.6", notice(GAL))
        self.assertIn("A.4.1", notice(GAL))

        # Tamper with a reference, keeping the staged file and original evidence intact.
        changed = deepcopy(self.evidence)
        changed["owners"][GST]["texts"]["MPL-1.1"]["sha256"] = "0" * 64
        args.evidence = self.work / "bad-evidence"
        args.evidence.write_text(json.dumps(changed))
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            review(args)


if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        CACHE = Path(sys.argv.pop(1))
    unittest.main()
