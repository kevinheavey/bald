"""Run offline with test_wave35part04.py CACHE -v. See README.md."""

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
import xml.etree.ElementTree as ET

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.wave35part04 import extract
from review_notices import checked, review

CACHE = None
GRISBI = "app-office/grisbi-3.90.1"
CATDVI = "dev-tex/catdvi-0.14-r2"
AIRSCAN = "media-gfx/sane-airscan-0.99.36"
PNMIXER = "media-sound/pnmixer-0.7.2-r3"
WMPASMAN = "x11-plugins/wmpasman-2.2"
# Literal LICENSE, regular files, files selected, unselected code, all notice excerpts.
EXPECTED = {
    GRISBI: ("GPL-2+", 1101, 254, 192, 284),
    CATDVI: ("GPL-2+", 119, 57, 20, 69),
    AIRSCAN: ("GPL-2", 73, 54, 0, 57),
    PNMIXER: ("GPL-3", 89, 49, 1, 81),
    WMPASMAN: ("GPL-2", 47, 19, 11, 49),
}
# A coverage check on these pins, never a grant classifier.
MARKER = re.compile(
    rb"copyright (?:\(c\)|\xc2\xa9|[12]\d{3})|SPDX-FileCopyrightText:|all rights reserved|"
    rb"^[#/* \t]*(?:dnl )?(?:as )?a special exception|permission (?:to use|is hereby granted)|"
    rb"GNU (?:Library )?General Public License|any later version",
    re.I,
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fingerprint(files):
    return digest(json.dumps({n: digest(b) for n, b in files.items()}, sort_keys=True).encode())


class ArchiveTests(unittest.TestCase):
    def test_members(self):
        data = b"credit\r\nunselected line\n"
        target = dict(root="r", ranges={"1-1": "notice"},
                      members_sha256=fingerprint({"notice": data}),
                      inventory_sha256=fingerprint({"notice": data, "other": b"ok"}))

        def read(*entries):
            stream = io.BytesIO()
            with tarfile.open(fileobj=stream, mode="w") as archive:
                for name, body in entries:
                    entry = tarfile.TarInfo(name)
                    if body is None:
                        entry.type = tarfile.SYMTYPE
                        entry.linkname = "other"
                    else:
                        entry.size = len(body)
                    archive.addfile(entry, io.BytesIO(body or b""))
            stream.seek(0)
            with tarfile.open(fileobj=stream) as archive:
                return extract.selections(archive, target)

        notice = ("r/notice", data)
        read(notice, ("r/other", b"ok"))
        for problem, entries in [
            ("duplicate", [notice, notice]),
            ("path", [notice, ("r/../other", b"ok")]),
            ("path", [notice, ("elsewhere/other", b"ok")]),
            ("regular", [("r/notice", None)]),
            ("regular", []),
            ("symlinks", [notice, ("r/other", None)]),
            ("members_sha256", [("r/notice", data + b"!")]),
            ("inventory_sha256", [notice, ("r/other", b"changed")]),
        ]:
            with self.subTest(problem=problem), self.assertRaisesRegex(ValueError, problem):
                read(*entries)
        self.assertEqual(list(extract.excerpts(data, "1-1")), [(".L1-1", b"credit\r\n")])
        with self.assertRaisesRegex(ValueError, "invalid line range"):
            list(extract.excerpts(data, "1-3"))

        with self.assertRaisesRegex(ValueError, "expected PNG"):
            list(extract.excerpts(data, "png:Author"))
        with self.assertRaisesRegex(ValueError, "truncated PNG"):
            list(extract.excerpts(b"\x89PNG\r\n\x1a\n\xff", "png:Author"))

    def test_cold_and_corrupt_cache(self):
        with tempfile.TemporaryDirectory() as tmp, patch("sources.urlopen") as network:
            root = Path(tmp)
            out = root / "out"
            with self.assertRaisesRegex(ValueError, "offline cache miss"):
                extract.prepare(root, out)
            (root / extract.REV).mkdir()
            (root / extract.REV / "SHA256SUMS").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                extract.prepare(root, out, fetch=True)
            self.assertFalse(out.exists())
            network.assert_not_called()


class PinnedTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if CACHE is None:
            raise unittest.SkipTest("pass a populated cache for the pinned tests")
        scratch = tempfile.TemporaryDirectory()
        cls.addClassCleanup(scratch.cleanup)
        cls.work = Path(scratch.name)
        cls.out = cls.work / "review"
        cls.sources = cls.out / "sources"
        cls.release = CACHE / extract.REV
        with patch("sources.urlopen", side_effect=AssertionError("unexpected download")), \
                patch("subprocess.check_output", side_effect=AssertionError("unexpected curl")):
            extract.prepare(CACHE, cls.out)
        cls.evidence = json.loads((cls.out / "owners.json").read_bytes())
        cls.audit = json.loads((cls.out / "members.json").read_bytes())

    def test_recipe_checks(self):
        with self.assertRaises(FileExistsError):
            extract.prepare(CACHE, self.out)
        release = extract.Release(CACHE, offline=True)
        target = extract.TARGETS[PNMIXER]
        self.assertEqual(len(self.audit[PNMIXER]["configurations"]), 2)
        for message, update in [
            ("source row", {"license": "GPL-3+"}),
            ("configuration", {"use": target["use"][:1]}),
            ("patch list", {"patches": {}}),
        ]:
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                extract.recipe(release, PNMIXER, {**target, **update})

        # Exercise the literal check independently of the release hash check.
        key = release.configs[PNMIXER][0]["ebuild"]
        original = release.get
        changed = self.work / "changed"
        changed.write_bytes(original(key).read_bytes() + b'\nLICENSE+=" MIT"\n')
        with patch.object(release, "get", lambda k, *a: changed if k == key else original(k, *a)):
            with self.assertRaisesRegex(ValueError, "ebuild LICENSE"):
                extract.recipe(release, PNMIXER, target)

        manifest = str(Path(key).with_name("Manifest"))
        changed.write_bytes(original(manifest).read_bytes().replace(b"DIST ", b"OTHER "))
        with patch.object(release, "get", lambda k, *a: changed if k == manifest else original(k, *a)):
            with self.assertRaisesRegex(ValueError, "Manifest mismatch"):
                extract.recipe(release, PNMIXER, target)
        with patch.dict(release.hashes, {"sources.parquet": "0" * 64}):
            with self.assertRaisesRegex(ValueError, "pilot source pin mismatch"):
                extract.pilot(CACHE, release, False)

    def test_sources_and_notices(self):
        self.assertEqual(self.audit.keys(), EXPECTED.keys())
        self.assertEqual(self.evidence["owners"].keys(), EXPECTED.keys())
        self.assertEqual(self.evidence["packages"], {})
        for cpv, expected in EXPECTED.items():
            with self.subTest(cpv=cpv):
                row = self.audit[cpv]
                owner = self.evidence["owners"][cpv]
                path = self.release / row["archive"]
                self.assertEqual((path.stat().st_size, digest(path.read_bytes())),
                                 (row["size"], row["sha256"]))
                with tarfile.open(path) as archive:
                    raw = {m.name.split("/", 1)[1]: archive.extractfile(m).read()
                           for m in archive if m.isfile()}
                self.assertEqual(row["members"] | row["other_members"],
                                 {n: digest(b) for n, b in raw.items()})
                self.assertEqual((owner["license"], len(raw), len(row["members"]),
                                  len(row["unselected"]), len(owner["upstream"])), expected)
                self.assertNotIn("restrict", owner)
                tree = {n: (self.release / n).read_bytes() for n in row["tree"]}
                self.assertEqual(row["tree"], {n: digest(b) for n, b in tree.items()})
                inherited = set()
                for name, data in tree.items():
                    if name.endswith((".ebuild", ".eclass")):
                        for names in re.findall(r"(?m)^inherit (.+)$", data.decode()):
                            inherited.update(names.split())
                self.assertEqual({f"gentoo/eclass/{e}.eclass" for e in inherited},
                                 {n for n in tree if n.endswith(".eclass")})

                covered = {}
                for item in owner["upstream"]:
                    wave, folder, file = item["path"].split("/")
                    self.assertEqual(wave, "wave35part04")
                    name, _, span = file.replace("__", "/").partition(".L")
                    name, _, keyword = name.partition(".tEXt.")
                    if folder == "gentoo":
                        data = tree["gentoo/" + name]
                    else:
                        self.assertEqual(folder, row["root"])
                        data = raw[name]
                    if keyword:
                        marker = b"tEXt" + keyword.encode() + b"\0"
                        self.assertEqual(data.count(marker), 1)
                        offset = data.index(marker)
                        length = int.from_bytes(data[offset - 4:offset], "big")
                        data = data[offset + len(marker):offset + 4 + length]
                        line_numbers = ()
                    elif span:
                        first, last = map(int, span.split("-"))
                        data = b"".join(data.splitlines(keepends=True)[first - 1:last])
                        line_numbers = range(first, last + 1)
                    else:
                        line_numbers = range(1, len(data.splitlines()) + 1)
                    if folder != "gentoo":
                        covered.setdefault(name, set()).update(line_numbers)
                    self.assertEqual(checked(self.sources, item["path"], item["sha256"]), data)
                self.assertEqual(covered.keys(), row["members"].keys())
                for name, data in raw.items():
                    if b"\0" in data:
                        continue
                    for i, line in enumerate(data.splitlines(), 1):
                        if MARKER.search(line):
                            self.assertIn(i, covered.get(name, ()), (cpv, name, i))
                for token, item in owner["texts"].items():
                    self.assertEqual(checked(self.sources, item["path"], item["sha256"]),
                                     (self.release / "gentoo/licenses" / token).read_bytes())

    def test_release_inputs(self):
        # Compare names only. A debug link needs its own evidence.
        # See README for the normalization and the two static libraries.
        def objects(cpv):
            return {Path(n).with_suffix(".o").name
                    for n in self.audit[cpv]["members"] if n.endswith(".c")}

        def compare(names, expected):
            self.assertEqual(digest(("\n".join(sorted(names)) + "\n").encode()), expected)

        omit = {"main.o", "ofx.o", "bet_graph.o", "widget_bet_graph_options.o",
                "widget_bet_graph_others.o", "widget_bet_graph_pie.o"}
        compare({n for n in objects(GRISBI) - omit if not n.endswith("_cunit.o")},
                "42187514136fab153f0a3af28e81f0f1475579b0c5bff54e3039673cfebd603e")
        compare({n for n in objects(AIRSCAN) - {"airscan.o", "discover.o"}
                 if not n.startswith("test")},
                "9acaefe5b643fe731c24b6841843b51b03c7d1f1a44450986ea73351acfa36f4")
        compare(objects(CATDVI) - {"getopt.o", "getopt1.o"},
                "ffd369b5a323e77eeaf1efef9d28de664bc8dd77add733f552bfcc606e466f90")
        compare(objects(PNMIXER),
                "59201e4dd2df8b80bdb44d17ebcd5405d10e49ace9a896fa96c30b40f913c431")
        gaps = {"clipboard.c", "popup_editpassword.c"}
        self.assertTrue(gaps.issubset(self.audit[WMPASMAN]["unselected"]))
        compare(objects(WMPASMAN) | {Path(n).with_suffix(".o").name for n in gaps},
                "fecef5a260e76fcc1bed536f4c006b1be97a08f0913679679d048d206fd63c19")

        row = self.audit[GRISBI]
        with tarfile.open(self.release / row["archive"]) as archive:
            xml = archive.extractfile(row["root"] + "/src/grisbi.gresource.xml").read()
        paths = {"src/" + node.text for node in ET.fromstring(xml).iter("file")}
        self.assertEqual(len(paths), 73)
        self.assertTrue(paths.issubset(row["members"] | row["other_members"]))
        self.assertEqual(self.audit[AIRSCAN]["other_members"]["airscan.sym"],
                         "2259bb2051800d6432ecf71557edf4ad946ff505b129caa82d7f8b33475fb218")

    def test_patches(self):
        moves = []
        applied = 0
        for cpv, row in self.audit.items():
            if not row["patches"]:
                continue
            with tempfile.TemporaryDirectory(dir=self.work) as tmp:
                root = Path(tmp)
                # Recreate only the verified regular files needed by the patches.
                patches = [self.release / key for key in row["patches"]]
                names = {name for p in patches for name in
                         re.findall(r"(?m)^\+\+\+ [^/]+/(\S+)", p.read_text())}
                with tarfile.open(self.release / row["archive"]) as archive:
                    for name in names:
                        path = root / name
                        path.resolve().relative_to(root)
                        data = archive.extractfile(row["root"] + "/" + name).read()
                        self.assertEqual(digest(data), (row["members"] | row["other_members"])[name])
                        path.parent.mkdir(parents=True, exist_ok=True)
                        path.write_bytes(data)
                for p in patches:
                    result = subprocess.run(
                        ["patch", "-p1", "--batch", "--forward", "--fuzz=0", "-i", p],
                        cwd=root, capture_output=True, text=True,
                    )
                    self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
                    applied += 1
                for item in self.evidence["owners"][cpv]["upstream"]:
                    name, _, span = Path(item["path"]).name.replace("__", "/").partition(".L")
                    if name not in names:
                        continue
                    data = (root / name).read_bytes()
                    piece = (self.sources / item["path"]).read_bytes()
                    self.assertIn(piece, data)
                    first = data[:data.index(piece)].count(b"\n") + 1
                    if first != int(span.split("-")[0]):
                        moves.append((cpv, name, span, first))
        self.assertEqual(applied, 8)
        self.assertEqual(moves, [(CATDVI, "kpathsea.c", "31-35", 37)])

    def test_review(self):
        recipes = [dict(cpv=c, effective={"LICENSE": e[0]}) for c, e in EXPECTED.items()]
        args = SimpleNamespace(recipes=self.work / "recipes", base_recipes=self.work / "base",
                               sources=self.sources, evidence=self.out / "owners.json",
                               captures=self.work, public_part=None, out=self.work / "draft")
        args.recipes.write_text(json.dumps(recipes))
        args.base_recipes.write_text("[]")
        result = review(args)
        self.assertCountEqual(result["issues"], [
            f"{cpv}: {issue}" for cpv in EXPECTED
            for issue in ("no selected records", "unknown RESTRICT")
        ])
        self.assertTrue(result["review_required"])
        self.assertFalse(any(r["redistributable"] for r in result["owners"].values()))
        generic = {"GPL-2", "GPL-3", "LGPL-2", "FDL-1.1", "CC0-1.0"}
        names = generic | {cpv.replace("/", "__") for cpv in EXPECTED}
        self.assertEqual(set(result["files"]),
                         {"LICENSES.md"} | {f"notices/{name}.txt" for name in names})
        for path, expected in result["files"].items():
            self.assertEqual(digest((args.out / path).read_bytes()), expected)
        markers = {
            GRISBI: ("ethereal", "OpenSSL", "special exception", "GTK+ Team", "Library General",
                     "Gnome Symbolic Icon Theme", "Documentation Libre GNU", "libofx",
                     "(c) 2003", "(c) 2004", "gsb-web-browser-16.png.tEXt.Author"),
            CATDVI: ("Adobe Glyph List", "DVIPSk", "kpathsea 3.2", "changelog-authors", "K&R2"),
            AIRSCAN: ("Joyent", "Thierry HUCHARD", "Chromium OS", "Mosberger-Tang"),
            PNMIXER: ("Ladisch", "volume_mapping.c", "Umicons", "Paul Sherman", "Szmigiero"),
            WMPASMAN: ("Brad Jorsch", "Autoconf Macro", "X Consortium", "Owen Taylor",
                       "_AC_RUN_LOG", "C99 6.10.3.5"),
        }
        for cpv, strings in markers.items():
            path = args.out / "notices" / (cpv.replace("/", "__") + ".txt")
            notice = path.read_bytes()
            for marker in strings:
                self.assertIn(marker.encode(), notice, (cpv, marker))
            if cpv == AIRSCAN:
                self.assertEqual(notice.count(b"As a special exception"), 2)
                self.assertEqual(notice.count(b"Joyent"), 2)
            if cpv == CATDVI:
                self.assertIn(b"Bj\xf6rn", notice)
        changed = json.loads(args.evidence.read_bytes())
        changed["owners"][GRISBI]["upstream"][0]["sha256"] = "0" * 64
        args.evidence = self.work / "altered"
        args.evidence.write_text(json.dumps(changed))
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            review(args)


if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        CACHE = Path(sys.argv.pop(1)).resolve()
    unittest.main()
