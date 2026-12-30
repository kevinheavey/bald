"""Offline checks for the wave35part06 extractor. Pass the populated CACHE."""

import gettext
import hashlib
import io
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from pilot.wave35part06.extract import (
    PART, PUBLIC, REV, TARGETS, chunks, pilot, prepare, recipe, selections,
)
from review_notices import review

CRWX = "app-text/crwx-ng-0.3.1-r3"
GEANY = "dev-util/geany-2.1"
SANE = "media-gfx/sane-frontends-1.0.14-r7"
VOLUME = "media-sound/volumeicon-0.5.1-r2"
CACHE = None


def digest(data):
    return hashlib.sha256(data).hexdigest()


class SelectionTests(unittest.TestCase):
    def select(self, entries, **changes):
        data = b"one\r\ntwo\n"
        hashes = digest(json.dumps({"file": digest(data)}).encode())
        target = dict(root="pkg", ranges={"1-1": "file"}, members_sha256=hashes,
                      inventory_sha256=hashes)
        target.update(changes)
        stream = io.BytesIO()
        with tarfile.open(fileobj=stream, mode="w") as tar:
            for name, kind in entries:
                item = tarfile.TarInfo(name)
                item.type = kind
                if item.isfile():
                    item.size = len(data)
                tar.addfile(item, io.BytesIO(data))
        stream.seek(0)
        with tarfile.open(fileobj=stream) as tar:
            return selections(tar, target)

    def test_archive_identity(self):
        item = ("pkg/file", tarfile.REGTYPE)
        self.select([item])
        for path in ("other/file", "/pkg/file", "pkg/../file", "pkg//a", "pkg/./a", "pkg/a\\b"):
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "path"):
                self.select([item, (path, tarfile.REGTYPE)])
        for kind in (tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.FIFOTYPE, tarfile.DIRTYPE):
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "regular member"):
                self.select([("pkg/file", kind)])
        with self.assertRaisesRegex(ValueError, "duplicate member"):
            self.select([item, item])
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.select([item], ranges={"1-1": "file", "all": "file"})
        with self.assertRaisesRegex(ValueError, "members_sha256"):
            self.select([item], members_sha256="0" * 64)
        with self.assertRaisesRegex(ValueError, "inventory_sha256"):
            self.select([item, ("pkg/extra", tarfile.REGTYPE)])

    def test_slices(self):
        data = b"one\r\ntwo\nthree"
        self.assertEqual(list(chunks(data, "1-1 3-3")), [(".L1-1", b"one\r\n"), (".L3-3", b"three")])
        for span in ("", "0-1", "1-4", "2-1"):
            with self.subTest(span=span), self.assertRaises(ValueError):
                list(chunks(data, span))
        header = b"\x89PNG\r\n\x1a\n"
        field = b"\x00\x00\x00\x08tEXtAuthor\0Axxxx"
        for data in (b"bad", header, header + field[:-1], header + field * 2):
            with self.assertRaises(ValueError):
                list(chunks(data, ["Author"]))

    def test_recipe_rejects_drift(self):
        t = TARGETS[CRWX]
        dist = t["archive"]
        row = dict(cpv=CRWX, file=dist, size=t["size"], sha256=t["sha256"], license=t["license"])
        configs = [dict(cpv=CRWX, base_recipe=False, use=u, files=[dist],
                        ebuild="gentoo/app-text/crwx-ng/crwx-ng-0.3.1-r3.ebuild",
                        ebuild_sha256=t["ebuild_sha256"]) for u in t["uses"]]
        release = SimpleNamespace(configs={CRWX: configs}, sources={(CRWX, dist): row}, get=Mock())
        for field, bad, error in (("uses", t["uses"][:1], "configurations"),
                                  ("license", "GPL-2", "source row"),
                                  ("size", 1, "source row"),
                                  ("ebuild_sha256", "0" * 64, "ebuild")):
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, error):
                recipe(release, CRWX, {**t, field: bad})
        release.get.assert_not_called()
        for script in (b'# LICENSE="GPL-2+"', b'LICENSE="GPL-2"', b'LICENSE="GPL-2+"\nLICENSE+=" MIT"'):
            release.get.return_value.read_bytes.return_value = script
            with self.assertRaisesRegex(ValueError, "unexpected LICENSE"):
                recipe(release, CRWX, t)

    def test_requires_cache_and_new_output(self):
        with tempfile.TemporaryDirectory() as tmp, patch("sources.urlopen") as fetch:
            root = Path(tmp)
            with self.assertRaises(FileExistsError):
                prepare(root, root)
            with self.assertRaisesRegex(ValueError, "offline cache miss"):
                prepare(root, root / "missing")
            fetch.assert_not_called()
            self.assertFalse((root / "missing").exists())


class EvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if CACHE is None:
            raise unittest.SkipTest("pass populated CACHE for the four-CPV checks")
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.out = cls.root / "review"
        cls.release = CACHE / REV
        with patch("sources.urlopen", side_effect=AssertionError("offline")), \
                patch("subprocess.check_output", side_effect=AssertionError("offline")):
            cls.evidence = prepare(CACHE, cls.out)
        cls.audit = json.loads((cls.out / "members.json").read_bytes())

    def test_excerpts(self):
        counts = {
            CRWX: (109, 40, 4, 64), GEANY: (1755, 761, 73, 945),
            SANE: (67, 46, 7, 89), VOLUME: (68, 27, 1, 67),
        }
        self.assertEqual(counts.keys(), self.audit.keys())
        self.assertEqual(counts.keys(), self.evidence["owners"].keys())
        self.assertEqual(self.evidence["packages"], {})
        self.assertEqual(self.evidence, json.loads((self.out / "owners.json").read_bytes()))
        sources = self.out / "sources"
        for cpv, a in self.audit.items():
            owner = self.evidence["owners"][cpv]
            selected = a["members"]
            full = selected | a["other_members"]
            self.assertEqual(counts[cpv], (len(full), len(selected), len(a["unselected"]),
                                            len(owner["upstream"])))
            self.assertEqual(selected.keys(), a["ranges"].keys())
            self.assertFalse(selected.keys() & a["other_members"].keys())
            self.assertTrue(set(a["unselected"]) <= a["other_members"].keys())
            self.assertEqual(a["uses"], TARGETS[cpv]["uses"])
            self.assertIn(a["use"], a["uses"])
            self.assertEqual(a["revision"], "d816a027f196fc4fa25e17e3fa50815deac0e394")
            self.assertEqual(owner.keys(), {"license", "upstream", "texts", "exceptions"})
            self.assertEqual(owner["exceptions"], TARGETS[cpv]["exceptions"])
            self.assertTrue(owner["exceptions"])
            chunks = {}

            def collect(name, data, ranges):
                spans = ranges.split() if isinstance(ranges, str) else ranges
                for span in spans:
                    label = name.replace("/", "__")
                    chunk = data
                    if isinstance(ranges, list):
                        prefix = b"tEXt" + span.encode() + b"\0"
                        self.assertEqual(data.count(prefix), 1)
                        pos = data.index(prefix)
                        size = int.from_bytes(data[pos - 4:pos], "big")
                        chunk = data[pos + len(prefix):pos + 4 + size]
                        label += ".tEXt-" + span
                    elif span != "all":
                        start, end = map(int, span.split("-"))
                        chunk = b"".join(data.splitlines(True)[start - 1:end])
                        label += ".L" + span
                    path = "wave35part06/" + a["root"] + "/" + label
                    self.assertNotIn(path, chunks)
                    chunks[path] = digest(chunk)
                    self.assertEqual(chunk, (sources / path).read_bytes())

            archive = self.release / a["archive"]
            self.assertEqual(archive.stat().st_size, a["size"])
            self.assertEqual(digest(archive.read_bytes()), a["sha256"])
            seen = {}
            with tarfile.open(archive) as tar:
                for member in tar:
                    if member.isfile():
                        name = member.name.removeprefix(a["root"] + "/")
                        data = tar.extractfile(member).read()
                        seen[name] = digest(data)
                        if name in selected:
                            collect(name, data, a["ranges"][name])
            self.assertEqual(seen, full)
            for path, sha in a["tree"].items():
                data = (self.release / path).read_bytes()
                self.assertEqual(digest(data), sha)
                if path in a["gentoo_ranges"]:
                    collect(path, data, a["gentoo_ranges"][path])
            self.assertEqual(chunks, {r["path"]: r["sha256"] for r in owner["upstream"]})
            for token, ref in owner["texts"].items():
                data = (self.release / "gentoo/licenses" / token).read_bytes()
                self.assertEqual(digest(data), ref["sha256"])
                self.assertEqual(data, (sources / ref["path"]).read_bytes())

    def test_catalog_headers(self):
        a = self.audit[GEANY]
        folder = self.out / "sources/wave35part06" / a["root"]
        count = 0
        with tarfile.open(self.release / a["archive"]) as tar:
            for member in tar:
                if not member.name.endswith(".gmo"):
                    continue
                catalog = gettext.GNUTranslations(tar.extractfile(member))
                label = "po__" + Path(member.name).stem + ".po.L1-*"
                header, = folder.glob(label)
                self.assertIn(catalog.info()["last-translator"], header.read_text())
                count += 1
        self.assertEqual(count, 47)

    def test_embedded_icons(self):
        a = self.audit[CRWX]
        with tarfile.open(self.release / a["archive"]) as tar:
            prefix = a["root"] + "/src/resources/"
            data = tar.extractfile(prefix + "icons_res.h").read()
            payload = bytes(int(b, 16) for b in re.findall(rb"0x([0-9a-fA-F]{2})", data))
            with zipfile.ZipFile(io.BytesIO(payload)) as icons:
                self.assertEqual(len(set(icons.namelist())), 48)
                self.assertEqual(len(icons.namelist()), 48)
                for name in icons.namelist():
                    self.assertTrue(name.endswith(".png"))
                    self.assertEqual(icons.read(name), tar.extractfile(prefix + name).read())

    def test_recipe_edits(self):
        # Only the explicit edits before autoreconf, applied to verified files.
        expected = {
            GEANY: {
                "data/filetype_extensions.conf": "b21ddac331d6c9565ff4124c1a77de5bcf072d8459db024c152ddd05b076e9ac",
            },
            SANE: {
                "src/gtkglue.c": "ffa2a3c01578806fe128f11fe3e476dcf2eba2d611060a0c95edae39c6068211",
                "acinclude.m4": "eb2df481de3c1865d2eda6ed953655808898cff1ac2d05f00b116a9873d63d52",
                "aclocal.m4": "a8e89b1a08c74c548af9db03503cbba731e79224b109a40df3cdafb4a5783516",
                "configure": "8c51cf4154e087484119e6bfb463268a2e9ce1475c4274664a834145e224018d",
                "configure.in": "36b36c82cc5eec111db2b48d9c4b7e2c120962b661d6f71d75be6fcc88124fb1",
            },
            VOLUME: {
                "configure.ac": "2cf8df34803c96512b267741bb14ad42239d94408bd3f212a823d48df74cfe95",
            },
        }
        for cpv, rows in expected.items():
            a = self.audit[cpv]
            folder = self.root / a["root"]
            with tarfile.open(self.release / a["archive"]) as tar:
                for name in rows:
                    path = folder / name
                    path.parent.mkdir(parents=True, exist_ok=True)
                    path.write_bytes(tar.extractfile(a["root"] + "/" + name).read())
            aux = {Path(n).name: self.release / n for n in a["tree"] if "/files/" in n}
            for name in sorted(aux):
                if name.endswith(".patch"):
                    subprocess.run(["patch", "--batch", "--forward", "--fuzz=0", "-s", "-p1"],
                                   input=aux[name].read_bytes(), cwd=folder, check=True)
            if cpv == SANE:
                with (folder / "acinclude.m4").open("ab") as f:
                    for name in ("gtk-2.0.m4", "gimp-2.0.m4"):
                        f.write(aux[name].read_bytes())
            if cpv == GEANY:
                path = folder / "data/filetype_extensions.conf"
                data = path.read_bytes()
                self.assertEqual(data.count(b"*.sh;"), 1)
                path.write_bytes(data.replace(b"*.sh;", b"*.sh;*.ebuild;*.eclass;"))
            for name, sha in rows.items():
                edited = (folder / name).read_bytes()
                self.assertEqual(digest(edited), sha, name)
                # The explicit patches do not remove any selected notices.
                label = name.replace("/", "__") + ".L"
                for ref in self.evidence["owners"][cpv]["upstream"]:
                    if Path(ref["path"]).name.startswith(label):
                        data = (self.out / "sources" / ref["path"]).read_bytes()
                        self.assertTrue(data in edited, ref["path"])

    def test_review(self):
        args = SimpleNamespace(recipes=self.root / "recipes", base_recipes=self.root / "base",
                               captures=self.root / "empty", sources=self.out / "sources",
                               evidence=self.out / "owners.json", public_part=None,
                               out=self.root / "draft")
        args.captures.mkdir()
        args.recipes.write_text(json.dumps([dict(cpv=c, effective={"LICENSE": t["license"]})
                                            for c, t in TARGETS.items()]))
        args.base_recipes.write_text("[]")
        draft = review(args)
        self.assertCountEqual(draft["issues"], [
            f"{c}: {issue}" for c in TARGETS for issue in ("no selected records", "unknown RESTRICT")
        ])
        self.assertTrue(draft["review_required"])
        self.assertFalse(any(o["redistributable"] for o in draft["owners"].values()))
        notices = args.out / "notices"

        def notice(cpv):
            return (notices / (cpv.replace("/", "__") + ".txt")).read_bytes()

        for cpv, markers in {
            CRWX: [b"Vadim Lopatin", b"Aleksey Chernov", b"LLVM-exception"],
            GEANY: [b"scintilla__License.txt", b"scintilla__lexilla__License.txt", b"Shiro Kawai",
                    b"Brian Berliner", b"Masatake YAMATO", b"PropList.txt", b"John Kavadias",
                    b"geany-save-all.png.tEXt-Author\n\nJakub Steiner", b"design by Jesse Mayes",
                    b"po__Makevars.L1-5", b"first publish year"],
            SANE: [b"Tom Martone", b"Patrick Powell", b"Artistic License", b"Stephane Bakhos",
                   b"Tristan", b"Paul Walmsley", b"vsyslog functions from sane-backends"],
            VOLUME: [b"Jakub Steiner", b"licenses/GPL/2.0/", b"Ulrik Sverdrup",
                     b"Clemens Ladisch", b"John Lindgren"],
        }.items():
            for marker in markers:
                self.assertTrue(marker in notice(cpv), marker)
            for note in TARGETS[cpv]["exceptions"]:
                self.assertIn(f"{cpv}: reviewed exception requires verification: {note}",
                              draft["warnings"])
        self.assertEqual(notice(SANE).count(b"the authors of SANE give permission"), 11)
        self.assertEqual(notice(SANE).count(b"delete this exception notice"), 11)
        self.assertEqual(notice(GEANY).count(b"1998-2021 by Neil Hodgson"), 2)
        self.assertIn(b"\r\n", notice(VOLUME))
        for token in ("GPL-2", "HPND", "LGPL-2", "LGPL-2.1"):
            self.assertIn(f"notices/{token}.txt", draft["owners"][GEANY]["notices"])
        text = args.sources / "wave35part06/gentoo/licenses/GPL-2"
        self.addCleanup(text.write_bytes, text.read_bytes())
        text.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            review(args)

    def test_cache_tampering(self):
        # Limit this fixture to the indexed inputs for the first CPV.
        cache = self.root / "bad-cache" / REV
        for name in ("SHA256SUMS", "configurations.parquet", "sources.parquet",
                     *self.audit[CRWX]["tree"], TARGETS[CRWX]["archive"]):
            (cache / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(self.release / name, cache / name)
        path = cache / TARGETS[CRWX]["archive"]
        data = path.read_bytes()
        path.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            prepare(cache.parent, self.root / "rejected")
        self.assertFalse((self.root / "rejected").exists())
        part = cache.parent / PUBLIC / PART
        part.mkdir(parents=True)
        (part / "SHA256SUMS").write_bytes(b"invalid")
        with self.assertRaisesRegex(ValueError, "cache mismatch"):
            pilot(cache.parent, False, {})
        with self.assertRaisesRegex(ValueError, "pilot text mismatch"):
            pilot(CACHE, False, {"GPL-2": b"changed"})


if __name__ == "__main__":
    if len(sys.argv) > 1 and not sys.argv[1].startswith("-"):
        CACHE = Path(sys.argv.pop(1))
    unittest.main()
