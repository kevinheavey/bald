"""Offline controls, plus optional checks of the public cache and local rebuilds."""

import bz2
import hashlib
import io
import json
import os
import tarfile
import tempfile
import unittest
from argparse import Namespace
from collections import Counter
from pathlib import Path

import bind36
import nxml_inputs as pins
import nxml_installed as installed
import nxml_sources as sources
import recover_nxml
import review_notices
import zstandard
from nxml_inputs import CPV, LIB_SHA, MRSS, PF, REAL, SONAME, TAIL, parse, sha

CACHE = os.environ.get("W36_NXML_CACHE")
BUILD = os.environ.get("W36_NXML_BUILD")


def packed(name, compressed):
    header = tarfile.TarInfo(name)
    header.size = len(compressed)
    return header.tobuf() + compressed


class Local(unittest.TestCase):
    def test_pack_range(self):
        data = b"hello world"
        z = zstandard.ZstdCompressor().compress
        encoded = z(data[:6]) + z(data[6:])
        name = sha(data) + ".zst"
        row = {"sha256": sha(data), "offset": 1536, "size": len(data), "stored_size": len(encoded)}
        blob = packed(name, encoded)
        self.assertEqual(pins.unpack_member(blob, 1024, row), data)
        for wrong in (
            {"offset": 512},
            {"offset": 1537},
            {"stored_size": len(encoded) - 1},
            {"size": 99},
            {"size": 3},
        ):
            with self.subTest(wrong=wrong), self.assertRaises((ValueError, tarfile.TarError)):
                pins.unpack_member(blob, 1024, dict(row, **wrong))
        for raw in (encoded[:-1], encoded + z(b""), z(b"hello worlz")):
            with self.assertRaises(ValueError):
                pins.unpack_member(packed(name, raw), 1024, dict(row, stored_size=len(raw)))
        with self.assertRaisesRegex(ValueError, "header"):
            pins.unpack_member(packed("other.zst", encoded), 1024, row)

    def test_cache_and_output_fail_closed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            item = root / "bad"
            item.write_bytes(b"bad")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                pins.cached(item, "", sha(b"expected"), True)
            self.assertEqual(item.read_bytes(), b"bad")
            with self.assertRaisesRegex(ValueError, "new output"):
                recover_nxml.recover(root, root)
            with self.assertRaises(FileNotFoundError):
                recover_nxml.recover(root, root / "new")
            self.assertFalse((root / "new").exists())

    def test_manifest(self):
        data = b"abcd"
        a = "BLAKE2B " + hashlib.blake2b(data).hexdigest()
        b = "SHA512 " + hashlib.sha512(data).hexdigest()
        row = f"DIST file 4 {a} {b}\n"
        for good in (row, f"DIST file 4 {b} {a}\n"):
            sources.check_manifest(good.encode(), "DIST", "file", data)
        for bad in (row + row, row.replace(" 4 ", " 5 "), row.replace(b, a), row[:-2], ""):
            with self.assertRaises(ValueError):
                sources.check_manifest(bad.encode(), "DIST", "file", data)

    def test_gpkg_inventory(self):
        def archive(*names):
            stream = io.BytesIO()
            with tarfile.open(fileobj=stream, mode="w") as tar:
                for name in names:
                    entry = tarfile.TarInfo(name)
                    if name.endswith("link"):
                        entry.type, entry.linkname = tarfile.SYMTYPE, "target"
                    tar.addfile(entry)
            return stream.getvalue()

        self.assertEqual(installed.members(archive("image/link"), "image"), {"link": "target"})
        for names in (
            ("other/a",),
            ("metadata/../a",),
            ("metadata//a",),
            ("metadata/link",),
            ("metadata/a", "metadata/a"),
        ):
            with self.subTest(names=names), self.assertRaises(ValueError):
                installed.members(archive(*names), "metadata")

    def test_installed_contents(self):
        obj = f"obj /x {installed.md5(b'data')} 123\n"
        link = "sym /alias -> x 123\n"
        files = {"/alias": "x", "/x": b"data"}
        installed.check_contents((link + obj).encode(), files)
        for bad in (link, obj, obj + link + obj, link.replace(" x ", " y ") + obj):
            with self.assertRaises(ValueError):
                installed.check_contents(bad.encode(), files)

    def test_saved_declarations(self):
        flags = dict.fromkeys(
            [
                "CHOST",
                "CFLAGS",
                "CXXFLAGS",
                "LDFLAGS",
                "SLOT",
                "LICENSE",
                "USE",
                "IUSE",
                "INHERITED",
                "KEYWORDS",
                "EAPI",
            ],
            "foo",
        )
        text = "".join(f'declare -x {key}="{value}"\n' for key, value in flags.items())
        text += f'declare -- A="{sources.TARBALL}"\ndeclare SRC_URI="{sources.SRC_URI}"\n'
        good = text + 'declare RESTRICT=""\n'
        saved = installed.declarations(bz2.compress(good.encode()), flags)
        self.assertEqual(saved["RESTRICT"], "")
        for bad in (
            text,
            good + 'declare RESTRICT="fetch"\n',
            text + 'declare RESTRICT="mirror"\n',
            good.replace(sources.TARBALL, "other.tar"),
            good.replace("foo", "bar", 1),
        ):
            with self.assertRaises(ValueError):
                installed.declarations(bz2.compress(bad.encode()), flags)

    def test_generated_header(self):
        with self.assertRaisesRegex(ValueError, "nxml.h.in"):
            sources.generated({"src/nxml.h.in": b"@VERSION@ @VERSION@"})


@unittest.skipUnless(CACHE, "set W36_NXML_CACHE for the pinned release")
class Release(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.stage = cls.root / "stage"
        cls.digest = recover_nxml.recover(Path(CACHE), cls.stage)
        cls.release = parse((cls.stage / "release.json").read_bytes())

    def test_identity_and_placement(self):
        d = self.release
        self.assertEqual(self.digest, bind36.RELEASE_SHA)
        self.assertTrue(d["review_required"])
        pilot = d["pins"]["pilot"]
        self.assertEqual(
            [pilot[k] for k in ("cases", "inputs", "objects", "owner_matches")], [2, 38, 20, 0]
        )
        self.assertEqual(len(d["objects"]), 23)
        self.assertEqual(
            d["source"]["archive"]["sha256"],
            "c6de3c486f37c064eeae7d94e74f8dd25328e23effd8409a26a1170c19203ab4",
        )
        self.assertEqual(d["dependency"]["elf"]["sha256"], LIB_SHA)
        self.assertEqual(
            d["dependency"]["elf"]["build_id"], "c62b9ae96aa5678108b37fb44e1c41900f1cf441"
        )
        self.assertNotIn("RESTRICT", d["dependency"]["flags"])
        self.assertEqual(d["dependency"]["saved"]["RESTRICT"], "")
        self.assertIsNone(d["dependency"]["contents_sha256"])
        self.assertTrue(d["target"]["contents_sha256"])
        self.assertEqual(d["target"]["elf"]["path"], REAL)
        self.assertEqual(d["target"]["elf"]["build_id"], "0562b790586a414624f8e134fbddcd0b512fc76d")
        roles = d["roles"]
        self.assertEqual(roles["matching_alloc_sections"], 28)
        self.assertEqual(
            len({LIB_SHA, d["target"]["elf"]["sha256"], roles["preinstall"]["sha256"]}), 3
        )
        self.assertEqual(
            Counter(c["role"] for c in roles["cases"]),
            {"configure-probe": 10, "shipped": 1, "test": 3},
        )
        self.assertEqual(sum(len(c.get("objects", [])) for c in roles["cases"]), 15)
        self.assertEqual(Counter(c["cpv"] for c in d["uses"]), {MRSS: 5, TAIL: 1})
        self.assertTrue(all(c["input"]["sha256"] == LIB_SHA for c in d["uses"]))
        self.assertIn(SONAME, d["consumers"][MRSS]["installed"]["needed"])
        tail = d["consumers"][TAIL]
        self.assertNotIn(SONAME, tail["installed"]["needed"])
        self.assertIn(SONAME, tail["via"]["installed"]["needed"])

    def test_original_bytes(self):
        owner, reference = bind36.recovered(self.stage)
        self.assertFalse(owner["redistributable"])
        self.assertEqual(owner["license"], "LGPL-2.1+")
        self.assertEqual(reference["gpkg_sha256"], pins.DEPENDENCY)
        self.assertNotIn("RESTRICT", reference["flags"])
        self.assertEqual(set(owner["texts"]), {"LGPL-2.1"})
        blocks = {i["sha256"]: (self.stage / i["path"]).read_bytes() for i in owner["upstream"]}
        members = self.release["members"]
        self.assertEqual(len(members), 34)
        with tarfile.open(Path(CACHE) / "src" / pins.DIST) as tar:
            for name, member in members.items():
                raw = tar.extractfile(PF + "/" + name).read()
                self.assertEqual(sha(raw), member["sha256"])
                for a, b, digest in member["ranges"]:
                    self.assertEqual(raw[a:b], blocks[digest])
        self.assertEqual(set(blocks), {h for m in members.values() for _, _, h in m["ranges"]})
        self.assertEqual(sum(len(m["ranges"]) for m in members.values()), 25)
        self.assertEqual(len(blocks), 7)
        grants = [b for b in blocks.values() if b.startswith(b"/* nXml - Copyright")]
        self.assertEqual(sorted(map(len, grants)), [863, 865])
        self.assertTrue(all(b"version 2.1" in b and b"any later version" in b for b in grants))
        self.assertTrue(any(b"LGPL 2.0" in b for b in blocks.values()))

    def test_notice_reviewer(self):
        # Leave this unrelated target entirely unreviewed.
        target = "app-test/consumer-1"
        recipes = self.root / "recipes.json"
        recipes.write_text(
            json.dumps([{"cpv": target, "effective": {"LICENSE": "MIT", "RESTRICT": ""}}])
        )
        out = self.root / "notices-check"
        report = review_notices.review(
            Namespace(
                captures=self.root,
                recipes=recipes,
                base_recipes=self.stage / "base-recipes.json",
                public_part=None,
                sources=self.stage,
                evidence=self.stage / "evidence.json",
                out=out,
            )
        )
        self.assertTrue(report["review_required"])
        self.assertTrue(report["issues"] and all(i.startswith(target) for i in report["issues"]))
        self.assertTrue(any("LGPL 2.0" in w for w in report["warnings"]))
        row = report["owners"][CPV]
        self.assertFalse(row["redistributable"])
        self.assertEqual(
            row["notices"], ["notices/LGPL-2.1.txt", "notices/net-libs__" + PF + ".txt"]
        )
        self.assertIn(b"Andrea Marchesini", (out / row["notices"][1]).read_bytes())
        self.assertEqual(
            (out / row["notices"][0]).read_bytes(),
            (Path(CACHE) / "src/gentoo/licenses/LGPL-2.1").read_bytes(),
        )

    @unittest.skipUnless(BUILD, "set W36_NXML_BUILD for the locally installed GPKG")
    def test_dependency_installation(self):
        rebuilt = Path(BUILD) / "rebuilt"
        vdb = rebuilt / "vdb"
        ref = self.release["dependency"]
        _, blobs = pins.objects(Path(CACHE), {pins.DEPENDENCY})
        meta, image = installed.gpkg(blobs[pins.DEPENDENCY], CPV, "1")
        installed.check_contents((vdb / "CONTENTS").read_bytes(), image)
        checks = (rebuilt / "installed.sha256").read_text().splitlines()
        self.assertEqual(pins.unique(line.split("  ")[::-1] for line in checks), ref["files"])
        for name in (
            PF + ".ebuild",
            "BUILD_TIME",
            "BUILD_ID",
            "USE",
            "LICENSE",
            "INHERITED",
            "REPO_REVISIONS",
            "NEEDED.ELF.2",
        ):
            self.assertEqual((vdb / name).read_bytes(), meta[name])
        self.assertEqual((vdb / "BINPKGMD5").read_text().strip(), ref["flags"]["BINPKGMD5"])
        env = (vdb / "environment.bz2").read_bytes()
        self.assertEqual(installed.declarations(env, ref["flags"]), ref["saved"])
        self.assertNotEqual(sha(env), ref["build_environment_sha256"])

    @unittest.skipUnless(BUILD, "set W36_NXML_BUILD for independent local builds")
    def test_rebuilt_artifacts(self):
        d = self.release
        rebuilt = Path(BUILD) / "rebuilt"
        for name, item in d["members"].items():
            if name.startswith("src/") and name.endswith((".c", ".h", ".h.in")):
                self.assertEqual(
                    sha((rebuilt / "debug-src" / Path(name).name).read_bytes()), item["sha256"]
                )
        self.assertEqual(
            sha((rebuilt / "debug-src/nxml.h").read_bytes()),
            d["target"]["files"]["/usr/include/nxml.h"],
        )
        [case] = [c for c in d["roles"]["cases"] if c["role"] == "shipped"]
        for linker, variant in (("bfd", "dependency"), ("lld", "target")):
            directory = rebuilt / (linker + "-objects")
            for obj in case["objects"]:
                self.assertEqual(
                    sha((directory / Path(obj["path"]).name).read_bytes()), obj["sha256"]
                )
            self.assertEqual(
                sha((rebuilt / (linker + "-installed")).read_bytes()), d[variant]["elf"]["sha256"]
            )
        self.assertEqual(
            sha((rebuilt / "lld-objects" / Path(REAL).name).read_bytes()), case["output_sha256"]
        )
        linked, image = [
            (rebuilt / name).read_bytes() for name in ("debug-linked", "debug-installed")
        ]
        self.assertNotEqual(linked, image)
        self.assertEqual(installed.allocated(linked), installed.allocated(image))
        self.assertEqual(
            installed.dynamic(linked)["build_id"], installed.dynamic(image)["build_id"]
        )

    @unittest.skipUnless(BUILD, "set W36_NXML_BUILD for real private captures")
    def test_local_debug_captures(self):
        base = Path(BUILD)
        for cpv, links, objects in ((CPV, 4, 15), (MRSS, 5, 12), (TAIL, 1, 1)):
            gate = parse((base / (cpv.split("/")[1] + ".gate.json")).read_bytes())
            self.assertTrue(gate["ok"])
            self.assertEqual((gate["cpv"], gate["configuration"]), (cpv, "debug"))
            self.assertEqual((len(gate["evidence"]), len(gate["objects"])), (links, objects))
            self.assertTrue(
                all(
                    r["identical"] and r["actual"] == r["reference"]
                    for r in gate["evidence"].values()
                )
            )
            self.assertTrue(
                all(r["debug_info_bytes"] and r["producers"] for r in gate["objects"].values())
            )
        roles = parse((base / "target-roles.json").read_bytes())["cases"]
        self.assertTrue(all(r["reason"] == "exact-release" and r["role"] is None for r in roles))
        self.assertEqual(Counter(r["suggested_role"] for r in roles), {"shipped": 1, "test": 3})
        result = bind36.bind(
            base / "recaptured", base / "draft.json", base / "candidates.csv", self.stage
        )
        self.assertTrue(result["snapshot_checked"])
        self.assertNotIn("restrict", result["owners"][CPV])
        self.assertEqual(len(result["uses"][CPV]), 6)
        self.assertTrue(
            all(
                u["store_checked"] and not u["issues"] and u["path"] == bind36.GCC
                for u in result["uses"][CPV]
            )
        )


if __name__ == "__main__":
    unittest.main()
