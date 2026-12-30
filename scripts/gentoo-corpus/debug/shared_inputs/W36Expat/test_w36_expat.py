"""Expat recovery controls and optional offline checks on pinned public files."""

import hashlib
import io
import os
import tarfile
import tempfile
import unittest
from argparse import Namespace
from collections import Counter
from pathlib import Path

import duckdb
import zstandard

import recover_expat
import bind36
import case_duplicates
import expat_index as index
import expat_sources as source
import review_metadata
import review_notices
from expat_installed import LIB, TOOL, WIDE
from expat_sources import CPV, PF, sha
from review_notices import decode
from test_w36_expat_binding import Batch, TARGET, save

CACHE = os.environ.get("W36EXPAT_CACHE")
PUBLIC = os.environ.get("W36EXPAT_INDEX")


class Controls(unittest.TestCase):
    def test_distfile(self):
        data = b"public"
        b2 = hashlib.blake2b(data).hexdigest()
        s512 = hashlib.sha512(data).hexdigest()
        line = f"DIST src 6 BLAKE2B {b2} SHA512 {s512}\n".encode()
        source.manifest_entry(line, "DIST", "src", data)
        for bad in (
            line * 2,
            line.replace(b" 6 ", b" 5 "),
            line.replace(b2.encode(), b"0" * 128),
            line.replace(s512.encode(), b"0" * 128),
            line.replace(b"src", b"other"),
        ):
            with self.assertRaises(ValueError):
                source.manifest_entry(bad, "DIST", "src", data)

    def test_member(self):
        data = b"verified"
        packed = zstandard.compress(data)
        header = tarfile.TarInfo(sha(data) + ".zst")
        header.size = len(packed)
        buf = header.tobuf() + packed
        row = dict(offset=1536, size=len(data), stored_size=len(packed), sha256=sha(data))
        self.assertEqual(index.member(row, buf, 1024), data)
        for changed in (
            dict(size=23),
            dict(offset=512),
            dict(stored_size=1),
            dict(sha256="0" * 64),
        ):
            with self.assertRaises(ValueError):
                index.member(row | changed, buf, 1024)
        with self.assertRaises(ValueError):
            index.member(row, buf[:-1], 1024)

    def test_bad_members(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "bad.tar.xz"
            for entry in ("bad/path", PF + "/../outside", PF + "/COPYING", PF + "/link"):
                with tarfile.open(path, "w:xz") as tar:
                    tar.addfile(tarfile.TarInfo(PF + "/COPYING"), io.BytesIO())
                    member = tarfile.TarInfo(entry)
                    if entry.endswith("link"):
                        member.type = tarfile.SYMTYPE
                        member.linkname = "/etc/passwd"
                    tar.addfile(member)
                with self.assertRaisesRegex(ValueError, "invalid source member"):
                    source.members(path)

    def test_offline_mismatches(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            save(root / index.MANIFESTS[index.ROOT], b"wrong root")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                index.public(root, False)
            out = root / "out"
            out.mkdir()
            with self.assertRaisesRegex(ValueError, "new output"):
                recover_expat.recover(root, out)


@unittest.skipUnless(CACHE, "set W36EXPAT_CACHE to the complete local cache")
class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name)
        cls.stage = cls.root / "review"
        cls.cache = Path(CACHE)
        cls.digests = recover_expat.recover(cls.cache, cls.stage)
        cls.report = bind36.recovered(cls.stage)

    def test_pins_and_placement(self):
        r = self.report
        self.assertEqual(self.digests["evidence.json"], bind36.EVIDENCE)
        self.assertTrue(r["review_required"])
        self.assertEqual(r["packages"], {})
        self.assertEqual(r["pilot_expat_inputs"], 0)
        self.assertEqual([row["input_count"] for row in r["pilot_invocations"]], [19, 19])
        for installation in (r["base"], r["target"]):
            self.assertEqual(len(installation["symbols"]["library_exports"]), 86)
            self.assertEqual(len(installation["symbols"]["xmlwf_imports"]), 41)
            self.assertIn("XML_Parse64", installation["symbols"]["library_exports"])
        self.assertEqual(r["source"]["archive"]["sha256"], recover_expat.DIST_SHA256)
        self.assertEqual(len(r["source"]["tree_files"]), 12)
        self.assertEqual(len(r["base"]["files"]), 19)
        self.assertEqual(len(r["base"]["symlinks"]), 4)
        self.assertFalse(r["base"]["repo_revisions"])
        self.assertEqual(r["target"]["repo_revisions"], {"gentoo": source.TREE})
        self.assertEqual(r["base"]["flags"]["BUILD_TIME"], "1795972432")
        self.assertEqual(r["target"]["flags"]["BUILD_TIME"], "1797418551")
        self.assertEqual(r["base"]["ebuild_sha256"], r["target"]["ebuild_sha256"])
        for name in (LIB, WIDE, TOOL):
            elf = r["target"]["elf"][name]
            link = r["target"]["shipped"][name]
            self.assertEqual(link["output_build_id"], elf["build_id"])
            self.assertNotEqual(link["output_sha256"], elf["sha256"])
            self.assertNotEqual(r["base"]["elf"][name]["build_id"], elf["build_id"])
        units = [
            i for r0 in r["target"]["shipped"].values() for i in r0["local_inputs"] if "member" in i
        ]
        self.assertEqual(
            (len(units), len({i["sha256"] for i in units}), len({i["member"] for i in units})),
            (23, 17, 13),
        )
        refs = decode((self.stage / "references.json").read_bytes())
        full = [r0 for r0 in refs if r0["index"] == "release"]
        self.assertEqual(
            (len(full), len({e["case_id"] for e in full}), len({e["cpv"] for e in full})),
            (841, 841, 111),
        )
        self.assertEqual(sum(r0["exit"] != 0 for r0 in full), 12)
        self.assertEqual(
            r["release_summary"]["shipped_runtime"],
            {"mapped": 220, "case_missing": 6, "package_missing": 1},
        )
        self.assertEqual(sum(len(row.get("runtime_paths", [])) for row in full), 225)
        self.assertTrue(all(row["input_index"] >= 0 for row in full))
        self.assertEqual(sum(r0["literal"] for r0 in full), 215)
        self.assertEqual(sum(r0["by_name"] for r0 in full), 567)
        [shared] = r["inputs"].values()
        self.assertEqual(shared["sha256"], r["base"]["elf"][LIB]["sha256"])
        self.assertEqual(len(shared["aliases"]), 8)
        [unsupported] = [p for p, a in shared["aliases"].items() if a["issues"]]
        self.assertIn("/15/", unsupported)

    def test_public_debug_target(self):
        debug = self.report["debug_target"]
        roles = debug["hints"]
        self.assertEqual(len(roles), 7)
        self.assertTrue(
            all(r["role"] is None and r["published_role"] == "build-internal" for r in roles)
        )
        self.assertEqual(
            Counter(r["suggested_role"] for r in roles), {"shipped": 3, "build-internal": 4}
        )
        self.assertEqual(len(debug["units"]), 27)
        upstream = self.report["owners"][CPV]["upstream"]
        self.assertEqual(len(debug["internal_notices"]), 4)
        members = {
            n["member"].split("/", 1)[1]: n["member_sha256"]
            for n in upstream + debug["internal_notices"]
        }
        for row in debug["units"].values():
            self.assertLessEqual(row["line_members"].items(), members.items())
        self.assertEqual(len({r["source"] for r in debug["units"].values()}), 17)
        parsers = [u for u in debug["units"].values() if u["source"] == "lib/xmlparse.c"]
        self.assertEqual(sorted(p["wide"] for p in parsers), [False, True])
        self.assertTrue(all("lib/siphash.h" in p["line_members"] for p in parsers))

    def test_notice_scope(self):
        owner = self.report["owners"][CPV]
        self.assertEqual((owner["license"], owner["restrict"]), ("MIT", "test"))
        self.assertFalse(owner["redistributable"])
        self.assertEqual(set(owner["texts"]), {"MIT", "CC0-1.0"})
        self.assertEqual(len(owner["upstream"]), 53)
        notice = {i["member"]: (self.stage / i["path"]).read_bytes() for i in owner["upstream"]}
        self.assertIn(b"Thai Open Source", notice[PF + "/COPYING"])
        self.assertNotIn(b"advertising", notice[PF + "/COPYING"])
        self.assertIn(b"advertising", (self.stage / owner["texts"]["MIT"]["path"]).read_bytes())
        self.assertIn(b"William Ahern", notice[PF + "/lib/siphash.h"])
        self.assertIn(b"CC0-1.0", notice[PF + "/lib/siphash.h"])
        self.assertIn(b"2026", notice[PF + "/lib/xmlparse.c"])
        docs = self.report["documentation"]
        self.assertIn("FDL-1.1", docs["texts"])
        self.assertIn(
            b"GNU Free Documentation License 1.1",
            (self.stage / docs["upstream"][0]["path"]).read_bytes(),
        )

    def test_unresolved_gcc_15_withholds_owner(self):
        x = Batch(self.root / "gcc15", self.stage, self.report)
        [shared] = self.report["inputs"].values()
        [(name, alias)] = [(p, a) for p, a in shared["aliases"].items() if a["issues"]]
        x.rec["inputs"].append(
            dict(
                path=name,
                real=alias["real"],
                symlinks=alias["symlinks"],
                sha256=shared["sha256"],
                size=shared["size"],
            )
        )
        x.prepare()
        self.assertEqual(x.run(), 1)
        result = decode(x.out.read_bytes())
        self.assertFalse(result["owners"])
        self.assertIn(alias["issues"][0], result["gaps"][CPV])

    def test_reviewers(self):
        r = self.report
        x = Batch(self.root / "batch", self.stage, r)
        [shared] = r["inputs"].values()
        start, _, digest = index.RANGES[shared["pack"]]
        span = (self.cache / digest).read_bytes()
        pos = shared["offset"] - start
        save(x.blob, span[pos : pos + shared["stored_size"]])
        x.prepare(self.cache / r["pilot_provenance"]["release_files"]["objects.parquet"])
        self.assertEqual(x.run(), 0)
        result = decode(x.out.read_bytes())
        self.assertEqual(len(result["uses"][CPV]), 7)
        self.assertTrue(all(ob["store_checked"] for ob in result["uses"][CPV]))
        self.assertFalse(result["owners"][CPV]["redistributable"])
        base = self.stage / "base-recipes.json"
        recipe = review_metadata.pool(b"[]", [(r["base_recipes_sha256"], base)], {CPV})[CPV]
        review_metadata.check_flags(CPV, recipe["flags"], [CPV])
        errors = []
        review_metadata.archives(
            CPV, recipe["archives"], {}, source.SOURCE, self.cache / "dist", errors
        )
        self.assertEqual(errors, [])
        # Supply only the test fixture's selection map. Consumer attribution remains unresolved.
        packages = {TARGET: {"approved": {x.raw_sha: {"input_owners": x.case["input_owners"]}}}}
        draft = review_notices.review(
            Namespace(
                recipes=save(x.root / "target", [dict(cpv=TARGET, effective=x.flags)]),
                base_recipes=base,
                sources=self.stage,
                captures=x.captures,
                public_part=None,
                evidence=save(x.root / "combined", dict(result, packages=packages)),
                out=x.root / "notices",
            )
        )
        self.assertEqual(set(draft["uncovered"]), {TARGET})
        self.assertFalse(draft["owners"][CPV]["redistributable"])
        self.assertEqual(len(draft["owners"][CPV]["notices"]), 3)
        self.assertTrue(any("CC0" in warning for warning in draft["warnings"]))

    @unittest.skipUnless(PUBLIC, "set W36EXPAT_INDEX to the inventory release directory")
    def test_all_public_debug_parts(self):
        _, *indexes = case_duplicates.pinned(Path(PUBLIC))
        self.assertEqual(len(indexes), 399)
        [obj] = self.report["inputs"].values()
        rows = duckdb.execute(
            """
            SELECT filename,cpv,case_id,cwd,argv0,env,args,inputs,exit,role,output
            FROM read_parquet(?,filename=true,union_by_name=true)
            WHERE list_contains(list_transform(inputs,lambda i: i.owner),?)
               OR list_contains(list_transform(inputs,lambda i: i.sha256),?) OR cpv=?
        """,
            [[str(p) for p in indexes], CPV, obj["sha256"], CPV],
        )
        names = [c[0] for c in rows.description]
        parts, targets, ids, aliases = set(), set(), set(), set()
        roles, canonical = Counter(), Counter()
        own = []
        for values in rows.fetchall():
            row = dict(zip(names, values, strict=True))
            if row["cpv"] == CPV:
                own.append(row)
                continue
            items = [i for i in row["inputs"] if i["owner"] == CPV or i["sha256"] == obj["sha256"]]
            [item] = items
            self.assertEqual(item["owner"], CPV)
            alias = obj["aliases"][item["path"]]
            self.assertFalse(alias["issues"] or item["response_file"] or row["exit"])
            self.assertEqual((item["sha256"], item["size"]), (obj["sha256"], obj["size"]))
            self.assertEqual(
                (item["real_path"], decode(item["symlinks"])), (alias["real"], alias["symlinks"])
            )
            identity = case_duplicates.evidence(row, True)
            canonical[identity["canonical"] == identity["published"]] += 1
            parts.add(row["filename"])
            ids.add(row["case_id"])
            targets.add(row["cpv"])
            aliases.add(item["path"])
            roles[row["role"]] += 1
        self.assertEqual((len(parts), len(ids), len(targets), len(aliases)), (72, 753, 308, 7))
        self.assertEqual(roles, {"build-internal": 737, "test": 9, "shipped": 7})
        self.assertEqual(canonical, {True: 217, False: 536})
        self.assertEqual(len(own), 7)
        self.assertEqual(sum(i["owner"] == CPV for r in own for i in r["inputs"]), 31)
        self.assertTrue(all(r["role"] == "build-internal" for r in own))
        self.assertEqual(
            sum(
                (r["cwd"], r["output"]) == (link["cwd"], link["output"])
                for r in own
                for link in self.report["target"]["shipped"].values()
            ),
            3,
        )


if __name__ == "__main__":
    unittest.main()
