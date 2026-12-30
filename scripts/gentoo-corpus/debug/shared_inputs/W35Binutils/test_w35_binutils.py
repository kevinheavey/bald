"""Focused offline tests. Set W35_BINUTILS_CACHE for the pinned integration case."""

import bz2
import hashlib
import json
import os
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from types import SimpleNamespace

import pyarrow as pa
import pyarrow.parquet as pq
import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import assemble_metadata
import base_evidence
import review_metadata
import review_notices
import validate

sys.path.insert(0, str(Path(__file__).resolve().parent))
import binutils_sources as source
import extract_binutils as worker

CPV = source.CPV
BFD = "249d1434fc46c835d68d351a2a4ec8413b1265981b8e77150d8d6441a01bd03c"
STATIC = "7058c889721a5880b66755967c2efee18449a79967b292ae20a7a88aa50ee507"
RECIPE = "0654e1defc380a2040f2b05ebfb2012320c602dbeb4aef253e6229566675106e"


class BinutilsTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)

    def test_wrong_pin_and_output_isolation(self):
        out = self.root / "out"
        pilot = self.root / "pilot"
        pilot.mkdir()
        (pilot / "SHA256SUMS").write_bytes(b"replacement")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            worker.extract(self.root, out)
        self.assertEqual(list(self.root.iterdir()), [pilot])
        out.mkdir()
        with self.assertRaisesRegex(ValueError, "already exists"):
            worker.extract(self.root, out)
        link = self.root / "broken"
        link.symlink_to("missing")
        with self.assertRaisesRegex(ValueError, "already exists"):
            worker.extract(self.root, link)

    def test_manifest_exact_kind_unique_name_and_both_digests(self):
        data = b"abc"
        line = f"DIST file 3 BLAKE2B {hashlib.blake2b(data).hexdigest()} SHA512 {hashlib.sha512(data).hexdigest()}"
        check = source.verify_manifest_entry
        check([line, line.replace("file", "file.sig")], "DIST", "file", data)
        for lines in (
            [line, line],
            [line.replace("DIST", "DATA")],
            [line.replace(" 3 ", " 4 ")],
            [line[:-1]],
            [line.replace("BLAKE2B ", "BLAKE2B 0")],
        ):
            with (
                self.subTest(lines=lines),
                self.assertRaisesRegex(ValueError, "Manifest"),
            ):
                check(lines, "DIST", "file", data)

    def test_range_integrity_with_and_without_frame_size(self):
        folder = self.root / "ranges"
        folder.mkdir()
        data = b"package bytes" * 2048
        digest = worker.sha(data)
        path = folder / (digest + ".zst")
        for write_size in (True, False):
            codec = zstandard.ZstdCompressor(write_content_size=write_size)
            frame = codec.compress(data)
            row = {"sha256": digest, "size": len(data), "stored_size": len(frame)}
            path.write_bytes(frame)
            self.assertEqual(worker.object_bytes(self.root, row), data)
            with self.assertRaisesRegex(ValueError, "range size"):
                worker.object_bytes(self.root, dict(row, stored_size=1))
            with self.assertRaisesRegex(ValueError, "wrong"):
                worker.object_bytes(self.root, dict(row, size=len(data) + 1))
            for bad in (frame[:-1], frame + b"extra", codec.compress(data[::-1])):
                path.write_bytes(bad)
                with self.assertRaises((ValueError, zstandard.ZstdError)):
                    worker.object_bytes(self.root, dict(row, stored_size=len(bad)))

    def test_target_spans_use_only_indexed_frames(self):
        target = self.root / "target"
        target.mkdir()
        (self.root / "root").mkdir()
        raw = b"script"
        frame = zstandard.ZstdCompressor().compress(raw)
        entry = {"sha256": worker.sha(raw), "size": len(raw)}
        row = dict(entry, pack="data/pack-00188.tar", offset=16, stored_size=len(frame))
        pq.write_table(pa.Table.from_pylist([row]), self.root / "root/objects.parquet")
        links = [{"local_inputs": [dict(entry, path="test.ver")], "output_sha256": BFD}]
        with self.assertRaisesRegex(ValueError, "target span"):
            worker.target_inputs(self.root, links)
        (target / "00188-12").write_bytes(b"skip" + frame + b"more")
        verified = worker.target_inputs(self.root, links)
        self.assertEqual(verified[entry["sha256"]]["kind"], "version script")
        (target / "00188-16").write_bytes(frame)
        with self.assertRaisesRegex(ValueError, "overlapping"):
            worker.target_inputs(self.root, links)

    def test_environment_selection_and_restriction(self):
        values = {
            "CATEGORY": "sys-libs",
            "PF": source.PF,
            "CHOST": "host",
            "SLOT": "0/2.47",
            "USE": "nls",
            "LICENSE": "|| ( GPL-3 LGPL-3 )",
            "RESTRICT": "test",
            "INHERITED": "dot-a",
            "CFLAGS": "-g",
            "CXXFLAGS": "-g",
            "LDFLAGS": "-g",
            "IUSE": "nls test",
            "BUILD_TIME": "1",
            "EAPI": "8",
            "repository": "gentoo",
            "BUILD_ID": "1",
            "BINPKGMD5": "0" * 32,
        }
        files = {key: value.encode() for key, value in values.items()}
        files.update(REPO_REVISIONS=b"{}", CONTENTS=b"")
        files[source.PF + ".ebuild"] = b"recipe"
        recipe = {
            "ebuild_sha256": worker.sha(b"recipe"),
            "archives": [{"file": "gnu"}, {"file": "gentoo"}],
        }
        saved = dict(
            values,
            A="gnu gentoo",
            PATCH_VER="1",
            PATCH_BINUTILS_VER="2.47",
            MY_P="binutils-2.47",
        )
        env = "".join(f'declare -x {k}="{v}"\n' for k, v in saved.items())

        def metadata(text):
            files["environment.bz2"] = bz2.compress(text.encode())
            return worker.metadata(
                files, recipe, {k.lower(): v for k, v in values.items()}, installed=True
            )

        self.assertEqual(metadata(env)["flags"]["RESTRICT"], "test")
        for text in (
            env.replace("gnu gentoo", "gnu"),
            env.replace("gnu gentoo", "gentoo gnu"),
            env.replace('RESTRICT="test"', 'RESTRICT="bindist"'),
            env + 'declare -- A="gnu gentoo"\n',
            env.replace("sys-libs", "sys-devel"),
            env.replace('PATCH_VER="1"', 'PATCH_VER="2"'),
        ):
            with self.assertRaises(ValueError):
                metadata(text)

    def test_exact_input_path_and_conflicts(self):
        path = "//usr/lib64/libbfd.so"
        real = "/usr/lib64/libbfd-2.47.so"
        links = [{"link": path[1:], "target": Path(real).name}]
        item = {
            "path": path,
            "real_path": real,
            "symlinks": json.dumps(links),
            "owner": CPV,
            "size": 12,
            "sha256": BFD,
            "response_file": False,
        }
        proof = {
            "real": real,
            "base_owner": CPV,
            "symlinks": links,
            "base": {"size": 12, "sha256": BFD},
        }
        base = SimpleNamespace(inspect=lambda p: proof if p == path else {})
        self.assertEqual(worker.check_input(base, item), real)
        for change in (
            {"owner": "sys-devel/binutils-2.47"},
            {"size": 13},
            {"sha256": STATIC},
            {"path": path[1:]},
            {"real_path": ""},
            {"symlinks": "[]"},
            {"response_file": True},
        ):
            with (
                self.subTest(change=change),
                self.assertRaisesRegex(ValueError, "ownership"),
            ):
                worker.check_input(base, dict(item, **change))
        del proof["base_owner"]
        with self.assertRaisesRegex(ValueError, "ownership"):
            worker.check_input(base, item)

    def test_literal_arguments_preserve_repetitions(self):
        real = "/usr/lib64/libbfd-2.47.so"
        alias = "/usr/lib64/libbfd.so"
        item = {"path": "/" + alias, "resolved": real}
        libraries = {real: {}, alias: {"target": Path(real).name}}
        args = [
            "-lbfd",
            "-L/bfd",
            "-lbfd2",
            "/tmp/libbfd.so",
            alias,
            "-lbfd",
            "-l:libbfd.so",
        ]
        self.assertEqual(
            worker.argument_matches(args, item, libraries),
            ["-lbfd", alias, "-lbfd", "-l:libbfd.so"],
        )

    def test_exact_dependency_metadata(self):
        flags = {
            "BUILD_TIME": "1",
            "BINPKGMD5": "a" * 32,
            "SLOT": "0/2.47",
            "USE": "nls",
        }
        consumer = "app-test/test-1"
        path = self.root / "packages.parquet"

        def check(rows):
            pq.write_table(
                pa.table({"cpv": [consumer], "dependencies": [json.dumps(rows)]}), path
            )
            worker.check_consumers(path, [{"consumer": consumer}], flags)

        check([[CPV, flags]])
        for deps in (
            [],
            [[CPV, flags], [CPV, flags]],
            [["sys-devel/binutils-2.47", flags]],
            [[CPV, dict(flags, BUILD_TIME="2")]],
        ):
            with self.assertRaisesRegex(ValueError, "conflicting installation"):
                check(deps)

    def test_comments_includes_and_template_mapping(self):
        data = b' /* Title */\n/* detail */\n/* Copyright\n   and permission */\n#include "../include/test.h"\n#include <missing>\n'
        selected = source.comments(data)
        self.assertEqual(
            [data[a.start() : a.end()] for a in selected],
            [b"/* Title */", b"/* Copyright\n   and permission */"],
        )
        self.assertEqual(
            list(source.literal_includes("bfd/foo.c", data, {"include/test.h"})),
            ["include/test.h"],
        )
        link = {
            "case_id": "a",
            "component": "bfd",
            "local_inputs": [
                {"path": ".libs/peigen.o", "sha256": "1"},
                {"path": ".libs/pex64igen.o", "sha256": "2"},
            ],
        }
        local = {"1": {"stt_file": "peigen.c"}, "2": {"stt_file": "pex64igen.c"}}
        mapping, _ = source.candidate_sources([link], local)
        self.assertEqual(set(mapping["a"].values()), {"bfd/peXXigen.c"})
        with self.assertRaisesRegex(ValueError, "wrong source file"):
            source.candidate_sources([link], {**local, "1": {"stt_file": "foreign.c"}})
        link["local_inputs"][0]["path"] = "../private.o"
        with self.assertRaisesRegex(ValueError, "unexpected object"):
            source.candidate_sources([link], local)

    def test_incomplete_signature_fails_closed(self):
        self.assertIsNone(source.verify_signature(self.root, None, self.root))
        (self.root / "signatures").mkdir()
        with self.assertRaisesRegex(ValueError, "Manifest"):
            source.verify_signature(self.root, lambda _: b"", self.root)

    def test_reject_wrong_configuration_and_foreign_archives(self):
        package = {"use": "nls"}
        ebuild = source.PACKAGE + source.PF + ".ebuild"
        selection = {
            "cpv": CPV,
            "use": "nls",
            "base_recipe": False,
            "ebuild": ebuild,
            "ebuild_sha256": BFD,
            "files": [source.ARCHIVE, source.PATCH],
        }
        pq.write_table(
            pa.Table.from_pylist(
                [
                    {"cpv": "sys-devel/binutils-2.47", "file": f}
                    for f in selection["files"]
                ]
            ),
            self.root / "sources.parquet",
        )
        for conf in (
            dict(selection, use="nls test"),
            dict(selection, files=[source.ARCHIVE]),
            selection,
        ):
            pq.write_table(
                pa.Table.from_pylist([conf]), self.root / "configurations.parquet"
            )
            with self.assertRaises(ValueError):
                source.package_sources(self.root, {ebuild: BFD}, package)

    @unittest.skipUnless(
        os.getenv("W35_BINUTILS_CACHE"), "set W35_BINUTILS_CACHE for the public files"
    )
    def test_pinned_offline_pool(self):
        cache = Path(os.environ["W35_BINUTILS_CACHE"])
        out = self.root / "pool"
        self.assertEqual(worker.extract(cache, out), RECIPE)
        self.assertEqual(out.stat().st_mode & 0o777, 0o700)
        evidence_path = out / "base-evidence.json"
        evidence = json.loads(evidence_path.read_bytes())
        self.assertFalse(evidence["redistributable"])
        self.assertFalse(evidence["packages"])
        self.assertTrue(evidence["review_required"])
        self.assertEqual(list(evidence["owners"]), [CPV])
        self.assertFalse(evidence["owners"][CPV]["redistributable"])
        self.assertEqual(evidence["pilot_cases"], [])
        self.assertEqual(len(evidence["pilot_cases_checked"]), 2)
        self.assertEqual(sum(evidence["pilot_cases_checked"].values()), 38)
        for name in ("base-recipes", "inputs", "attribution"):
            worker.verify(
                out / (name + ".json"), evidence[name.replace("-", "_") + "_sha256"]
            )
        self.check_builds(evidence)
        self.check_inputs(out, evidence)
        self.check_sources(out, cache, evidence)
        self.check_review(out, cache, evidence)

    def check_builds(self, evidence):
        self.assertEqual(evidence["base"]["repo_revisions"], {})
        self.assertEqual(
            evidence["target"]["repo_revisions"], {"gentoo": evidence["tree"]}
        )
        self.assertEqual(evidence["base"]["flags"]["BUILD_TIME"], "1790241122")
        self.assertEqual(evidence["target"]["flags"]["BUILD_TIME"], "1797420439")
        self.assertEqual(evidence["base"]["flags"]["RESTRICT"], "test")
        self.assertEqual(len(evidence["base"]["headers"]), 27)
        self.assertEqual(
            sum("generated" in h for h in evidence["base"]["headers"].values()), 2
        )
        for link in evidence["target"]["shipped_links"]:
            name = link["installed"]
            target = evidence["target"]["libraries"][name]
            self.assertEqual(link["output_build_id"], target["build_id"])
            self.assertNotEqual(link["output_sha256"], target["sha256"])
            self.assertNotEqual(
                target["build_id"], evidence["base"]["libraries"][name]["build_id"]
            )
        self.assertEqual(len(evidence["target"]["shipped_links"]), 5)
        local = evidence["target"]["local_inputs"]
        self.assertEqual(
            Counter(r["kind"] for r in local.values()),
            {
                "object": 78,
                "version script": 3,
                "local PIC archive": 1,
                "shipped link output": 2,
            },
        )
        (pic,) = [d for d, row in local.items() if row["kind"] == "local PIC archive"]
        for build in ("base", "target"):
            self.assertNotEqual(
                pic, evidence[build]["libraries"][worker.STATIC]["sha256"]
            )
        self.assertEqual(len(evidence["installed_without_release_object"]), 2)
        self.assertEqual(len(evidence["base"]["libraries"]), 12)

    def check_inputs(self, out, evidence):
        release = evidence["release_inputs"]
        self.assertEqual(len(release), 4)
        self.assertEqual({k for k, v in release.items() if v["shared"]}, {BFD, STATIC})
        self.assertEqual(
            set(evidence["shared_paths"]),
            {worker.STATIC, "/usr/lib64/libbfd.so", release[BFD]["real_path"]},
        )
        self.assertEqual(release[BFD]["path_counts"]["//usr/lib64/libbfd.so"], 5)
        inputs = json.loads((out / "inputs.json").read_bytes())
        self.assertEqual(
            (
                len(inputs),
                len({i["case_id"] for i in inputs}),
                len({i["consumer"] for i in inputs}),
            ),
            (1080, 933, 35),
        )
        self.assertEqual(
            Counter(i["sha256"] for i in inputs if i["shared"]), {BFD: 169, STATIC: 863}
        )
        self.assertEqual(sum(i["exit"] != 0 for i in inputs), 39)
        self.assertTrue(all(i["owner"] == CPV for i in inputs))
        indirect = [i for i in inputs if not i["argument_matches"]]
        self.assertEqual(len(indirect), 10)
        self.assertTrue(all(i["same_case_needed_by"] for i in indirect))
        self.assertEqual(sum("-liberty" in i["argument_matches"] for i in inputs), 254)
        self.assertEqual(sum("-lbfd" in i["argument_matches"] for i in inputs), 94)

    def check_sources(self, out, cache, evidence):
        a = json.loads((out / "attribution.json").read_bytes())
        self.assertEqual(len(a["patches"]), 6)
        self.assertEqual(len(a["target_version_scripts"]), 3)
        for name, digest in a["target_version_scripts"].items():
            self.assertEqual(digest, a["source_members"][name]["sha256"])
        self.assertEqual(len(a["patched_files"]), 22)
        self.assertEqual(len(a["libiberty_members"]), 67)
        self.assertIn(
            "include/dwarf2.def", a["libiberty_members"]["dwarfnames.o"]["line_files"]
        )
        self.assertIn("bfd/coff-i386.c", a["source_members"])
        self.assertIn(
            "libiberty/cp-demangle.c",
            a["permission_references"]["unlimited permission"],
        )
        self.assertEqual(
            sum(len(m) for m in a["target_source_candidates"].values()), 94
        )
        sig = evidence["source"]["tree"]["supplemental_signature"]
        if (cache / "signatures").is_dir():
            self.assertEqual(
                sig["fingerprint"], "3A24BC1E8FB409FA9F14371813FCEF89DD9E3C4F"
            )
        else:
            self.assertIsNone(sig)

    def check_review(self, out, cache, evidence):
        # Check the installed side of the two review helpers without any selections.
        recipes = out / "base-recipes.json"
        rows = review_metadata.pool(
            (cache / "pilot/base-recipes.json").read_bytes(), [(RECIPE, recipes)], {CPV}
        )
        row = rows[CPV]
        self.assertEqual(row["location"], "var/db/pkg/" + CPV)
        review_metadata.check_flags(CPV, row["flags"], [CPV])
        with self.assertRaisesRegex(ValueError, "owner review mismatch"):
            review_metadata.check_flags(CPV, row["flags"], evidence["owners"])
        entries = base_evidence.release_index(
            cache / "src/sources.parquet",
            evidence["release_files"]["src/sources.parquet"],
            [CPV],
        )[CPV]
        index = {
            (CPV, n): (v["url"].removeprefix(base_evidence.URL), v["sha256"], v["size"])
            for n, v in entries.items()
        }
        errors = []
        review_metadata.archives(
            CPV, row["archives"], index, base_evidence.URL, cache, errors
        )
        self.assertFalse(errors)
        dummy = "test/dummy-1"
        target = self.root / "dummy.json"
        target.write_text(json.dumps([{"cpv": dummy, "effective": {}}]))
        args = SimpleNamespace(
            recipes=target,
            base_recipes=recipes,
            evidence=out / "base-evidence.json",
            captures=self.root,
            sources=out,
            public_part=None,
            out=self.root / "draft",
        )
        draft = review_notices.review(args)
        self.assertEqual(set(draft["uncovered"]), {dummy})
        self.assertTrue(
            draft["issues"] and all(dummy in issue for issue in draft["issues"])
        )
        owner = draft["owners"][CPV]
        self.assertFalse(owner["redistributable"])
        self.assertEqual(owner["license"], "|| ( GPL-3 LGPL-3 )")
        self.assertEqual(len(owner["notices"]), 4)
        notice = (args.out / "notices/sys-libs__binutils-libs-2.47.txt").read_bytes()
        for fragment in (
            b"Version 2.1, February 1999",
            b"Regents of the University",
            b"%sccs.include.redist.c%",
            b"GCC Runtime Library Exception",
            b"unlimited permission",
            b"install PIC version",
            b"binutils-2.47/libctf/libctf-nobfd.ver",
            b"Copyright 1999-2026 Gentoo Authors",
            b"gentoo/binutils-2.47",
        ):
            self.assertIn(fragment, notice)
        # Exercise the installed license row through both GFM and literal
        # forms. The isolated fixture has no capture or publication data.
        files = assemble_metadata.read_stage(args.out, draft["files"])
        files["LICENSES.md"] = b"".join(
            line
            for line in files["LICENSES.md"].splitlines(keepends=True)
            if dummy.encode() not in line
        )
        legal = assemble_metadata.legal(files, {CPV: owner})
        self.assertIn(b"&#124;&#124; ( GPL-3 LGPL-3 )", legal)
        (args.out / "LICENSES.md").write_bytes(legal)
        pq.write_table(
            pa.Table.from_pylist([dict(evidence["licenses"], uses=["input"])]),
            args.out / "licenses.parquet",
        )
        pq.write_table(
            pa.Table.from_pylist(
                [
                    dict(archive, cpv=CPV, license=owner["license"])
                    for archive in row["archives"]
                ]
            ),
            args.out / "sources.parquet",
        )
        validate.check_sources(args.out, {}, {}, rows)
        (out / "W35Binutils/libiberty-comments.txt").write_bytes(b"modified")
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            review_notices.review(args)


if __name__ == "__main__":
    unittest.main()
