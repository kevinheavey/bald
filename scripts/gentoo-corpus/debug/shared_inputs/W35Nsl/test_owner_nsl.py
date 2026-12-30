"""Offline libnsl checks. Set W35NSL_CACHE for the public-data round trip."""

from argparse import Namespace
import hashlib
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest

import pyarrow as pa
import pyarrow.parquet as pq

import owner_nsl as nsl
import nsl_installed as installed
import nsl_sources as src
import review_metadata
import review_notices


class OwnerNslTest(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.out = self.root / "out"

    def test_untrusted_pilot_and_existing_destination(self):
        pilot = self.root / "pilot"
        pilot.mkdir()
        (pilot / "SHA256SUMS").write_bytes(b"other pilot")
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            nsl.stage(self.root, self.out)
        self.assertFalse(self.out.exists())
        self.out.mkdir()
        with self.assertRaisesRegex(ValueError, "new private"):
            nsl.stage(self.root, self.out)

    def test_manifest_exact_entry(self):
        data = b"libnsl"
        line = (
            f"DIST {src.DIST} 6 BLAKE2B {hashlib.blake2b(data).hexdigest()} "
            f"SHA512 {hashlib.sha512(data).hexdigest()}\n"
        )
        src.manifest_entry(line, "DIST", src.DIST, data)
        for bad in (
            line * 2,
            line.replace("2.0.1", "1.3.0"),
            line.replace(" 6 ", " 7 "),
            line.replace("BLAKE2B ", "BLAKE2B 0"),
            line[:-3] + "xx",
        ):
            with self.assertRaisesRegex(ValueError, "Manifest mismatch"):
                src.manifest_entry(bad, "DIST", src.DIST, data)

    def test_literal_build_list_and_consecutive_credits(self):
        make = b"units = one.c \\\n    two.c\n"
        self.assertEqual(src.build_list(make, "units"), ["src/one.c", "src/two.c"])
        for bad in (b"../unit.c", b"one.c one.c", b"$(FILES)"):
            with self.assertRaises(ValueError):
                src.build_list(b"units = " + bad, "units")
        prefix = b"/* Modified by X */\n/* Copyright Y\n * Redistribution terms */\n"
        for name in ("yp_xdr.c", "yp.x", "ypupd.h"):
            self.assertEqual(src.excerpt(name, prefix + b"int i;"), prefix)
            with self.assertRaisesRegex(ValueError, "missing notice"):
                src.excerpt(name, b"/* no grant */")

    def test_declarations_must_be_explicit_and_unique(self):
        values = dict(A=src.DIST, RESTRICT="")
        archive = f'declare -x A="{src.DIST}"\n'.encode()
        empty = b'declare RESTRICT=""\n'
        installed.declarations(archive + empty, values)
        for saved in (
            archive,
            archive + empty * 2,
            archive + b'declare RESTRICT="bindist"',
            archive * 2 + empty,
            archive.replace(b".xz", b".gz") + empty,
        ):
            with self.assertRaisesRegex(ValueError, "saved"):
                installed.declarations(saved, values)

    def test_no_archive_link_or_duplicate_metadata(self):
        for kind in (tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.REGTYPE):
            data = io.BytesIO()
            with tarfile.open(fileobj=data, mode="w") as archive:
                m = tarfile.TarInfo("metadata/USE")
                m.type = kind
                archive.addfile(m)
                archive.addfile(m)
            with self.assertRaisesRegex(ValueError, "metadata/USE"):
                installed.unpack(data.getvalue(), "metadata/")

    def test_no_alias_or_md5_substitution(self):
        raw = {
            "CONTENTS": (
                f"sym {installed.LINK} -> libnsl.so.3.0.0 1\nobj {nsl.REAL} {'0' * 32} 1\n"
            ).encode()
        }
        image = {installed.LINK: "libnsl.so.1", nsl.REAL: b"ELF"}
        with self.assertRaisesRegex(ValueError, "link mismatch"):
            installed.image_files(raw, image, [], {})
        image[installed.LINK] = "libnsl.so.3.0.0"
        with self.assertRaisesRegex(ValueError, "CONTENTS mismatch"):
            installed.image_files(raw, image, [], {})

    def test_reference_join_rejects_partial_matches(self):
        path = self.root / "cases.parquet"
        item = dict(
            owner=src.CPV,
            sha256=nsl.SHARED,
            real_path=nsl.REAL,
            path="//usr/lib64/libnsl.so",
            size=30648,
            response_file=False,
            symlinks="[]",
        )
        case = dict(
            cpv="test/consumer-1",
            case_id="one",
            role="test",
            origin="test-build",
            exit=0,
            inputs=[item],
        )

        def scan(second):
            pq.write_table(pa.Table.from_pylist([case, second]), path)
            return nsl.observations(path)

        other = dict(case, case_id="two")
        cases, paths, targets = scan(other)
        self.assertEqual(set(cases), {"one", "two"})
        self.assertEqual(list(paths), [item["path"]])
        self.assertEqual(targets, [])
        for change in (
            dict(owner=""),
            dict(sha256="0" * 64),
            dict(real_path=installed.LINK + ".1"),
            dict(size=0),
            dict(response_file=True),
            dict(symlinks="[{}]"),
        ):
            with self.assertRaisesRegex(ValueError, "conflicting input"):
                scan(dict(other, inputs=[item | change]))
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            scan(case)

    def test_same_use_does_not_identify_the_build(self):
        base = {"USE": "amd64", "BUILD_TIME": "1", "SLOT": "0/3", "BINPKGMD5": "a"}
        target = base | {"BUILD_TIME": "2", "BINPKGMD5": None}
        snapshots = {src.CPV: target, "test/consumer-1": base}
        args = {"fields": base}, {"fields": target}
        self.assertEqual(nsl.check_snapshots(snapshots, *args), base)
        snapshots["test/consumer-1"] = target
        with self.assertRaisesRegex(ValueError, "snapshot mismatch"):
            nsl.check_snapshots(snapshots, *args)

    def test_shipment_needs_same_successful_runtime_link(self):
        link = dict(
            case_id="a",
            role="shipped",
            exit=0,
            origin="full-build",
            flavor="lld",
            machine="x86-64",
            output_kind="dyn",
            output=".libs/libnsl.so.3.0.0",
        )
        runtime = dict(base_sha256="base", outputs=[dict(path=nsl.REAL, case_id="a")])
        self.assertEqual(nsl.release_link([link], runtime, "base"), link)
        for change in (
            dict(case_id="b"),
            dict(exit=1),
            dict(role="configure-probe"),
            dict(output="other/libnsl.so.3.0.0"),
            dict(output_kind="exec"),
        ):
            with self.assertRaises(ValueError):
                nsl.release_link([link | change], runtime, "base")

    @unittest.skipUnless(os.getenv("W35NSL_CACHE"), "set W35NSL_CACHE to fetch.sh output")
    def test_public_release_and_reviewers(self):
        cache = Path(os.environ["W35NSL_CACHE"])
        digest = nsl.stage(cache, self.out)
        recipes = self.out / "base-recipes.json"
        evidence = self.out / "evidence.json"
        data = json.loads(evidence.read_bytes())
        self.assertEqual(digest, "32cf4f40d172241a969c16697c1b974fb47f41cba42b3c066373f35c38c41ad6")
        nsl.verify(evidence, "d985aa571bad6745fe45a2ae0a317c5a2100339798ed33d7838f4a1f95aa69f8")
        nsl.verify(self.out / "references.json", data["references_sha256"])
        self.assertTrue(data["review_required"])
        self.assertEqual(data["packages"], {})
        self.assertEqual(data["provenance"]["pilot_matches"], 0)
        self.assertEqual(list(data["owners"]), [src.CPV])
        owner = data["owners"][src.CPV]
        self.assertFalse(owner["redistributable"])
        self.assertEqual(owner["restrict"], "")
        self.assertEqual(len(owner["upstream"]), 25)
        self.assertEqual(data["inputs"]["consumers"], 169)
        self.assertEqual(data["inputs"]["cases"], 4372)
        self.assertEqual(data["inputs"]["failed_links"], 313)
        self.assertEqual(
            data["inputs"]["counts"],
            {
                "/usr/lib64/libnsl.so": 4220,
                "//usr/lib64/libnsl.so": 52,
                "/lib64/libnsl.so": 6,
                "/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libnsl.so": 94,
            },
        )
        base, target = data["installed"], data["release_target"]
        self.assertEqual(base["library"]["sha256"], nsl.SHARED)
        self.assertNotEqual(target["library"]["sha256"], nsl.SHARED)
        self.assertEqual(data["excluded_so_1"]["cpv"], "sys-libs/glibc-2.43-r7")
        self.assertEqual(target["link"]["case_id"], "2feabffea7702626ef19cfc7")
        self.assertEqual(len(target["package_inputs"]), 16)
        self.assertEqual(len(data["source"]["installed_interfaces"]), 7)
        self.assertEqual(target["ebuild_sha256"], data["source"]["configuration"]["ebuild_sha256"])
        self.assertNotEqual(base["ebuild_sha256"], target["ebuild_sha256"])

        pool = review_metadata.pool(b"[]", [(digest, recipes)], {src.CPV})
        recipe = pool[src.CPV]
        self.assertEqual(recipe["ebuild_sha256"], base["ebuild_sha256"])
        self.assertEqual(recipe["flags"]["LICENSE"], owner["license"])
        row = src.one(cache / "src/sources.parquet")
        index = {(src.CPV, src.DIST): (row["file"], row["sha256"], row["size"])}
        review_metadata.archives(src.CPV, recipe["archives"], index, nsl.URL, None, [])

        # Exercise only the installed side. No selected records for this dummy target.
        dummy = "test/consumer-1"
        target_file = self.root / "target.json"
        target_file.write_text(json.dumps([dict(cpv=dummy, effective={})]))
        args = Namespace(
            recipes=target_file,
            base_recipes=recipes,
            evidence=evidence,
            captures=self.root,
            sources=self.out,
            public_part=None,
            out=self.root / "draft",
        )
        draft = review_notices.review(args)
        self.assertTrue(draft["issues"])
        self.assertTrue(all(s.startswith(dummy) for s in draft["issues"]), draft["issues"])
        self.assertFalse(draft["owners"][src.CPV]["redistributable"])
        package = (args.out / "notices/net-libs__libnsl-2.0.1.txt").read_bytes()
        self.assertEqual(package.count(b"Redistributions in binary form"), 4)
        for text in (
            b"Modified and extended by Thorsten Kukuk",
            b"Oracle America, Inc.",
            b"in version 2.1 as published",
            b"any later version",
            b"Contributed by",
            b"yp.x",
            b"yppasswd.x",
        ):
            self.assertIn(text, package)
        (self.out / owner["upstream"][0]["path"]).write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
            review_notices.review(args)


if __name__ == "__main__":
    unittest.main()
