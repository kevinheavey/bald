"""Offline libmnl source, installed image, notice and private binding checks."""

import io
import os
import sys
import tarfile
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from types import SimpleNamespace

import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import bind36
import case_duplicates
import check_upstream
import extract_mnl as extract
import mnl_installed as installed
import mnl_sources as source
import review_metadata
import review_notices
from mnl_sources import CPV, DIST, PF, parse, sha
from test_bind36_mnl import TARGET, Batch, write

CACHE = os.environ.get("W36MNL_CACHE")
INDEX = os.environ.get("W36MNL_INDEX")
UPSTREAM = os.environ.get("W36MNL_UPSTREAM")


class Controls(unittest.TestCase):
    def test_changed_manifest_or_cache(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            data = b"original"
            write(root / "file", data)
            manifest = f"{sha(data)}  file\n".encode()
            write(root / "SHA256SUMS", manifest)
            self.assertEqual(
                source.checked_files(root, sha(manifest), ["file"]), {"file": sha(data)}
            )
            for path in ("file", "SHA256SUMS"):
                old = (root / path).read_bytes()
                write(root / path, old + b"x")
                with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                    source.checked_files(root, sha(manifest), ["file"])
                write(root / path, old)
            write(root / "SHA256SUMS", manifest * 2)
            with self.assertRaisesRegex(ValueError, "duplicate key"):
                source.checked_files(root, sha(manifest * 2), ["file"])

    def test_range_member(self):
        original = b"sample bytes"
        data = zstandard.compress(original)
        stream = io.BytesIO()
        with tarfile.open(fileobj=stream, mode="w") as pack:
            entry = tarfile.TarInfo(sha(original) + ".zst")
            entry.size = len(data)
            pack.addfile(entry, io.BytesIO(data))
        stream.seek(0)
        row = {
            "sha256": sha(original),
            "offset": 1536,
            "size": len(original),
            "stored_size": len(data),
        }
        with tarfile.open(fileobj=stream, mode="r:") as pack:
            entry = pack.next()
            self.assertEqual(installed.member(pack, entry, row, 1024), original)
            for mismatch in (
                {"sha256": "f" * 64},
                {"offset": 512},
                {"size": 99},
                {"stored_size": 0},
            ):
                with self.assertRaises(ValueError):
                    installed.member(pack, entry, row | mismatch, 1024)

    def test_saved_restrictions(self):
        uri = f"https://www.netfilter.org/projects/libmnl/files/{DIST}"
        lines = [
            f"declare SRC_URI=$'{uri}\\n\\tverify-sig? ( {uri}.sig )'",
            f'declare -x A="{DIST}"',
        ]
        fields = {"A": DIST, "RESTRICT": ""}
        restrict = 'declare RESTRICT=""'
        installed.declarations("\n".join([*lines, restrict]).encode(), fields)
        for extra in (
            [],
            [restrict, restrict],
            ['declare RESTRICT="mirror"'],
            ['declare RESTRICT="$(echo)"'],
        ):
            with self.assertRaisesRegex(ValueError, "saved RESTRICT"):
                installed.declarations("\n".join([*lines, *extra]).encode(), fields)

    @unittest.skipUnless(INDEX, "set W36MNL_INDEX to the complete pinned invocation index tree")
    def test_all_debug_indexes(self):
        root = Path(INDEX)
        _, *paths = case_duplicates.pinned(root)
        self.assertEqual(len(paths), 399)
        uses = [
            (p.relative_to(root).as_posix(), r["case_id"])
            for p in paths
            for r in extract.occurrences(p)
        ]
        self.assertEqual(uses, [(source.G20 + "/invocations.parquet", "f2ce8fe8936151e7d9c7a525")])


@unittest.skipUnless(CACHE, "set W36MNL_CACHE to the fetch.sh output")
class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name).resolve()
        cls.work = cls.root / "review"
        cls.cache = Path(CACHE)
        cls.hashes = extract.extract(cls.cache, cls.work)
        cls.report = parse((cls.work / "mapping.json").read_bytes())
        cls.evidence = parse((cls.work / "evidence.json").read_bytes())

    def test_pinned_outputs_and_metadata(self):
        self.assertEqual(self.hashes["evidence.json"], bind36.EVIDENCE)
        self.assertEqual(
            self.hashes["base-recipes.json"],
            "0b6b56af9e11bc0e6329c2cce10e469fade642f905a3404b7d9c645dc2497319",
        )
        self.assertEqual(self.evidence["packages"], {})
        self.assertTrue(self.evidence["review_required"])
        self.assertEqual(list(self.evidence["owners"]), [CPV])
        self.assertIs(self.evidence["owners"][CPV]["redistributable"], False)
        with self.assertRaisesRegex(ValueError, "fresh"):
            extract.extract(self.cache, self.work)
        recipes = review_metadata.pool(
            b"[]", [(self.hashes["base-recipes.json"], self.work / "base-recipes.json")], {CPV}
        )
        src = self.report["sources"]["archive"]
        errors = []
        review_metadata.archives(
            CPV,
            recipes[CPV]["archives"],
            {(CPV, DIST): (src["file"], src["sha256"], src["size"])},
            source.base_evidence.URL,
            None,
            errors,
        )
        self.assertEqual(errors, [])
        self.assertEqual(
            recipes[CPV]["ebuild_sha256"], self.report["installed"]["base"]["ebuild_sha256"]
        )
        self.assertNotEqual(
            recipes[CPV]["ebuild_sha256"], self.report["installed"]["target"]["ebuild_sha256"]
        )
        self.assertNotIn("RESTRICT", recipes[CPV]["flags"])

    def test_archive_and_credits(self):
        fields = self.report["notices"]
        owner = self.evidence["owners"][CPV]
        self.assertEqual((owner["license"], owner["restrict"]), ("LGPL-2.1", ""))
        self.assertEqual((len(owner["upstream"]), len(fields["examples_only"])), (4, 2))
        self.assertEqual(len(fields["selections"]), 25)
        refs = {
            item["sha256"]: (self.work / item["path"]).read_bytes()
            for item in owner["upstream"] + fields["examples_only"]
        }
        with tarfile.open(self.cache / "src/distfiles/30" / DIST) as tar:
            for name, info in fields["selections"].items():
                raw = tar.extractfile(name).read()
                self.assertEqual(sha(raw), info["sha256"])
                for span, digest in info["excerpts"].items():
                    excerpt = raw
                    if span != "all":
                        start, end = map(int, span.split("-"))
                        excerpt = b"".join(raw.splitlines(keepends=True)[start - 1 : end])
                    self.assertEqual(refs[digest], excerpt)
            self.assertEqual(
                refs[owner["upstream"][-1]["sha256"]], tar.extractfile(PF + "/README").read()
            )
        self.assertEqual(sum(b"Pablo Neira Ayuso" in ref for ref in refs.values()), 3)
        self.assertEqual(sum(b"public domain" in ref for ref in refs.values()), 2)

    def test_dependency_retained(self):
        debug = self.report["debug"]
        outputs = self.report["consumer_outputs"]
        self.assertEqual(outputs["without_runtime_row"], ["sci-libs/rocBLAS-10.1.0"])
        self.assertEqual(len(outputs["packages"]), 20)
        binaries = outputs["binaries"]
        self.assertEqual(len(binaries), 40)
        for b in binaries.values():
            self.assertEqual(b["direct"], installed.SONAME in b["needed"])
            self.assertEqual(b["direct"], bool(b["imports"]))
        self.assertEqual(
            [b["path"] for b in binaries.values() if not b["direct"]], ["/usr/sbin/ipset"]
        )
        self.assertEqual(
            Counter(v for b in binaries.values() for v in b["imports"].values()),
            {"LIBMNL_1.0": 721, "LIBMNL_1.1": 2},
        )
        binary = binaries[debug["same_output_release"]["case_id"]]
        self.assertEqual(binary["path"], debug["release_installed"]["path"])
        self.assertEqual(binary["build_ids"], [debug["same_output_release"]["output_build_id"]])
        self.assertIn(installed.SONAME, binary["needed"])
        self.assertEqual(len(binary["imports"]), 35)
        for name, version in binary["imports"].items():
            self.assertEqual(version, "LIBMNL_1.0")
            self.assertEqual(version, self.report["release"]["functions"][name]["version"])

    def test_consumer_consistency(self):
        case = self.report["debug"]["same_output_release"]
        outputs = self.report["consumer_outputs"]
        binary = outputs["binaries"][case["case_id"]]
        path = binary["path"]
        obj = outputs["packages"][binary["gpkg_sha256"]]
        with tarfile.open(self.cache / "data/consumers/00183-162190336.range") as pack:
            data = installed.member(pack, pack.next(), obj, 162189824)
        pf = case["cpv"].split("/")[1]
        # Alter a hash in the Manifest without touching the nested payload.
        damaged = data.replace(b"SHA512 ", b"SHA256 ", 1)
        with self.assertRaisesRegex(ValueError, "Manifest mismatch"):
            installed.gpkg(damaged, pf, {path})
        raw, image = installed.gpkg(data, pf, {path})
        exports = self.report["release"]["functions"]
        bad = {**raw, "NEEDED.ELF.2": raw["NEEDED.ELF.2"].replace(b"libmnl.so.0,", b"")}
        with self.assertRaisesRegex(ValueError, "consumer metadata"):
            installed.consumer_binary(bad, image[path], case, path, exports)
        with self.assertRaisesRegex(ValueError, "consumer metadata"):
            installed.consumer_binary(
                raw, image[path], dict(case, output_build_id=None), path, exports
            )
        name = next(iter(binary["imports"]))
        with self.assertRaisesRegex(ValueError, "import mismatch"):
            installed.consumer_binary(
                raw, image[path], case, path, {**exports, name: {"version": "wrong"}}
            )

    def test_installed_role(self):
        m = self.report
        self.assertEqual(m["debug"]["pilot_inputs"], [])
        self.assertIsNone(m["debug"]["decision"])
        self.assertEqual(m["debug"]["case"]["role"], "build-internal")
        self.assertEqual(m["debug"]["same_output_release"]["role"], "shipped")
        self.assertEqual(m["debug"]["release_installed"]["path"], "/usr/sbin/ethtool")
        self.assertEqual(
            m["shared"]["paths"],
            {
                installed.LINKS[0]: 122,
                installed.LINKS[1]: 1,
                "/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libmnl.so": 3,
            },
        )
        self.assertEqual(len(m["shared"]["cases"]), 126)
        self.assertEqual(
            m["shared"]["roles"],
            {"configure-probe": 1, "test": 37, "shipped": 40, "build-internal": 48},
        )
        self.assertEqual(m["shared"]["exits"], {"0": 124, "1": 2})
        functions = m["release"]["functions"]
        self.assertEqual(
            Counter(x["version"] for x in functions.values()),
            {"LIBMNL_1.0": 65, "LIBMNL_1.1": 1, "LIBMNL_1.2": 2},
        )
        self.assertEqual(
            {x["unit"] for x in functions.values()}, {f"src/{u}.c" for u in source.UNITS}
        )
        self.assertEqual(m["installed"]["base"]["library"]["sha256"], installed.SHARED)
        self.assertEqual(
            m["installed"]["target"]["library"]["build_ids"],
            [m["release"]["link"]["output_build_id"]],
        )
        self.assertNotEqual(m["installed"]["target"]["library"]["sha256"], installed.SHARED)

    @unittest.skipUnless(UPSTREAM, "set W36MNL_UPSTREAM to the check_upstream.py cache")
    def test_upstream_checks(self):
        report = check_upstream.check(self.work, Path(UPSTREAM), False)
        self.assertEqual(report["signature"]["status"], ["VALIDSIG", "EXPKEYSIG"])
        self.assertEqual(
            report["removed_guard_prefixes"],
            {
                PF + "/include/linux/netlink.h": 3,
                PF + "/include/linux/socket.h": 3,
                PF + "/include/linux/netfilter/nfnetlink_conntrack.h": 0,
            },
        )

    def test_reviewers_and_binding(self):
        # Synthetic consumer using genuine aliases, build fields, release index and store bytes.
        x = Batch(self.root, self.work)
        with tarfile.open(self.cache / "data/shared.range") as pack:
            write(x.object, pack.extractfile(installed.SHARED + ".zst").read())
        draft = x.prepare(release=self.cache / "objects.parquet")
        self.assertEqual(x.cli(), 0)
        result = parse(x.out.read_bytes())
        self.assertEqual(len(result["uses"][CPV]), 3)
        self.assertTrue(all(row["store_checked"] for row in result["uses"][CPV]))
        # Supply the notice reviewer's test-only lookup. The consumer deliberately lacks notices.
        case = draft["packages"][TARGET]["candidates"][x.digest]
        lookup = {TARGET: {"approved": {x.digest: {"input_owners": case["input_owners"]}}}}
        args = SimpleNamespace(
            recipes=write(self.root / "recipes.json", [{"cpv": TARGET, "effective": x.flags}]),
            base_recipes=self.work / "base-recipes.json",
            evidence=write(
                self.root / "merged.json", {"packages": lookup, "owners": result["owners"]}
            ),
            public_part=None,
            captures=x.captures,
            sources=self.work,
            out=self.root / "notices",
        )
        reviewed = review_notices.review(args)
        self.assertEqual(list(reviewed["uncovered"]), [TARGET])
        self.assertTrue(reviewed["review_required"])
        self.assertFalse(reviewed["owners"][CPV]["redistributable"])
        self.assertEqual(len(reviewed["owners"][CPV]["notices"]), 2)
        combined = (args.out / "notices/net-libs__libmnl-1.0.5.txt").read_bytes()
        self.assertIn(b"2008-2010 by Pablo", combined)
        self.assertIn(b"2008-2012 by Pablo", combined)
        self.assertNotIn(b"This example is placed", combined)


if __name__ == "__main__":
    unittest.main()
