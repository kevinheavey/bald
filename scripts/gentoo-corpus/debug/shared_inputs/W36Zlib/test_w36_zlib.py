"""Offline source controls and public recovery, path and reviewer integration."""

import hashlib
import json
import os
import tarfile
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

import bind36 as bind
import owner_zlib as z
import review_metadata
import review_notices
import zstandard
from owner_zlib import ZLIB, installed, sha, sources, validate
from test_bind36_zlib import draft_files, run_cli, write

CACHE = os.getenv("W36_ZLIB_CACHE")
RECIPE = "f93dac9b9cd20f09098b708a891a6655828dfe22e5229e911820a91ef59d5661"


class Controls(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_manifest_requires_size_and_all_digests(self):
        name, data = sources.ARCHIVE, b"pinned archive"
        (self.root / name).write_bytes(data)
        row = {
            "file": name,
            "size": len(data),
            "sha256": sha(data),
            "url": "https://distfiles.gentoo.org/distfiles/75/" + name,
        }
        recipe = {"archives": [row]}
        b2 = hashlib.blake2b(data).hexdigest()
        s512 = hashlib.sha512(data).hexdigest()
        line = f"DIST {name} {len(data)} BLAKE2B {b2} SHA512 {s512}"
        checked = sources.check_dist(line.encode(), self.root, recipe)
        self.assertEqual(checked["SHA512"], s512)
        for wrong in (
            line.replace(name, name + ".asc"),
            line.replace(b2, "0" * 128),
            line.replace(s512, "0" * 128),
            line + "\n" + line,
        ):
            with self.assertRaises((ValueError, KeyError)):
                sources.check_dist(wrong.encode(), self.root, recipe)
        with self.assertRaises(ValueError):
            sources.check_dist(
                line.encode(), self.root, {"archives": [dict(row, sha256="0" * 64)]}
            )
        with self.assertRaises(ValueError):
            sources.check_dist(
                line.replace(f" {len(data)} ", " 1 ").encode(),
                self.root,
                {"archives": [dict(row, size=1)]},
            )

    def test_source_member_aliases_rejected(self):
        path = self.root / sources.ARCHIVE
        for kind in ("duplicate", "link"):
            with tarfile.open(path, "w:xz") as archive:
                entry = tarfile.TarInfo("zlib-1.4/LICENSE")
                if kind == "link":
                    entry.type = tarfile.SYMTYPE
                    entry.linkname = "../other"
                else:
                    archive.addfile(entry)
                archive.addfile(entry)
            with self.assertRaisesRegex(ValueError, "invalid source"):
                sources.source_members(path)

    def test_pack_header_coordinates_size_and_sha(self):
        data = b"test"
        compressed = zstandard.compress(data)
        entry = tarfile.TarInfo(sha(data) + ".zst")
        entry.size = len(compressed)
        raw = entry.tobuf() + compressed.ljust(512, b"\0")
        obj = {
            "pack": "pack",
            "size": len(data),
            "stored_size": len(compressed),
            "offset": 1536,
            "sha256": sha(data),
        }
        self.assertEqual(installed.unpack(obj, {"pack": (1024, raw)}), data)
        for change in (
            {"size": 10},
            {"offset": 1535},
            {"stored_size": 1},
            {"sha256": "1" * 64},
        ):
            with self.assertRaises(ValueError):
                installed.unpack(dict(obj, **change), {"pack": (1024, raw)})
        for corrupted in (
            raw[:-1],
            raw[:-1] + b"x",
            raw[:512] + zstandard.compress(b"fail").ljust(512, b"\0"),
        ):
            with self.assertRaises(ValueError):
                installed.unpack(obj, {"pack": (1024, corrupted)})

    def test_empty_incomplete_or_wrong_pins(self):
        with self.assertRaisesRegex(ValueError, "index inventory"):
            z.debug_paths(self.root)
        with self.assertRaises(OSError):
            z.extract(self.root, self.root / "out")
        self.assertFalse((self.root / "out").exists())
        (self.root / "pool").mkdir()
        (self.root / "pool/SHA256SUMS").write_bytes(b"bad")
        with self.assertRaisesRegex(ValueError, "SHA256SUMS"):
            z.extract(self.root, self.root / "out")
        (self.root / "out").symlink_to(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "output must be new"):
            z.extract(self.root, self.root / "out")


@unittest.skipUnless(CACHE, "set W36_ZLIB_CACHE to the verified fetch.sh cache")
class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.root = Path(tmp.name).resolve()
        cls.stage = cls.root / "stage"
        cls.cache = Path(CACHE).resolve()
        cls.digest = z.extract(cls.cache, cls.stage)
        cls.report = bind.recovered(cls.stage)

    def test_valid_shards(self):
        for name, digest, expected in [
            ("pilot", z.terminal.MANIFEST, (2, 20)),
            ("pool", z.base.MANIFEST, (11, 1107)),
        ]:
            summary = validate.validate(
                self.cache / name,
                digest,
                self.cache / "src/sources.parquet",
                self.cache / "root/objects.parquet",
            )
            self.assertEqual((summary["cases"], summary["objects"]), expected)

    def test_exact_notice_and_recipe(self):
        self.assertEqual(self.digest, RECIPE)
        rows = review_metadata.pool(
            (self.cache / "pilot/base-recipes.json").read_bytes(),
            [(RECIPE, self.stage / "base-recipes.json")],
            {ZLIB},
        )
        self.assertEqual(rows[ZLIB], z.base.public(self.cache / "pool")[1][ZLIB])
        self.assertTrue(self.report["review_required"])
        self.assertFalse(self.report["packages"])
        self.assertEqual(set(self.report["owners"]), {ZLIB})
        self.assertFalse(self.report["pilot_inputs"])
        self.assertEqual(
            self.report["pool_input"]["case_id"], "f275264f23d9f8d32a7bafa6"
        )
        info = self.report["owners"][ZLIB]
        self.assertFalse(info["redistributable"])
        self.assertEqual(info["restrict"], "")
        self.assertEqual(len(info["upstream"]), 34)
        self.assertEqual(self.stage.stat().st_mode & 0o777, 0o700)
        for path in self.stage.rglob("*"):
            self.assertEqual(
                path.stat().st_mode & 0o777, 0o700 if path.is_dir() else 0o600
            )
        self.assertEqual(
            self.report["source"]["verification"]["fingerprint"], sources.FINGERPRINT
        )
        self.assertEqual(self.report["source"]["verification"]["date"], "2026-11-05")
        related = self.report["source"]["related_notices"]
        self.assertEqual(len(related), 5)
        self.assertTrue(all(item["excerpt"] for item in related))
        self.assertEqual(sum("doc/rfc" in item["member"] for item in related), 3)
        self.assertIn("Adrian Ratiu", str(self.report["source"]["patch_credits"]))
        self.assertIn("0x1400", str(self.report["source"]["install_rules"]["zlib.h"]))
        self.assertEqual(
            (self.stage / "upstream/zlib-1.4/LICENSE").read_bytes(),
            (self.cache / "pool/notices/zlib-1.4-LICENSE.txt").read_bytes(),
        )
        self.assertEqual(
            self.report["source"]["index_rows"],
            dict.fromkeys(("sources", "configurations", "variants"), 0),
        )
        self.assertEqual(
            self.report["source"]["patched_sha256"]["configure"],
            "1686088bf309b3a8aa8456044e3ffe43fc91b60d7e0cd22635e880dabf9e20f0",
        )

    def test_detached_signature_rejects_wrong_archive(self):
        cache = self.root / "bad-signature"
        (cache / "dist").mkdir(parents=True)
        (cache / "dist" / sources.ARCHIVE).write_bytes(b"wrong archive")
        (cache / "verify").symlink_to(self.cache / "verify")
        provenance = self.report["source"]["verification"]

        def manifest(row):
            return (
                f"DIST {row['file']} {row['size']} BLAKE2B {row['BLAKE2B']} "
                f"SHA512 {row['SHA512']}"
            ).encode()

        tree = {
            sources.KEY_MANIFEST: manifest(provenance["key"]),
            f"{sources.CP}/Manifest": manifest(provenance["signature"]),
        }
        with self.assertRaisesRegex(ValueError, "signature verification failed"):
            sources.signature(cache, tree, self.root)

    def test_runtime_identity_and_unresolved_roles(self):
        refs = self.report["reference"]
        base, release, debug = (
            refs["base"],
            refs["release_target"],
            refs["debug_target"],
        )
        self.assertIsNone(base["installed_restrict"])
        self.assertEqual(base["saved_restrict"], "")
        self.assertEqual(base["matching_snapshots"], 1163)
        self.assertEqual([c["line"] for c in base["claims"]], [6, 7, 8])
        self.assertEqual(base["library"]["size"], 108640)
        self.assertEqual(release["library"]["size"], 102528)
        self.assertEqual(
            release["link"]["output_build_id"], release["library"]["build_id"]
        )
        self.assertNotEqual(base["library"]["build_id"], release["library"]["build_id"])
        self.assertEqual(
            len(
                {
                    base["library"]["sha256"],
                    release["library"]["sha256"],
                    release["link"]["output_sha256"],
                    debug["link"]["output_sha256"],
                }
            ),
            4,
        )
        self.assertEqual(
            release["placement"],
            {"case_id": "371a9892228116f24ca9c6c8", "path": installed.LIB},
        )
        self.assertEqual(release["inputs"]["zlib.map"], debug["inputs"]["zlib.map"])
        self.assertEqual(
            release["build_uses"]["shared"]["matching_allocated_sections"], 30
        )
        self.assertEqual(len(base["documentation"]), 9)
        self.assertEqual(base["pkgconfig_sha256"], release["pkgconfig_sha256"])
        for build in (release, debug):
            uses = build["build_uses"]
            self.assertEqual(uses["shared"]["sha256"], build["link"]["output_sha256"])
            self.assertEqual(
                uses["shared"]["build_id"], build["link"]["output_build_id"]
            )
            self.assertEqual(len(uses["programs"]), 6)
            self.assertEqual(
                {k for k, v in uses["programs"].items() if v["input"] == "libz.so.1.4"},
                {"examplesh", "minigzipsh"},
            )
        self.assertEqual(len(debug["inputs"]), 16)
        self.assertEqual(len(debug["role_hints"]), 7)
        self.assertTrue(all(hint["role"] is None for hint in debug["role_hints"]))
        [hint] = [h for h in debug["role_hints"] if h["output"] == "libz.so.1.4"]
        self.assertEqual(
            (hint["recorded_role"], hint["suggested_role"]),
            ("build-internal", "shipped"),
        )

    def test_all_observed_aliases(self):
        base = self.report["reference"]["base"]
        refs = self.report["references"]
        self.assertEqual(refs["release"]["inputs"], 22385)
        self.assertEqual(refs["debug"]["cases"], 2771)
        self.assertEqual(refs["debug"]["inputs"], 2773)
        self.assertEqual(refs["debug"]["id_mismatches"], 1281)
        debug = {}
        with (self.stage / "references.jsonl").open() as stream:
            for line in stream:
                entry = json.loads(line)
                if entry["part"] != ".":
                    debug[entry["case_id"]] = entry["recomputed_case_id"]
        self.assertEqual(sum(k == v for k, v in debug.items()), 1490)
        self.assertEqual(debug["f275264f23d9f8d32a7bafa6"], "4710f92dcd629d2c7f587170")
        aliases = {a["path"]: a for a in self.report["aliases"]}
        self.assertEqual(len(aliases), 15)
        self.assertEqual(sum(bool(a["issues"]) for a in aliases.values()), 2)
        for path, alias in aliases.items():
            lib = base["library"]
            item = {
                "path": path,
                "sha256": lib["sha256"],
                "size": lib["size"],
                "real": lib["path"],
                "symlinks": alias["symlinks"],
            }
            raw = {"inputs": [item], "cwd": "/"}
            case = {"input_owners": {path: ZLIB}, "evidence": {path: {}}}
            [row] = bind.uses(
                "example/package-1", raw, case, {lib["path"]: ZLIB}, base, aliases
            )
            self.assertEqual(bool(row["issues"]), "/15/" in path, path)
            if alias["debug_count"]:
                self.assertFalse(row["issues"])

    def test_public_reconstruction_through_both_reviewers(self):
        # Construct fresh, temporary records. Public rows are not raw capture JSON.
        work = self.root / "join"
        work.mkdir()
        base = self.report["reference"]["base"]
        lib = base["library"]
        targets = []
        for part in ("pilot", "pool"):
            folder = self.cache / part
            recipes = validate.index(
                validate.parse((folder / "recipes.json").read_bytes())
            )
            for row in validate.table(folder, "invocations"):
                if (
                    part == "pool"
                    and row["case_id"] != self.report["pool_input"]["case_id"]
                ):
                    continue
                cpv = row["cpv"]
                targets.append(cpv)
                dest = work / cpv.replace("/", "__")
                links = dest / "records/links-bfd"
                links.mkdir(parents=True)
                (dest / "status").write_text("0\n")
                write(dest / "effective.json", recipes[cpv]["effective"])
                rec = {
                    k: row[k]
                    for k in (
                        "args",
                        "argv0",
                        "cwd",
                        "output",
                        "output_kind",
                        "output_sha256",
                        "output_size",
                        "flavor",
                        "exit",
                    )
                }
                rec.update(
                    inputs=[],
                    response_files=[],
                    depfile=True,
                    env=json.loads(row["env"]),
                )
                paths = {}
                for i in row["inputs"]:
                    item = {k: i[k] for k in ("path", "sha256", "size")}
                    item["symlinks"] = json.loads(i["symlinks"])
                    if i["real_path"]:
                        item["real"] = i["real_path"]
                    rec["response_files" if i["response_file"] else "inputs"].append(
                        item
                    )
                    if i["owner"] == ZLIB:
                        paths.update({i["path"]: ZLIB, i["real_path"]: ZLIB})
                write(links / "link.json", rec)
                metadata = {
                    "target": cpv,
                    "input_owners": paths,
                    "packages": [dict(base["flags"], cpv=ZLIB)],
                }
                write(dest / "records/installed.json", metadata)
        with tarfile.open(self.cache / "pool" / z.PACK) as pack:
            digest = lib["sha256"]
            blob = work / "shared" / digest[:2] / (digest + ".zst")
            blob.parent.mkdir(parents=True)
            blob.write_bytes(pack.extractfile(blob.name).read())
        # Compute the original intersection across all consumers, as in review_owners.main.
        scan, _ = bind.review_owners.scan(work, targets)
        hashes = {
            d
            for pkg in scan["packages"].values()
            for case in pkg["candidates"].values()
            for d in case["inputs"].values()
        }
        matches = bind.review_owners.release_matches(
            self.cache / "root/objects.parquet", hashes
        )
        self.assertIn(digest, matches)
        draft = draft_files(work, targets, matches)
        # Published case IDs cannot stand in for the candidate's actual ID.
        sibling = self.report["pool_input"]
        [candidate] = draft["packages"][sibling["cpv"]]["candidates"].values()
        self.assertEqual(candidate["case_id"], sibling["recomputed_case_id"])
        self.assertNotEqual(candidate["case_id"], sibling["case_id"])
        csv = work / "candidates.csv"
        original = csv.read_bytes()
        csv.write_bytes(
            original.replace(candidate["case_id"].encode(), sibling["case_id"].encode())
        )
        with self.assertRaisesRegex(ValueError, "invalid candidate"):
            bind.bind(work, work / "draft.json", csv, self.stage)
        csv.write_bytes(original)
        out = work / "missing.json"
        self.assertEqual(run_cli(work, self.stage, out, "--store", work / "shared"), 1)
        incomplete = validate.parse(out.read_bytes())
        self.assertNotIn("restrict", incomplete["owners"][ZLIB])
        [use] = incomplete["uses"][ZLIB]
        self.assertTrue(use["store_checked"])
        self.assertEqual(use["target"], "media-libs/leptonica-1.87.0")

        # Explicit empty RESTRICT is a synthetic control, never a private inference.
        cpv = use["target"]
        metadata_path = work / cpv.replace("/", "__") / "records/installed.json"
        metadata = validate.parse(metadata_path.read_bytes())
        metadata["packages"][0]["RESTRICT"] = ""
        write(metadata_path, metadata)
        draft_files(work, targets, matches)
        out = work / "complete.json"
        self.assertEqual(run_cli(work, self.stage, out, "--store", work / "shared"), 0)
        report = validate.parse(out.read_bytes())
        self.assertTrue(report["snapshot_checked"])
        self.assertEqual(len(report["uses"][ZLIB]), 1)
        # Exercise the notice reader with no decisions. The target remains uncovered.
        write(work / "evidence.json", {"packages": {}, "owners": report["owners"]})
        pool = validate.index(
            validate.parse((self.cache / "pool/recipes.json").read_bytes())
        )
        write(work / "recipes.json", [pool[cpv]])
        result = review_notices.review(
            SimpleNamespace(
                recipes=work / "recipes.json",
                base_recipes=self.stage / "base-recipes.json",
                evidence=work / "evidence.json",
                captures=work,
                sources=self.stage,
                public_part=None,
                out=work / "notices",
            )
        )
        self.assertIn(f"{cpv}: no selected records", result["issues"])
        self.assertIn(cpv, result["uncovered"])
        self.assertNotIn(ZLIB, result["uncovered"])
        self.assertFalse(result["owners"][ZLIB]["redistributable"])
        text = (work / "notices/notices/sys-libs__zlib-1.4.txt").read_text()
        for credit in (
            sources.CREDIT,
            "Cosmin Truta",
            "John Reiser",
            "Haruhiko Okumura",
        ):
            self.assertIn(credit, text)


if __name__ == "__main__":
    unittest.main()
