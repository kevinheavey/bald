"""W36Bg source, package, installed role and optional pinned integration tests."""

from collections import Counter
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import unittest

import duckdb
import zstandard

HERE = Path(__file__).resolve().parent
DEBUG = HERE.parents[1]
sys.path.insert(0, str(DEBUG))
import inventory
import review_owners
from review_owners import sha
from shared_inputs.Flex.recover_flex import MANIFESTS, ROOT, SOURCE
from shared_inputs.W36Bg import bg_installed, bg_release, bind36, extract
from shared_inputs.W36Bg.bg_installed import CLI, DEP, LIB, REAL, STATIC, archive, gpkg, pack_object
from shared_inputs.W36Bg.bg_sources import ARCHIVE, CPV, EBUILD, SELECTION, patched
from shared_inputs.W36Bg.test_bind36_bg import Capture, SO, TARGET, read, select, store_file, write

CACHE = os.environ.get("W36BG_CACHE")
INDEXES = os.environ.get("W36BG_INDEXES")


def tar(entries):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w") as writer:
        for name, data in entries:
            info = tarfile.TarInfo(name)
            if isinstance(data, str):
                info.type = tarfile.SYMTYPE
                info.linkname = data
                writer.addfile(info)
            else:
                info.size = len(data)
                writer.addfile(info, io.BytesIO(data))
    return buf.getvalue()


class Offline(unittest.TestCase):
    def test_index_header_payload_and_frames(self):
        raw = b"test member"
        digest = sha(raw)
        frame = zstandard.compress(raw)
        row = dict(offset=512, stored_size=len(frame), size=len(raw), sha256=digest)
        data = tar([(digest + ".zst", frame)])
        self.assertEqual(pack_object(data, row), raw)
        for change in [dict(sha256="0" * 64), dict(offset=511), dict(offset=513),
                       dict(size=len(raw) + 1), dict(stored_size=len(frame) - 1)]:
            with self.subTest(change=change), self.assertRaises((ValueError, tarfile.TarError)):
                pack_object(data, row | change)
        for body in (zstandard.compress(b"test Member"), frame[:-1], frame + frame):
            blob = tar([(digest + ".zst", body)])
            with self.assertRaises(ValueError):
                pack_object(blob, dict(row, stored_size=len(body)))

    def test_tar_path_collision_and_wrong_member_type(self):
        for entries in [[("image/../oops", b"")], [("image/x", b"1"), ("image/x", b"2")],
                        [("image//x", b"")], [("other/y", b"")]]:
            with self.assertRaises(ValueError):
                archive(tar(entries), "image")
        with self.assertRaises(ValueError):
            archive(tar([("metadata/PF", "/file")]), "metadata")
        _, links = archive(tar([("image/lib.so", "../lib.so.2")]), "image")
        self.assertEqual(links, {"lib.so": "../lib.so.2"})

    def test_gpkg_manifest_is_checked_before_decompression(self):
        prefix = CPV.split("/")[1] + "/"
        data = {k: b"" for k in ("gpkg-1", "metadata.tar.zst", "image.tar.zst")}
        data["Manifest"] = b"DATA gpkg-1 0 SHA512 wrong BLAKE2B wrong\n"
        with self.assertRaisesRegex(ValueError, "Manifest"):
            gpkg(tar([(prefix + k, v) for k, v in data.items()]), CPV)

    def test_patch_must_apply(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "archive.tar"
            path.write_bytes(tar([("bglibs-2.04/main.c", b"old\n")]))
            diff = b"--- a/main.c\n+++ b/main.c\n@@ -1 +1 @@\n-old\n+new\n"
            self.assertEqual(patched(path, {"patch": diff}), {"main.c": b"new\n"})
            with self.assertRaisesRegex(ValueError, "cannot apply"):
                patched(path, {"patch": diff.replace(b"old", b"absent")})

    def test_no_partial_stage_or_unrequested_download(self):
        with tempfile.TemporaryDirectory() as tmp:
            cache, out = Path(tmp) / "cache", Path(tmp) / "stage"
            with self.assertRaisesRegex(ValueError, "requires --fetch"):
                extract.build(cache, out, cross_check=True)
            with self.assertRaises(FileNotFoundError):
                extract.build(cache, out)
            (cache / MANIFESTS[ROOT]).write_bytes(b"wrong")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                extract.build(cache, out)
            self.assertFalse(out.exists())
            out.mkdir()
            with self.assertRaisesRegex(ValueError, "new output"):
                extract.build(cache, out)

    def test_public_alias_mismatch(self):
        aliases = bg_release.aliases({CLI: b"a", REAL: b"b"}, {LIB: b"b", STATIC: b"a"})
        item = dict(aliases[SO], symlinks=json.dumps(aliases[SO]["symlinks"]))
        row = dict(case_id="x", inputs=[item])
        self.assertEqual(bg_release.uses(row, aliases), [dict(index=0, path=SO)])
        for fields in [dict(owner="other"), dict(symlinks="[]"), dict(real_path=SO),
                       dict(response_file=True), dict(path=REAL), dict(sha256=STATIC)]:
            with self.assertRaisesRegex(ValueError, "alias"):
                bg_release.uses(dict(row, inputs=[item | fields]), aliases)


@unittest.skipUnless(CACHE, "set W36BG_CACHE to the extracted public cache")
class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name).resolve()
        cls.cache = Path(CACHE)
        cls.work = cls.root / "review"
        cls.digest = extract.build(cls.cache, cls.work)
        cls.report, cls.ref, cls.consumers = bind36.recovered(cls.work)
        cls.source = read(cls.work / "sources.json")
        cls.installed = read(cls.work / "installed.json")
        cls.roles = read(cls.work / "roles.json")
        cls.objects = read(cls.work / "objects.json")

    def blob(self, digest):
        obj = self.objects["release"][digest]
        pack = obj["pack"]
        span = self.objects["ranges"][pack]
        start = span["offset"]
        data = (self.cache / f"{Path(pack).stem}-{start}-{start + span['size']}").read_bytes()
        return pack_object(data, obj, start)

    def test_pinned_reports_and_provenance(self):
        self.assertEqual(self.digest, bind36.EVIDENCE)
        self.assertTrue(self.report["review_required"])
        self.assertFalse(self.report["redistributable"] or self.report["packages"])
        self.assertEqual(list(self.report["owners"]), [CPV])
        self.assertEqual(self.work.stat().st_mode & 0o777, 0o700)
        checked = self.report["provenance"]["verified_files"]
        for key, value in (MANIFESTS | bg_release.PARTS).items():
            self.assertEqual(checked[key]["SHA256SUMS"], value)
        self.assertEqual(checked[SOURCE][ARCHIVE],
                         "e4ae34a4c43f72ff0c5f100b3ac432460e7d736a7f0708d5e429c97dd5c52474")
        self.assertEqual(checked[SOURCE][EBUILD],
                         "8aee1b5e7d31032ecc62397e35bc23a5911193a0fb8c8fa1ade1a637cdfecd93")
        self.assertEqual(len(self.source["patched_sha256"]), 28)
        self.assertEqual(len(self.source["prepared_sha256"]), 3)

    def test_notice_coverage_and_conflicting_terms(self):
        owner = self.report["owners"][CPV]
        self.assertEqual(owner["license"], "LGPL-2.1+")
        self.assertFalse(owner["redistributable"])
        self.assertEqual(set(owner["texts"]), {"LGPL-2.1", "LGPL-2", "GPL-2"})
        self.assertEqual(len(owner["upstream"]), 187)
        members = self.source["members"]
        self.assertEqual(sha(json.dumps(members, sort_keys=True).encode()), SELECTION["inventory"])
        self.assertEqual(len(members), 473)
        code = [m for n, m in members.items() if n.endswith((".c", ".h"))]
        self.assertEqual((len(code), sum(bool(m["ranges"]) for m in code)), (464, 151))
        notices = self.work / "sources/W36Bg"
        for name, member in members.items():
            for first, last, digest in member["ranges"]:
                path = notices / f"{name.replace('/', '__')}.{first}-{last}.txt"
                self.assertEqual(sha(path.read_bytes()), digest)
        self.assertNotEqual(members["COPYING"]["sha256"], owner["texts"]["LGPL-2.1"]["sha256"])
        self.assertIn(b"Lesser General Public License", (notices / "README.0-1395.txt").read_bytes())
        surfrand = (notices / "crypto__surfrand.c.0-833.txt").read_bytes()
        self.assertIn(b"GNU General Public License", surfrand)
        self.assertIn(b"any later version", surfrand)
        self.assertIn("surfrand.c", str(owner["exceptions"]))
        self.assertIn(b"Nishimura", (notices / "misc__random.c.0-2606.txt").read_bytes())

    def test_two_installed_builds_and_retry_coordinates(self):
        dep, target = self.installed["dependency"], self.installed["target"]
        self.assertEqual(dep["gpkg_sha256"], DEP)
        self.assertEqual(target["gpkg_sha256"],
                         "dfe61df5b745fc90bbe56e2896a4ee6670e6d98c3d60ec5157d125275af8b254")
        self.assertEqual(dep["elfs"][REAL]["sha256"], LIB)
        self.assertEqual(dep["archives"][CLI]["sha256"], STATIC)
        self.assertNotEqual(target["elfs"][REAL]["sha256"], LIB)
        self.assertNotEqual(target["archives"][CLI]["sha256"], STATIC)
        self.assertEqual(target["claims"], 229)
        self.assertEqual(dep["headers"], target["headers"])
        self.assertEqual(len(dep["generated_headers"]["sysdeps"]), 35)
        self.assertEqual(sum(len(v["members"]) for v in dep["archives"].values()), 366)
        self.assertEqual(dep["elfs"][REAL]["needed"], ["libc.so.6"])
        self.assertNotIn("RESTRICT", dep["flags"])
        self.assertEqual(dep["saved_restrict"], "")
        obj = self.objects["release"][DEP]
        retry = read(DEBUG / "retries/Systems/inputs.json")["objects"][CPV]
        self.assertEqual(retry, dict(sha256=DEP, size=obj["stored_size"], offset=obj["offset"],
                                    pack=obj["pack"], md5=dep["flags"]["BINPKGMD5"],
                                    use=dep["flags"]["USE"]))
        meta, _, _ = gpkg(self.blob(DEP), CPV, "-1")
        for key, value in [("BUILD_ID", b"2"), ("RESTRICT", b""), ("LICENSE", b"GPL-2"),
                           ("bglibs-2.04-r5.ebuild", b"bad")]:
            with self.assertRaises(ValueError):
                bg_installed.metadata(meta | {key: value}, self.source, extract.TREE, True)

    def test_role_evidence_does_not_make_decisions(self):
        self.assertEqual(len(self.objects["release"]), 380)
        self.assertEqual(len(self.objects["debug"]), 387)
        self.assertEqual(len(self.objects["units"]), 385)
        units = list(self.objects["units"].values())
        self.assertEqual(sum(not u["member_sha256"] for u in units), 6)
        self.assertEqual(sum(u["member_sha256"] != u.get("prepared_sha256") for u in units), 7)
        installed = [r for case in self.roles["target"].values()
                     for r in case["release"] if r["installed_path"]]
        self.assertEqual({r["installed_path"] for r in installed},
                         {REAL, "/usr/bin/crc-gentab", "/usr/bin/bg-installer"})
        self.assertEqual(len(self.roles["target"]), 7)
        self.assertEqual(len(self.roles["target"]["bg-installer"]["archives"]["uses"]), 3)
        self.assertEqual(len(self.roles["debug_consumers"]), 6)
        self.assertTrue(all(r["case_id_matches"] for r in self.roles["target"].values()))
        self.assertFalse(any(r["case_id_matches"] for r in self.roles["debug_consumers"]))
        hint = self.roles["target"]["bg-installer"]["release_hint"]
        self.assertIsNone(hint["suggested_role"])
        self.assertEqual(hint["reason"], "conflicting-release-roles")
        self.assertEqual(Counter(r["role"] for r in hint["exact"]), {"shipped": 2, "build-internal": 2})
        for row in [*self.roles["target"].values(), *self.roles["debug_consumers"]]:
            self.assertIsNone(row["decision"])
            self.assertEqual(row["role"], "build-internal")
        self.assertEqual(len(self.consumers), 18)
        self.assertEqual(sum("installed_path" in r for r in self.consumers.values()), 17)
        uses = Counter(i["path"] for r in self.consumers.values() for i in r["uses"])
        self.assertEqual(uses, {SO: 7, CLI: 2, "/usr/lib64/libbg.so": 11})
        self.assertFalse(any(self.objects["release"][d]["shared"] for d in (LIB, STATIC)))

    def test_restored_public_bcron_ids_fail_closed(self):
        # fetch-case needs the actual part layout. Use only the local verified
        # cache. Supply the missing output fields from the same invocation row.
        part, restored = self.root / "part", self.root / "restored"
        hashes = self.report["provenance"]["verified_files"][bg_release.BCRON]
        for name in ("invocations.parquet", "objects.parquet", "root-symlinks.json",
                     "SHA256SUMS", "data/pack-00000.tar"):
            path = part / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.symlink_to((self.cache / hashes[name]).resolve(strict=True))
        rows = {row["case_id"]: row for row in self.roles["debug_consumers"]}
        subprocess.run([sys.executable, "-B", DEBUG.parent / "fetch-case.py",
                        "--base", part, "--out", restored, *rows], check=True, capture_output=True)
        # This metadata is a projection for the test. Original installed.json
        # and raw capture bytes cannot be reconstructed from public records.
        captures = self.root / "projected"
        cap = Capture(captures, self.report, self.ref["flags"])
        (cap.links / "case.json").unlink()
        effective = read(self.cache / hashes["effective.json"])[TARGET]["effective"]
        write(cap.folder / "effective.json", effective)
        for cid, row in rows.items():
            name = cid + ".json"
            rec = read(restored / "cases" / name)
            write(cap.links / name, dict(rec, output_size=row["output_size"],
                                         output_kind=row["output_kind"]))
        draft, inv = review_owners.scan(captures, [TARGET])
        package = draft["packages"][TARGET]
        self.assertFalse(package["excluded"])
        self.assertEqual(len(package["candidates"]), 6)
        for digest, case in package["candidates"].items():
            row = rows[Path(case["record"]).stem]
            self.assertEqual(case["case_id"], row["restored_case_id"])
            identity = case["case_id"], case["record"], case["output"]
            with self.assertRaisesRegex(ValueError, "case ID mismatch"):
                bind36.selected_record(TARGET, package, cap.links, digest, identity)
        draft["release_matches"] = sorted([LIB, STATIC])
        draft["snapshot"] = sha(json.dumps([draft, inv], sort_keys=True).encode())
        path, csv = self.root / "projection.json", self.root / "projection.csv"
        write(path, draft)
        select(draft, csv, [TARGET])
        with self.assertRaisesRegex(ValueError, "case ID mismatch"):
            bind36.bind(captures, path, csv, self.work, restored / "store")

    def test_real_objects_and_draft_cli_with_synthetic_capture(self):
        captures = self.root / "synthetic"
        cap = Capture(captures, self.report, self.ref["flags"])
        for digest in (LIB, STATIC):
            store_file(cap.folder / "store", self.blob(digest))
        draft = self.root / "draft.json"
        index = self.report["provenance"]["verified_files"][ROOT]["objects.parquet"]
        subprocess.run([sys.executable, "-B", DEBUG / "review_owners.py", "--captures", captures,
                        "--cpv", TARGET, "--release-objects", self.cache / index,
                        "--out", draft], check=True)
        csv = self.root / "selection.csv"
        select(read(draft), csv, [TARGET])
        result = self.root / "bound.json"
        subprocess.run([sys.executable, "-B", HERE / "bind36.py", "--captures", captures,
                        "--draft", draft, "--candidates", csv, "--work", self.work,
                        "--out", result], check=True)
        bound = read(result)
        self.assertTrue(bound["snapshot_checked"] and bound["review_required"])
        self.assertTrue(all(r["store_checked"] for r in bound["uses"][CPV]))
        self.assertFalse(bound["owners"][CPV]["redistributable"])
        (record,) = bound["targets"][TARGET]["records"].values()
        self.assertEqual(record["release_analogues"], ["9780ad87b1ac748b68d7d8c2"])
        # Supply no decisions. The existing reviewer must report the missing consumer.
        recipes = self.root / "recipes.json"
        write(recipes, [dict(cpv=TARGET, effective=cap.effective)])
        evidence = self.root / "incomplete.json"
        write(evidence, dict(owners=bound["owners"], packages={}))
        run = subprocess.run([sys.executable, "-B", DEBUG / "review_notices.py",
                              "--captures", captures, "--evidence", evidence,
                              "--recipes", recipes, "--base-recipes", self.work / "base-recipes.json",
                              "--sources", self.work / "sources", "--out", self.root / "notices"],
                             stdout=subprocess.PIPE)
        self.assertEqual(run.returncode, 1)
        result = json.loads(run.stdout)
        self.assertTrue(result["issues"] and all(TARGET in x for x in result["issues"]))
        self.assertIn("surfrand.c", str(result["warnings"]))
        self.assertFalse(result["owners"][CPV]["redistributable"])
        self.assertEqual(len(result["owners"][CPV]["notices"]), 4)


@unittest.skipUnless(INDEXES, "set W36BG_INDEXES to inventory.py's public index cache")
class Inventory(unittest.TestCase):
    def test_all_public_debug_indexes(self):
        rev, src = (url.rstrip("/").split("/")[-1] for url in (ROOT, SOURCE))
        cache = Path(INDEXES)
        paths = inventory.indexes(cache, rev, src, True)[3:]
        self.assertEqual(len(paths), 399)
        pins = [(str(p.relative_to(cache / inventory.DATASET / rev)), sha(p.read_bytes()))
                for p in sorted(paths)]
        self.assertEqual(sha(json.dumps(pins).encode()),
                         "ca8a10d72ce258b2edf2f4ff4df18bc48007a5d59bf2b451adc2caea344e7480")
        with duckdb.connect(config={"threads": 3}) as db:
            rows = db.execute("""
                SELECT cpv, count(*), count(DISTINCT case_id), count(DISTINCT i.sha256),
                       count(DISTINCT filename) FROM (
                    SELECT cpv, case_id, filename, unnest(inputs) i
                    FROM read_parquet(?, union_by_name=true, filename=true)
                ) WHERE i.owner=? OR i.sha256 IN (?,?) OR i.path IN (?,?,?) OR i.real_path=?
                GROUP BY cpv ORDER BY cpv
            """, [list(map(str, paths)), CPV, LIB, STATIC, CLI, SO, "/usr/lib64/libbg.so",
                  REAL]).fetchall()
        self.assertEqual(rows, [(CPV, 388, 7, 387, 1), (TARGET, 7, 6, 2, 1)])


if __name__ == "__main__":
    unittest.main()
