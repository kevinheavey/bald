"""Offline SSLBase join tests. See binding35.md for the public fixtures."""

import json
import os
import sys
import tarfile
import tempfile
import unittest
from argparse import Namespace
from pathlib import Path
from unittest.mock import patch

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq
import zstandard

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1])]
import case_duplicates
import owner_paths
import review_notices as notices
import review_owners as review

import bind35 as bind
import ssl_base
from ssl_base import CPV, sha

TARGET = "app-test/client-1-r1"
SSL = "/usr/lib64/libssl.so"
CRYPTO = "/usr/lib64/libcrypto.so"


def save(path, data):
    if not isinstance(data, bytes):
        data = json.dumps(data, sort_keys=True).encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    return sha(data)


def library(name, data):
    return {
        "path": name,
        "real": name + ".3",
        "symlinks": [{"link": name, "target": Path(name).name + ".3"}],
        "sha256": sha(data),
        "size": len(data),
    }


class Binding(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = root = Path(temp.name)
        self.target = root / TARGET.replace("/", "__")
        self.records = self.target / "records"
        self.links = self.records / "links-bfd"
        self.draft = root / "draft.json"
        self.stage = root / "stage"
        self.index = root / "objects.parquet"
        self.out = root / "supplement.json"

        def text(name):
            return {"path": name, "sha256": save(self.stage / name, name.encode())}

        self.owner = {
            "license": "Apache-2.0",
            "restrict": "test",
            "texts": {"Apache-2.0": text("notices/Apache-2.0.txt")},
            "upstream": [text("upstream/LICENSE.txt")],
            "exceptions": ["Check headers."],
        }
        flags = {
            "LICENSE": "Apache-2.0",
            "USE": "amd64 asm quic",
            "CFLAGS": "-O2",
            "CXXFLAGS": "-O2",
            "INHERITED": "verify-sig",
            "BINPKGMD5": "b" * 32,
        }
        recipe = {
            "cpv": CPV,
            "flags": flags,
            "location": "var/db/pkg/" + CPV,
            "ebuild_sha256": "c" * 64,
            "build_environment_sha256": "d" * 64,
        }
        recipes = save(self.stage / "base-recipes.json", [recipe])
        self.paths = paths = {}
        claims = {}
        for name, data in ((SSL, b"ssl"), (CRYPTO, b"crypto")):
            digest = sha(data)
            for path in (name, name + ".3"):
                claims[path] = CPV
                paths[path] = {
                    "resolved": name + ".3",
                    "sha256": digest,
                    "size": len(data),
                }
            save(self.blob(digest), zstandard.ZstdCompressor().compress(data))
        evidence = {
            "review_required": True,
            "revision": ssl_base.REVISION,
            "part": ssl_base.PART,
            "manifest_sha256": ssl_base.PILOT,
            "base_tar_sha256": "a" * 64,
            "base_recipes_sha256": recipes,
            "sources": ssl_base.base.SOURCES,
            "tree": "e" * 40,
            "source_index_sha256": "f" * 64,
            "owners": {CPV: self.owner},
            "installed_paths": {CPV: paths},
            "gaps": ["Incomplete source."],
        }
        self.evidence = self.stage / "base-evidence.json"
        self.enterContext(patch.object(bind, "EVIDENCE", save(self.evidence, evidence)))
        self.enterContext(patch.object(bind, "RECIPES", recipes))
        hashes = [sha(b"crypto"), sha(b"ssl")]
        pq.write_table(pa.table({"sha256": hashes}), self.index)
        self.enterContext(
            patch.dict(bind.DIGESTS, {"objects.parquet": sha(self.index.read_bytes())})
        )

        self.effective = {"LICENSE": "MIT", "USE": "", "RESTRICT": ""}
        save(self.target / "effective.json", self.effective)
        self.build = dict(bind.BUILD, **flags, cpv=CPV, RESTRICT="test")
        self.installed = {
            "target": TARGET,
            "packages": [self.build],
            "input_owners": claims,
        }
        self.alias = library(SSL, b"ssl")
        self.direct = {"path": CRYPTO + ".3", "sha256": sha(b"crypto"), "size": 6}
        self.record = {
            "argv0": "ld",
            "args": ["@args"],
            "cwd": "/var/tmp/portage/" + TARGET + "/work",
            "env": {"CATEGORY": "app-test", "PF": "client-1-r1"},
            "flavor": "bfd",
            "depfile": True,
            "exit": 0,
            "output": "client",
            "output_kind": "exec",
            "output_size": 8,
            "output_sha256": "a" * 64,
            "inputs": [
                {"path": "client.o", "sha256": "1" * 64, "size": 4},
                self.alias,
                self.direct,
            ],
            "response_files": [{"path": "args", "sha256": "2" * 64, "size": 3}],
            "stderr": "private diagnostic",
        }

    def blob(self, digest):
        return self.target / "store" / digest[:2] / (digest + ".zst")

    def scan(self, *others):
        save(self.records / "installed.json", self.installed)
        self.digest = save(self.links / "link.json", self.record)
        draft, inventory = review.scan(self.root, [TARGET, *others])
        wanted = {
            h
            for p in draft["packages"].values()
            for c in p["candidates"].values()
            for h in c["inputs"].values()
        }
        draft["release_matches"] = review.release_matches(self.index, wanted)
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.draft, draft)
        return draft

    def run_bind(self, *digests):
        return bind.bind(
            self.stage,
            self.draft,
            self.root,
            [(TARGET, d) for d in digests or [self.digest]],
            self.index,
        )

    def reject(self, reason):
        self.scan()
        result = self.run_bind()
        self.assertEqual(result["owners"], {})
        self.assertIn(reason, str(result["issues"]))
        self.assertTrue(result["gaps"] and result["review_required"])

    def test_supplement_and_notice_reviewer(self):
        draft = self.scan()
        result = self.run_bind()
        self.assertEqual(result["owners"], {CPV: self.owner})
        self.assertTrue(result["review_required"])
        self.assertIn("Incomplete source.", result["gaps"])
        self.assertEqual(result["issues"], [])
        self.assertEqual(result["snapshot"], draft["snapshot"])
        self.assertNotIn("packages", result)
        for forbidden in ("approved", "redistributable", "private diagnostic"):
            self.assertNotIn(forbidden, json.dumps(result))
        (case,) = result["selected"]
        self.assertEqual(case["capture_sha256"], self.digest)
        self.assertEqual(
            [(m["index"], m["path"], m["resolved"]) for m in case["matches"]],
            [(1, SSL, SSL + ".3"), (2, CRYPTO + ".3", CRYPTO + ".3")],
        )

        # The consumer evidence and package selection come from outside the join.
        source = {
            "path": "client.txt",
            "sha256": save(self.stage / "client.txt", b"fixture"),
        }
        result["owners"][TARGET] = {
            "license": "MIT",
            "restrict": "",
            "texts": {"MIT": source},
            "upstream": [source],
        }
        mapping = draft["packages"][TARGET]["candidates"][self.digest]["input_owners"]
        result["packages"] = {
            TARGET: {"approved": {self.digest: {"input_owners": mapping}}}
        }
        save(self.out, result)
        recipes = self.root / "recipes.json"
        save(recipes, [{"cpv": TARGET, "effective": self.effective}])
        report = notices.review(
            Namespace(
                recipes=recipes,
                base_recipes=self.stage / "base-recipes.json",
                captures=self.root,
                evidence=self.out,
                sources=self.stage,
                public_part=None,
                out=self.root / "review",
            )
        )
        self.assertFalse(report["issues"])
        self.assertFalse(report["owners"][CPV]["redistributable"])
        self.assertEqual(len(report["owners"][CPV]["notices"]), 2)
        self.assertIn("RESTRICT test", str(report["warnings"]))
        self.assertIn("Check headers.", str(report["warnings"]))

    def test_select_by_raw_bytes_only(self):
        other = save(self.links / "again.json", dict(self.record, stderr="relink"))
        negative = save(
            self.links / "unrelated.json",
            dict(self.record, inputs=self.record["inputs"][:1]),
        )
        probe = save(self.links / "probe.json", dict(self.record, output="conftest"))
        self.scan()
        self.assertFalse(self.run_bind(negative)["owners"])
        result = self.run_bind(other, self.digest, negative)
        self.assertFalse(result["issues"])
        self.assertEqual(sum(len(c["matches"]) for c in result["selected"]), 4)
        self.assertEqual(len({c["case_id"] for c in result["selected"]}), 2)
        for choices in ((probe,), ("a" * 64,), (self.digest, self.digest)):
            with self.subTest(choices=choices), self.assertRaises(ValueError):
                self.run_bind(*choices)

    def test_changed_snapshot_or_selection(self):
        for field in ("snapshot", "release_matches", "owners", "packages"):
            draft = self.scan()
            if field == "packages":
                draft[field][TARGET]["candidates"][self.digest]["input_owners"][SSL] = (
                    TARGET
                )
            else:
                draft[field] = {}
            save(self.draft, draft)
            with self.subTest(field=field), self.assertRaisesRegex(ValueError, "stale"):
                self.run_bind()
        self.scan()
        for path in (
            self.links / "link.json",
            self.records / "installed.json",
            self.target / "effective.json",
        ):
            before = path.read_bytes()
            save(path, before + b"\n")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "stale"):
                self.run_bind()
            save(path, before)
        save(self.index, b"unchecked index")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            self.run_bind()

    def test_multiple_targets_and_stores(self):
        other = "app-test/second-1"
        root = self.root / other.replace("/", "__")
        save(root / "effective.json", self.effective)
        save(root / "records/installed.json", dict(self.installed, target=other))
        rec = dict(self.record, cwd="/var/tmp/portage/" + other + "/work", env={})
        digest = save(root / "records/links-bfd/second.json", rec)
        self.scan(other)
        self.assertFalse(self.run_bind()["issues"])
        chosen = [(TARGET, self.digest), (other, digest)]
        args = self.stage, self.draft, self.root, chosen, self.index
        # A matching digest in the first store cannot stand in for the second.
        self.assertFalse(bind.bind(*args)["owners"])
        shared = self.target / "store"
        result = bind.bind(*args, shared)
        self.assertFalse(result["issues"])
        self.assertEqual([len(c["matches"]) for c in result["selected"]], [2, 2])
        self.assertEqual(result, bind.bind(*args, shared))
        with self.assertRaisesRegex(ValueError, "capture SHA-256"):
            bind.bind(
                self.stage, self.draft, self.root, [(other, self.digest)], self.index
            )

    def test_invalid_metadata(self):
        with patch.dict(self.record["env"], PF="client-1"):
            self.scan()
            with self.assertRaisesRegex(ValueError, "target mismatch"):
                self.run_bind()
        self.scan()
        save(self.target / "status", b"1\n")
        with self.assertRaisesRegex(ValueError, "failed target"):
            self.run_bind()
        save(self.target / "status", b"0\n")
        self.assertFalse(self.run_bind()["issues"])
        save(self.draft, b'{"packages": {}, "packages": {}}')
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.run_bind()
        self.installed["packages"].append(self.build)
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.scan()

    def test_changed_provider(self):
        for key in (
            "LICENSE",
            "USE",
            "BINPKGMD5",
            "BUILD_TIME",
            "BUILD_ID",
            "SLOT",
            "CFLAGS",
            "CXXFLAGS",
            "INHERITED",
            "ebuild_sha256",
            "build_environment_sha256",
        ):
            with self.subTest(key=key), patch.dict(self.build, {key: "changed"}):
                self.reject(key)
        for value in (None, "", "bindist", "test mirror", "fetch", "test? ( test )"):
            with self.subTest(value=value), patch.dict(self.build):
                if value is None:
                    del self.build["RESTRICT"]
                else:
                    self.build["RESTRICT"] = value
                self.reject("RESTRICT")

    def test_wrong_owner(self):
        claims = self.installed["input_owners"]
        with patch.dict(claims):
            del claims[SSL]
            self.reject("installed owner")
        with patch.dict(claims, {SSL + ".3": TARGET}):
            self.reject("installed owner")
        for cpv in (
            "dev-libs/openssl-3.5.10",
            CPV + "-r1",
            "dev-libs/openssl-compat-1.1.1u",
        ):
            with (
                self.subTest(cpv=cpv),
                patch.dict(self.build, cpv=cpv),
                patch.dict(claims),
            ):
                claims.update(dict.fromkeys(claims, cpv))
                self.reject("installed owner")

    def test_conflicts_with_one_good_library(self):
        for change, reason in [
            ({"real": CRYPTO + ".3"}, "real path"),
            ({"symlinks": []}, "symlink"),
            ({"symlinks": [{"link": SSL, "target": "../libssl.so.3"}]}, "symlink"),
            ({"size": 3.0}, "size"),
            ({"sha256": sha(b"crypto")}, "SHA-256"),
            ({"path": "/opt/libssl.so"}, "unsupported"),
            ({"path": "/usr/changed/../lib64/libssl.so"}, "unsupported"),
            ({"path": "libssl.so"}, "unsupported"),
        ]:
            with self.subTest(change=change), patch.dict(self.alias, change):
                self.reject(reason)
        self.record["response_files"].append(self.alias)
        self.reject("response file")

    def test_untrusted_aliases_and_mixed_matches(self):
        valid = save(self.links / "also.json", self.record)
        self.record["stderr"] = "changed"
        for key in ("real", "symlinks"):
            with self.subTest(key=key), patch.dict(self.alias):
                del self.alias[key]
                self.scan()
                self.assertFalse(self.run_bind(valid, self.digest)["owners"])
                self.assertTrue(self.run_bind(valid)["owners"])
        self.record["inputs"].append(dict(self.alias, symlinks=[]))
        self.reject("symlink")

    def test_bad_store(self):
        path = self.blob(sha(b"crypto"))
        zstd = zstandard.ZstdCompressor()
        save(path, zstd.compress(b"cry") + zstd.compress(b"pto"))
        self.scan()
        self.assertFalse(self.run_bind()["issues"])
        save(path, zstd.compress(b"wrong!"))
        self.reject("stored object")
        save(path, zstd.compress(b"crypto")[:-1])
        self.reject("truncated")
        path.unlink()
        path.symlink_to(self.blob(sha(b"ssl")))
        self.reject("unsafe file")

    def test_pins_and_paths(self):
        self.scan()
        for path in (
            self.evidence,
            self.stage / "base-recipes.json",
            self.stage / "notices/Apache-2.0.txt",
            self.stage / "upstream/LICENSE.txt",
        ):
            data = path.read_bytes()
            save(path, data + b" ")
            with self.subTest(path=path), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.run_bind()
            save(path, data)
        raw = self.links / "link.json"
        outside = self.root / "untrusted.json"
        raw.rename(outside)
        raw.symlink_to(outside)
        with self.assertRaisesRegex(ValueError, "unsafe file"):
            self.run_bind()

    def test_cli_private_exclusive(self):
        self.scan()
        args = [
            "--draft",
            str(self.draft),
            "--stage",
            str(self.stage),
            "--captures",
            str(self.root),
            "--release-objects",
            str(self.index),
            "--select",
            TARGET,
            self.digest,
            "--out",
            str(self.out),
            "--store",
            str(self.target / "store"),
        ]
        self.assertEqual(bind.main(args), 0)
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o600)
        before = self.out.read_bytes()
        with patch("sys.stderr"), self.assertRaises(SystemExit) as error:
            bind.main(args)
        self.assertEqual(error.exception.code, 2)
        self.assertEqual(self.out.read_bytes(), before)


@unittest.skipUnless(os.getenv("SSLBASE_CACHE"), "requires the pinned SSLBase cache")
class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cache = Path(os.environ["SSLBASE_CACHE"])
        with tempfile.TemporaryDirectory() as temp:
            stage = Path(temp) / "stage"
            ssl_base.stage(cache, stage)
            cls.recipe, cls.evidence = bind.stage(stage)
        cls.paths = cls.evidence["installed_paths"][CPV]
        archive = cls.enterClassContext(tarfile.open(cache / "base.tar", "r:"))
        cls.base = owner_paths.Base(archive)

    def check_route(self, item):
        path = item["path"]
        row = self.base.inspect(path, item=item)
        self.assertEqual(row["issues"], [])
        self.assertEqual(row["owner"], CPV)
        claims = {c["path"]: c["cpv"] for c in row["claims"]}
        claims.update(
            {p: rows[0]["cpv"] for p, rows in row.get("link_claims", {}).items()}
        )
        claims[path] = row["owner"]
        result = bind.check_input(item, "inputs", row["owner"], claims, self.paths)
        self.assertEqual(result["resolved"], row["real"])

    def test_pinned_stage_and_base(self):
        owner = self.evidence["owners"][CPV]
        self.assertEqual(len(owner["upstream"]), 10)
        fields = {**self.recipe["flags"], **bind.BUILD, "RESTRICT": owner["restrict"]}
        for key, expected in fields.items():
            entry = self.base.members[f"/var/db/pkg/{CPV}/{key}"]
            self.assertEqual(
                self.base.archive.extractfile(entry).read().decode().strip(), expected
            )

        # Independently walk every supported route in the archive namespace.
        for prefix in (
            "/usr/lib64",
            "/lib64",
            "//usr/lib64",
            "/usr/lib64///",
            bind.GCC,
        ):
            for name in self.paths:
                path = prefix + "/" + Path(name).name
                probe = self.base.inspect(path)
                self.check_route(
                    {
                        "path": path,
                        "real": probe["real"],
                        "symlinks": probe["symlinks"],
                        "sha256": probe["base"]["sha256"],
                        "size": probe["base"]["size"],
                    }
                )

    @unittest.skipUnless(
        os.getenv("SSLBASE_INDEXES"), "requires public invocation indexes"
    )
    def test_all_public_inputs(self):
        release, *debug = case_duplicates.pinned(Path(os.environ["SSLBASE_INDEXES"]))
        hashes = pa.array(sorted({entry["sha256"] for entry in self.paths.values()}))
        pilot = Path(os.environ["SSLBASE_CACHE"]) / "invocations.parquet"
        for files, expected in (([pilot], 0), (debug, 1179), ([release], 21842)):
            count = 0
            for file in files:
                table = pq.ParquetFile(file)
                for batch in table.iter_batches(4096, columns=["inputs"]):
                    items = pc.list_flatten(batch.column(0))
                    relevant = pc.or_kleene(
                        pc.equal(items.field("owner"), CPV),
                        pc.is_in(items.field("sha256"), value_set=hashes),
                    )
                    for entry in items.filter(relevant).to_pylist():
                        self.assertEqual(entry["owner"], CPV)
                        self.assertFalse(entry["response_file"])
                        item = {k: entry[k] for k in ("path", "sha256", "size")}
                        item["symlinks"] = json.loads(entry["symlinks"])
                        if entry["real_path"]:
                            item["real"] = entry["real_path"]
                        self.check_route(item)
                        count += 1
            self.assertEqual(count, expected)


if __name__ == "__main__":
    unittest.main()
