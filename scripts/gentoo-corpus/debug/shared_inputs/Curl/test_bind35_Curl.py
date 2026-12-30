"""Offline Curl join tests. See binding35.md for the optional public fixture."""

import io
import json
import os
import sys
import tempfile
import unittest
from argparse import Namespace
from collections import Counter
from contextlib import redirect_stderr
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq
import zstandard

import bind35 as bind
from bind35 import CPV, extract, review_notices, review_owners, sha

TARGET = "app-test/client-1-r1"
LIB, REAL = extract.LIB, extract.REAL
GCC = "/usr/lib/gcc/x86_64-pc-linux-gnu/16/../../../../lib64/libcurl.so"
PATHS = [LIB, "/" + LIB, LIB + ".4", GCC]
SECOND = "67571d8762e7367e681205f9aa4262e90053ca9db45d1412904f1b83b4eef213"


def save(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")
    return sha(path.read_bytes())


def draft(args, targets):
    """Use the real draft producer. There are no role or ownership decisions."""
    argv = [
        "review_owners.py",
        "--captures",
        str(args.captures),
        "--release-objects",
        str(args.release_objects),
        "--out",
        str(args.draft),
    ]
    for target in targets:
        argv += ["--cpv", target]
    with patch.object(sys, "argv", argv):
        review_owners.main()


def cli(args):
    options = []
    for key in ("captures", "draft", "curl", "release_objects", "out"):
        options.extend(["--" + key.replace("_", "-"), str(getattr(args, key))])
    for target, digest in args.select:
        options.extend(["--select", target, digest])
    if args.store:
        options.extend(["--store", str(args.store)])
    return bind.main(options)


def stage_notices(args, evidence, targets):
    recipes = args.out.parent / "targets.json"
    rows = []
    for target in sorted(targets):
        flags = args.captures / target.replace("/", "__") / "effective.json"
        rows.append({"cpv": target, "effective": json.loads(flags.read_bytes())})
    save(recipes, rows)
    return review_notices.review(
        Namespace(
            recipes=recipes,
            base_recipes=args.curl / "base-recipes.json",
            evidence=evidence,
            captures=args.captures,
            sources=args.curl / "sources",
            out=args.out.parent / "review",
            public_part=None,
        )
    )


class Binding(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = self.root = Path(temp.name)
        self.args = Namespace(
            captures=root / "captures",
            draft=root / "draft.json",
            release_objects=root / "objects.parquet",
            curl=root / "curl",
            store=None,
            out=root / "supplement.json",
            select=[],
        )
        self.directory = self.args.captures / TARGET.replace("/", "__")
        self.links = self.directory / "records/links-bfd"
        self.links.mkdir(parents=True)
        self.effective = {
            "LICENSE": "MIT",
            "USE": "",
            "RESTRICT": "",
            "CFLAGS": "-O0 -g",
            "CXXFLAGS": "-O0 -g",
        }
        save(self.directory / "effective.json", self.effective)
        self.blob = b"synthetic shared library"
        self.digest = sha(self.blob)
        self.item = {
            "path": LIB,
            "sha256": self.digest,
            "size": len(self.blob),
            "real": REAL,
            "symlinks": [{"link": LIB, "target": Path(REAL).name}],
        }
        self.record = {
            "argv0": "ld",
            "args": ["@rsp"],
            "cwd": f"/var/tmp/portage/{TARGET}/work",
            "inputs": [{"path": "main.o", "sha256": "a" * 64, "size": 2}, self.item],
            "response_files": [{"path": "rsp", "sha256": "b" * 64, "size": 3}],
            "flavor": "bfd",
            "depfile": True,
            "exit": 0,
            "output": "client",
            "output_kind": "dyn",
            "output_size": 42,
            "output_sha256": "c" * 64,
            "stderr": "private diagnostic",
        }
        flags = {
            "LICENSE": "BSD curl ISC",
            "USE": "amd64 ssl",
            "RESTRICT": "test",
            "BINPKGMD5": "d" * 32,
            "CFLAGS": "-O2 -pipe",
            "CXXFLAGS": "-O2 -pipe",
        }
        self.build = dict(flags, cpv=CPV, BUILD_ID="1", BUILD_TIME="12345", SLOT="0")
        self.installed = {
            "target": TARGET,
            "packages": [self.build],
            "input_owners": dict.fromkeys([*PATHS, REAL], CPV),
        }
        stage = self.args.curl
        (stage / "sources").mkdir(parents=True)

        def text(name):
            data = f"synthetic {name}".encode()
            (stage / "sources" / name).write_bytes(data)
            return {"path": name, "sha256": sha(data)}

        self.owner = {
            "license": flags["LICENSE"],
            "restrict": flags["RESTRICT"],
            "texts": {key: text(key) for key in flags["LICENSE"].split()},
            "upstream": [text("COPYING")],
            "exceptions": ["check applicable terms"],
        }
        self.recipe = dict(
            cpv=CPV, flags=flags, ebuild_sha256="e" * 64, build_environment_sha256="f" * 64
        )
        mapping = {
            "owner": CPV,
            "paths": dict.fromkeys(PATHS, 1),
            "real_path": REAL,
            "object": dict(sha256=self.digest, size=len(self.blob), shared=True),
        }
        # Substitute tiny fixture pins in memory only. The public test uses all real pins.
        pins = {
            "base-recipes.json": save(stage / "base-recipes.json", [self.recipe]),
            "ownership.json": save(stage / "ownership.json", mapping),
            "evidence.json": save(
                stage / "evidence.json", {"owners": {CPV: self.owner}, "packages": {}}
            ),
        }
        pq.write_table(pa.table({"sha256": [self.digest, SECOND]}), self.args.release_objects)
        self.enterContext(patch.object(extract, "DIGEST", self.digest))
        self.enterContext(
            patch.multiple(
                bind,
                OUTPUTS=pins,
                OBJECTS=sha(self.args.release_objects.read_bytes()),
                INSTALLED=sha(json.dumps(self.build, sort_keys=True).encode()),
            )
        )

    def prepare(self, record=None, installed=None):
        save(
            self.links.parent / "installed.json", self.installed if installed is None else installed
        )
        digest = save(self.links / "selected.json", self.record if record is None else record)
        self.args.draft.unlink(missing_ok=True)
        draft(self.args, [TARGET])
        self.args.select = [(TARGET, digest)]
        return digest

    def test_selection_and_notices(self):
        # Unselected bad digest and excluded probe cannot supply choices or poison the join.
        other = deepcopy(self.record)
        other["inputs"][1]["sha256"] = SECOND
        save(self.links / "other.json", other)
        probe = save(self.links / "probe.json", dict(self.record, output="conftest"))
        digest = self.prepare()
        self.assertEqual(cli(self.args), 0)
        out = self.args.out
        self.assertEqual(out.stat().st_mode & 0o777, 0o600)
        result = json.loads(out.read_bytes())
        (row,) = result["records"]
        self.assertEqual(row["capture_sha256"], digest)
        self.assertEqual(row["other_inputs"], {"inputs": 1, "response_files": 1})
        self.assertFalse(row["store_verified"])
        self.assertIsNone(row["build_status"])
        self.assertEqual(result["owners"], {CPV: self.owner})
        self.assertTrue(result["review_required"])
        self.assertFalse(result["redistributable"])
        self.assertTrue(result["gaps"])
        self.assertEqual(result["packages"], {})
        self.assertNotIn("approved", out.read_text())
        self.assertNotIn("private diagnostic", out.read_text())
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as caught:
            cli(self.args)
        self.assertEqual(caught.exception.code, 2)
        self.assertEqual(json.loads(out.read_bytes()), result)
        # Emulate the notice reviewer's separately supplied selection in this fixture only.
        case = json.loads(self.args.draft.read_bytes())["packages"][TARGET]["candidates"][digest]
        result["packages"] = {
            TARGET: {"approved": {digest: {"input_owners": case["input_owners"]}}}
        }
        evidence = self.root / "combined.json"
        save(evidence, result)
        review = stage_notices(self.args, evidence, [TARGET])
        self.assertTrue(review["issues"])
        self.assertTrue(all(issue.startswith(TARGET) for issue in review["issues"]))
        self.assertEqual(len(review["owners"][CPV]["notices"]), 4)
        self.assertFalse(review["owners"][CPV]["redistributable"])
        self.args.select = [(TARGET, probe)]
        with self.assertRaisesRegex(ValueError, "candidate"):
            bind.bind(self.args)

    def test_verbatim_aliases_and_raw_hashes(self):
        self.record["inputs"] = [
            dict(
                self.item,
                path=name,
                symlinks=[
                    {
                        "link": name if name == LIB + ".4" else LIB,
                        "target": Path(REAL).name,
                    }
                ],
            )
            for name in PATHS
        ]
        repeat = save(self.links / "repeat.json", dict(self.record, seconds=1.0))
        digest = self.prepare()
        self.args.select.append((TARGET, repeat))
        result = bind.bind(self.args)
        self.assertEqual(set(result["owners"]), {CPV})
        rows = result["records"]
        self.assertEqual([row["capture_sha256"] for row in rows], sorted([digest, repeat]))
        self.assertEqual(rows[0]["case_id"], rows[1]["case_id"])
        self.assertEqual([b["path"] for b in rows[0]["bindings"]], PATHS)
        self.assertEqual([b["index"] for b in rows[0]["bindings"]], list(range(4)))
        self.args.select.reverse()
        self.assertEqual(result, bind.bind(self.args))

    def rejected(self):
        result = bind.bind(self.args)
        self.assertEqual(result["owners"], {})
        return str(result["records"][0]["issues"])

    def test_path_and_object_mismatches(self):
        for change, reason in [
            (dict(path="/usr/lib64/./libcurl.so"), "unlisted"),
            (dict(path=REAL), "unlisted"),
            (dict(owner=CPV + "0"), "candidate owner"),
            (dict(sha256=SECOND), "digest"),
            (dict(size=len(self.blob) + 1), "size"),
            (dict(size=float(len(self.blob))), "size"),
            (dict(real=LIB), "real path"),
            (dict(symlinks=[]), "symlink"),
            (dict(symlinks=[dict(link=LIB + ".4", target=Path(REAL).name)]), "symlink"),
        ]:
            with self.subTest(change=change):
                rec = deepcopy(self.record)
                rec["inputs"][1].update(change)
                self.prepare(rec)
                self.assertIn(reason, self.rejected())
        self.record["response_files"].append(self.item)
        self.prepare()
        self.assertIn("response file", self.rejected())
        self.assertIn("repeated", self.rejected())
        self.record["inputs"].pop()
        self.prepare()
        self.assertIn("response file", self.rejected())
        self.record["response_files"].pop()
        self.prepare()
        self.assertEqual(cli(self.args), 1)
        self.assertFalse(json.loads(self.args.out.read_bytes())["owners"])

    def test_installed_claims_and_terms(self):
        for name in (LIB, REAL):
            inst = deepcopy(self.installed)
            del inst["input_owners"][name]
            self.prepare(installed=inst)
            self.assertIn("installed owner", self.rejected())
        inst = deepcopy(self.installed)
        inst["input_owners"][REAL] = TARGET
        self.prepare(installed=inst)
        self.assertIn("conflicting candidate owner", self.rejected())
        for key, value in [
            ("cpv", CPV + "0"),
            ("BUILD_ID", "2"),
            ("BUILD_TIME", "42"),
            ("BINPKGMD5", "0" * 32),
            ("BINPKGMD5", None),
            ("SLOT", "1"),
            ("CFLAGS", "-O0"),
            ("LICENSE", "BSD curl ISC BSD-4"),
            ("USE", "amd64 ssl test"),
            ("RESTRICT", "fetch"),
            ("RESTRICT", "test mirror"),
            ("RESTRICT", "foo? ( bindist )"),
            ("RESTRICT", ""),
            ("RESTRICT", None),
            ("USE", None),
            ("LICENSE", None),
        ]:
            with self.subTest(key=key, value=value):
                inst = deepcopy(self.installed)
                if value is None:
                    del inst["packages"][0][key]
                else:
                    inst["packages"][0][key] = value
                self.prepare(installed=inst)
                self.assertIn("installed", self.rejected())

    def test_wrong_target_or_failed_build(self):
        self.prepare(dict(self.record, env={"CATEGORY": "app-test", "PF": "client-1-r2"}))
        with self.assertRaisesRegex(ValueError, "target mismatch"):
            bind.bind(self.args)
        effective = self.directory / "effective.json"
        save(effective, dict(self.effective, cpv=TARGET + "0"))
        self.prepare()
        with self.assertRaisesRegex(ValueError, "target mismatch"):
            bind.bind(self.args)
        save(effective, self.effective)
        self.prepare()
        (self.directory / "status").write_text("1\n")
        with self.assertRaisesRegex(ValueError, "unsuccessful"):
            bind.bind(self.args)
        (self.directory / "status").write_text("0\n")
        result = bind.bind(self.args)
        self.assertTrue(result["owners"])
        self.assertEqual(result["records"][0]["build_status"], 0)

    def test_capture_symlink_and_duplicate_vdb(self):
        self.prepare()
        path = self.links / "selected.json"
        real = self.root / "elsewhere.json"
        path.rename(real)
        path.symlink_to(real)
        with self.assertRaisesRegex(ValueError, "regular file"):
            bind.bind(self.args)
        path.unlink()
        path.symlink_to(path.name)
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as caught:
            cli(self.args)
        self.assertEqual(caught.exception.code, 2)
        self.assertFalse(self.args.out.exists())
        real.replace(path)
        self.installed["packages"].append(self.build)
        save(self.links.parent / "installed.json", self.installed)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            bind.bind(self.args)

    def test_mixed_selection_withholds_owner(self):
        other = deepcopy(self.record)
        other["inputs"][1]["sha256"] = SECOND
        alternate = save(self.links / "other.json", other)
        self.prepare()
        self.args.select.append((TARGET, alternate))
        report = bind.bind(self.args)
        self.assertFalse(report["owners"])
        self.assertEqual(report["pins"]["cpv"], CPV)
        self.assertEqual(report["pins"]["object"]["sha256"], self.digest)
        self.assertTrue(any(row["issues"] for row in report["records"]))

    def test_selection_and_draft_integrity(self):
        digest = self.prepare()
        raw = self.args.draft.read_bytes()
        candidate = json.loads(raw)["packages"][TARGET]["candidates"][digest]
        for pairs in [
            [],
            [(TARGET, digest)] * 2,
            [(TARGET, candidate["case_id"])],
            [(TARGET, "0" * 64)],
            [(TARGET + "0", digest)],
        ]:
            self.args.select = pairs
            with self.assertRaises(ValueError):
                bind.bind(self.args)
        self.args.select = [(TARGET, digest)]
        for key, value in [
            ("record", "../wrong.json"),
            ("owners_reviewed", True),
            ("role", "test"),
            ("input_owners", {}),
            ("inputs", {}),
        ]:
            changed = json.loads(raw)
            changed["packages"][TARGET]["candidates"][digest][key] = value
            save(self.args.draft, changed)
            with self.assertRaisesRegex(ValueError, "edited"):
                bind.bind(self.args)
        for change in ({"release_matches": []}, {"snapshot": "0" * 64}):
            save(self.args.draft, json.loads(raw) | change)
            with self.assertRaisesRegex(ValueError, "edited"):
                bind.bind(self.args)
        self.args.draft.write_bytes(b'{"packages":{},"packages":{}}')
        with self.assertRaisesRegex(ValueError, "duplicate"):
            bind.bind(self.args)
        self.args.draft.write_bytes(raw)
        for path in (
            self.links / "selected.json",
            self.links.parent / "installed.json",
            self.directory / "effective.json",
        ):
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.assertRaisesRegex(ValueError, "stale"):
                bind.bind(self.args)
            path.write_bytes(original)

    def test_pins_and_store(self):
        self.prepare()
        stage = self.args.curl
        for path in [
            *(stage / name for name in bind.OUTPUTS),
            self.args.release_objects,
            stage / "sources/COPYING",
            stage / "sources/ISC",
        ]:
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.assertRaises(ValueError):
                bind.bind(self.args)
            path.write_bytes(original)
        store = self.directory / "store"
        payload = store / self.digest[:2] / (self.digest + ".zst")
        payload.parent.mkdir(parents=True)
        compress = zstandard.ZstdCompressor().compress
        payload.write_bytes(compress(self.blob[:4]) + compress(self.blob[4:]))
        self.assertTrue(bind.bind(self.args)["records"][0]["store_verified"])
        for corrupt in (
            compress(self.blob)[:-1],
            compress(self.blob) + compress(b"x"),
            compress(b"x" * len(self.blob)),
        ):
            payload.write_bytes(corrupt)
            with self.assertRaises(ValueError):
                bind.bind(self.args)
        self.args.store = self.root / "missing"
        with self.assertRaises(FileNotFoundError):
            bind.bind(self.args)


def raw_item(item):
    result = {key: item[key] for key in ("path", "sha256", "size")}
    if item["real_path"]:
        result["real"] = item["real_path"]
    if links := json.loads(item["symlinks"]):
        result["symlinks"] = links
    return result


@unittest.skipUnless(os.getenv("CURL_FIXTURE"), "set CURL_FIXTURE per README")
class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.source = Path(os.environ["CURL_FIXTURE"])
        cls.root = Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
        cls.stage = cls.root / "extract"
        extract.extract(cls.source, cls.stage)
        cls.mapping, cls.recipe, _ = bind.public(cls.stage)
        # Read the fields collect.py would have seen in the verified base.
        fields = (
            "SLOT USE IUSE LICENSE BUILD_TIME repository KEYWORDS CFLAGS CXXFLAGS "
            "LDFLAGS FFLAGS CHOST EAPI INHERITED RESTRICT BINPKGMD5 BUILD_ID"
        ).split()
        vdb = extract.members(cls.source / "base.tar", {f"var/db/pkg/{CPV}/{f}" for f in fields})
        cls.build = {Path(key).name: data.decode().strip() for key, data in vdb.items()}
        cls.build["cpv"] = CPV

    def test_release(self):
        self.assertEqual(bind.build_issues({"packages": [self.build]}, self.recipe), [])
        # Compare both objects, including the eight same-owner, same-path negatives.
        counts = Counter()
        claims = dict.fromkeys([*PATHS, REAL], CPV)
        index = pq.ParquetFile(self.source / "root-invocations.parquet")
        for batch in index.iter_batches(4096, columns=["inputs"]):
            inputs = pc.list_flatten(batch.column(0))
            for item in inputs.filter(pc.equal(inputs.field("owner"), CPV)).to_pylist():
                group = "response_files" if item["response_file"] else "inputs"
                issues = bind.input_issues(
                    raw_item(item), group, item["owner"], claims, self.mapping
                )
                self.assertEqual(bool(issues), item["sha256"] == SECOND)
                counts[item["sha256"]] += 1
        self.assertEqual(counts, {extract.DIGEST: 2921, SECOND: 8})

    @unittest.skipUnless(os.getenv("CURL_BIND35_SHARDS"), "set CURL_BIND35_SHARDS per binding35.md")
    def test_debug_shards(self):
        # Reconstruct *test* records. Published rows have no raw JSON or collector snapshot.
        shards = Path(os.environ["CURL_BIND35_SHARDS"])
        pilot_pins = extract.manifest(self.source / "SHA256SUMS", extract.PILOT)
        sibling_pins = extract.manifest(
            shards / "sibling/SHA256SUMS",
            "ada3e2171c3707a2f11f320081b8528834a89ad2ab7bd20fae7740dce652450c",
        )
        for name in ("invocations.parquet", "packages.parquet"):
            extract.verify(shards / ("pilot-" + name), pilot_pins[name])
            extract.verify(shards / "sibling" / name, sibling_pins[name])
        extract.verify(shards / "sibling/recipes.json", sibling_pins["recipes.json"])
        recipes = json.loads((shards / "sibling/recipes.json").read_bytes())
        (curl,) = (row for row in recipes if row["cpv"] == CPV)
        self.assertEqual(curl["installed_ebuild_sha256"], self.recipe["ebuild_sha256"])
        self.assertEqual(curl["build_environment_sha256"], self.recipe["build_environment_sha256"])
        self.assertEqual(curl["use"], self.recipe["flags"]["USE"])
        args = Namespace(
            captures=self.root / "captures",
            curl=self.stage,
            draft=self.root / "draft",
            release_objects=self.source / "root-objects.parquet",
            store=self.root / "store",
            out=self.root / "supplement.json",
        )
        blob = args.store / extract.DIGEST[:2] / (extract.DIGEST + ".zst")
        blob.parent.mkdir(parents=True)
        blob.write_bytes((self.source / "obj.zst").read_bytes())

        def restore(prefix):
            packages = pq.read_table(shards / (prefix + "packages.parquet")).to_pylist()
            targets = {p["cpv"]: p for p in packages}
            chosen = []
            for row in pq.read_table(shards / (prefix + "invocations.parquet")).to_pylist():
                inputs = [i for i in row["inputs"] if i["owner"] == CPV]
                if not inputs and prefix == "sibling/":
                    continue
                target = row["cpv"]
                directory = args.captures / target.replace("/", "__")
                links = directory / "records/links-bfd"
                links.mkdir(parents=True, exist_ok=True)
                flags = ("license", "use", "restrict", "cflags", "cxxflags", "ldflags")
                save(directory / "effective.json", {k.upper(): targets[target][k] for k in flags})
                names = {n for i in inputs for n in (i["path"], i["real_path"], LIB)}
                save(
                    links.parent / "installed.json",
                    dict(
                        target=target, packages=[self.build], input_owners=dict.fromkeys(names, CPV)
                    ),
                )
                fields = (
                    "argv0 args cwd flavor output exit output_size output_kind output_sha256"
                ).split()
                raw = {k: row[k] for k in fields}
                raw.update(depfile=True, inputs=[], response_files=[], env=json.loads(row["env"]))
                for item in row["inputs"]:
                    raw["response_files" if item["response_file"] else "inputs"].append(
                        raw_item(item)
                    )
                chosen.append((target, save(links / (row["case_id"] + ".json"), raw)))
            return chosen

        pilot = restore("pilot-")
        sibling = restore("sibling/")
        self.assertEqual((len(pilot), len(sibling)), (2, 16))
        draft(args, sorted({target for target, _ in pilot + sibling}))
        args.select = pilot
        self.assertEqual(bind.bind(args)["owners"], {})
        args.select = sibling
        self.assertEqual(cli(args), 0)
        report = json.loads(args.out.read_bytes())
        self.assertEqual(list(report["owners"]), [CPV])
        self.assertTrue(all(row["store_verified"] for row in report["records"]))
        paths = Counter(i["path"] for row in report["records"] for i in row["bindings"])
        self.assertEqual(paths, {LIB: 14, GCC: 2})
        self.assertFalse(report["packages"])
        # The supplemental owner alone should stage four notices and leave targets open.
        review = stage_notices(args, args.out, {target for target, _ in sibling})
        self.assertEqual(len(review["owners"][CPV]["notices"]), 4)
        self.assertFalse(review["owners"][CPV]["redistributable"])
        self.assertNotIn(CPV, review["uncovered"])
        self.assertEqual(set(review["uncovered"]), {t for t, _ in sibling})


if __name__ == "__main__":
    unittest.main()
