"""Offline IntlBase binding controls and optional pinned checks. See binding35.md."""

import csv
import json
import os
import subprocess
import sys
import tarfile
import tempfile
import unittest
from argparse import Namespace
from collections import Counter
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

import pyarrow as pa
import pyarrow.compute as pc
import pyarrow.parquet as pq
import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

import owner_paths
import review_notices as notices
import review_owners as review
from review_owners import parse, sha

# isort: split
import bind35 as bind
import intl_base as intl

TARGET = "test/client-1-r2"
FLAGS = {"LICENSE": "MIT", "USE": "", "RESTRICT": "", "CFLAGS": "-O0 -g", "CXXFLAGS": "-O0 -g"}
IDN, UNI = intl.IDN, intl.UNI


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    path.write_bytes(data)
    return sha(data)


def read(path):
    return parse(path.read_bytes())


def candidates(draft, targets):
    return [
        [target, item["case_id"], digest, item["record"], item["output"]]
        for target in targets
        for digest, item in draft["packages"][target]["candidates"].items()
    ]


def select(path, rows):
    with path.open("w", newline="", encoding="utf-8") as stream:
        csv.writer(stream).writerows([bind.COLUMNS, *rows])


def notice_review(args, recipes, extra):
    # This independent selection lookup is required by review_notices.coverage.
    # Nothing from the private draft is a rights decision.
    supplement = read(args.out / "evidence.json")
    draft = read(args.draft)
    packages = {}
    for target, rows in bind.selection(args.candidates.read_bytes()).items():
        cases = draft["packages"][target]["candidates"]
        packages[target] = {
            "approved": {d: {"input_owners": cases[d]["input_owners"]} for d in rows}
        }
    root = args.out.parent
    save(root / "targets.json", recipes)
    save(root / "merged.json", {"packages": packages, "owners": extra | supplement["owners"]})
    return notices.review(
        Namespace(
            recipes=root / "targets.json",
            base_recipes=args.out / "base-recipes.json",
            evidence=root / "merged.json",
            captures=args.captures,
            sources=args.work,
            public_part=None,
            out=root / "review",
        )
    )


class Binding(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = root = Path(tmp.name)
        self.args = Namespace(
            work=root / "stage",
            draft=root / "draft.json",
            candidates=root / "selected.csv",
            captures=root / "recaptured",
            store=None,
            out=root / "bound",
        )
        work = self.args.work
        work.mkdir()
        self.folder = self.args.captures / TARGET.replace("/", "__")
        self.folder.mkdir(parents=True)
        self.raw = self.folder / "records/links-bfd/1.json"
        self.installed = self.folder / "records/installed.json"
        self.effective = self.folder / "effective.json"
        (self.folder / "status").write_text("0\n")
        save(self.effective, FLAGS)
        self.info = {"target": TARGET, "packages": [], "input_owners": {}}
        self.record = {
            "argv0": "ld",
            "args": ["-o", "client,debug", "main.o"],
            "output": "client,debug",
            "flavor": "bfd",
            "depfile": True,
            "exit": 0,
            "cwd": f"/var/tmp/portage/{TARGET}/work",
            "output_kind": "exec",
            "output_size": 42,
            "output_sha256": "e" * 64,
            "inputs": [{"path": "main.o", "size": 1, "sha256": "a" * 64}],
            "response_files": [],
            "env": {"CATEGORY": "test", "PF": "client-1-r2", "EBUILD_PHASE": "compile"},
        }
        self.stage(work)
        self.prepare()

    def stage(self, work):
        self.items, self.contents = {}, {}
        recipes, owners, paths, builds = [], {}, {}, {}
        for index, owner in enumerate((IDN, UNI, intl.NSL)):
            real, soname, link = intl.library_paths(owner)
            body = self.contents[owner] = b"ELF fixture " + owner.encode()
            flags = {
                "LICENSE": "MIT",
                "USE": "nls" if owner == IDN else "",
                "CFLAGS": "-O2 -pipe",
                "CXXFLAGS": "-O2 -pipe",
                "INHERITED": "libtool",
                "BINPKGMD5": str(index) * 32,
            }
            self.info["packages"].append(
                dict(cpv=owner, CHOST="x86_64-pc-linux-gnu", **flags, **bind.BUILDS.get(owner, {}))
            )
            recipes.append(
                {
                    "cpv": owner,
                    "flags": flags,
                    "ebuild_sha256": "c" * 64,
                    "build_environment_sha256": "d" * 64,
                }
            )
            builds[owner] = {"contents_sha256": "f" * 64}
            for name in (real, soname, link):
                self.info["input_owners"][name] = owner
                paths[name] = {
                    "owner": owner,
                    "resolved": real,
                    "size": len(body),
                    "sha256": sha(body),
                }
            self.items[owner] = {
                "path": soname,
                "real": real,
                "size": len(body),
                "sha256": sha(body),
                "symlinks": [{"link": soname, "target": Path(real).name}],
            }
            name = f"upstream/{owner}/COPYING"
            (work / name).parent.mkdir(parents=True)
            (work / name).write_bytes(body)
            owners[owner] = {
                "license": "MIT",
                "restrict": "",
                "exceptions": ["check headers"],
                "upstream": [{"path": name, "sha256": sha(body)}],
                "texts": {"MIT": {"path": "MIT", "sha256": sha(b"terms")}},
            }
        (work / "MIT").write_bytes(b"terms")
        self.record["inputs"].append(self.items[IDN])
        # Only substitute the two pins in these temporary fixtures.
        pin = save(work / "base-recipes.json", recipes)
        digest = save(
            work / "base-evidence.json",
            {
                "owners": owners,
                "builds": builds,
                "installed_paths": paths,
                "review_required": True,
                "revision": intl.REVISION,
                "part": intl.PART,
                "sources": intl.base.SOURCES,
                "base_recipes_sha256": pin,
                "gaps": [IDN + ": release ebuild differs"],
            },
        )
        self.enterContext(patch.multiple(bind, EVIDENCE=digest, RECIPES=pin))

    def prepare(self, release=True):
        self.digest = save(self.raw, self.record)
        save(self.installed, self.info)
        draft, inventory = review.scan(self.args.captures, [TARGET])
        wanted = {
            h
            for c in draft["packages"][TARGET]["candidates"].values()
            for h in c["inputs"].values()
        }
        available = {i["sha256"] for i in self.items.values()} if release else set()
        draft["release_matches"] = sorted(wanted & available)
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.args.draft, draft)
        self.rows = [r for r in candidates(draft, [TARGET]) if r[2] == self.digest]
        select(self.args.candidates, self.rows)

    def reject(self, pattern):
        with self.assertRaisesRegex(ValueError, pattern):
            bind.bind(self.args)
        self.assertFalse(self.args.out.exists())

    def test_selected_only_and_review(self):
        other = dict(self.record, args=["other"], inputs=[self.items[UNI]])
        save(self.raw.with_name("2.json"), other)
        self.prepare()
        self.assertTrue(bind.bind(self.args))
        data = read(self.args.out / "evidence.json")
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(
            data["private_files_sha256"],
            {
                name: sha((self.args.out / name).read_bytes())
                for name in ("base-recipes.json", "gaps.json")
            },
        )
        self.assertEqual(data["draft_sha256"], sha(self.args.draft.read_bytes()))
        self.assertEqual(data["candidates_sha256"], sha(self.args.candidates.read_bytes()))
        self.assertEqual(data["bindings"][IDN]["restrict_source"], "pinned VDB environment.bz2")
        self.assertEqual(set(data["owners"]), {IDN})
        self.assertEqual(set(data["bindings"]), {IDN})
        self.assertTrue(data["snapshot_checked"])
        self.assertTrue(data["review_required"])
        self.assertNotIn("packages", data)
        self.assertNotIn("approved", json.dumps(data))
        self.assertNotIn(intl.NSL, json.dumps(data))
        self.assertIs(data["owners"][IDN]["redistributable"], False)
        self.assertEqual(data["owners"][IDN]["restrict"], "")
        observed = data["bindings"][IDN]["observations"][TARGET]
        self.assertIsNone(observed["installed"]["RESTRICT"])
        self.assertIsNone(observed["stored_zst_sha256"])
        self.assertIn("no capture store", str(gaps))
        self.assertIn("omits RESTRICT", str(gaps))
        self.assertIn("release ebuild differs", str(gaps))
        self.assertIn("No matching", str(gaps["owners"][UNI]))
        self.assertEqual(data["bindings"][IDN]["uses"][0]["capture_sha256"], self.digest)
        self.assertEqual(data["bindings"][IDN]["uses"][0]["index"], 1)
        self.assertEqual([r["cpv"] for r in read(self.args.out / "base-recipes.json")], [IDN])
        self.assertEqual(self.args.out.stat().st_mode & 0o077, 0)
        with self.assertRaisesRegex(ValueError, "destination exists"):
            bind.bind(self.args)
        target = {
            "license": "MIT",
            "texts": {"MIT": {"path": "MIT", "sha256": sha(b"terms")}},
            "upstream": [{"path": "MIT", "sha256": sha(b"terms")}],
        }
        report = notice_review(self.args, [{"cpv": TARGET, "effective": FLAGS}], {TARGET: target})
        self.assertEqual(report["issues"], [])
        self.assertTrue(report["review_required"])
        self.assertFalse(report["owners"][IDN]["redistributable"])

    def test_multiple_owners_groups_and_store(self):
        self.info["packages"][0]["RESTRICT"] = ""
        self.record["response_files"] = [self.items[UNI], self.items[UNI]]
        self.record["args"].append("@" + self.items[UNI]["path"])
        self.prepare()
        self.reject("inconsistent response files")
        self.record["args"].append("@" + self.items[UNI]["path"])
        self.prepare()
        for owner in (IDN, UNI):
            body = self.contents[owner]
            h = sha(body)
            path = self.folder / "store" / h[:2] / (h + ".zst")
            path.parent.mkdir(parents=True, exist_ok=True)
            compress = zstandard.ZstdCompressor().compress
            path.write_bytes(compress(body[:4]) + compress(body[4:]))
        good = path.read_bytes()
        path.write_bytes(good[:-1])
        self.reject("truncated")
        path.write_bytes(compress(b"!" + body[1:]))
        self.reject("stored library mismatch")
        path.write_bytes(good)
        self.assertTrue(bind.bind(self.args))
        data = read(self.args.out / "evidence.json")
        self.assertEqual(set(data["owners"]), {IDN, UNI})
        obs = data["bindings"][IDN]["observations"][TARGET]
        self.assertEqual(obs["installed"]["RESTRICT"], "")
        self.assertTrue(obs["stored_zst_sha256"])
        self.assertEqual(
            [(r["group"], r["index"]) for r in data["bindings"][UNI]["uses"]],
            [("response_files", 0), ("response_files", 1)],
        )

    def test_no_inference_from_inventory_basename_or_hash(self):
        self.record["inputs"].append(self.items[intl.NSL])
        self.record["inputs"][1] = {
            "path": "libidn2.so.0",
            "sha256": sha(self.contents[IDN]),
            "size": len(self.contents[IDN]),
        }
        self.prepare()
        self.assertFalse(bind.bind(self.args))
        self.assertEqual(read(self.args.out / "evidence.json")["owners"], {})
        self.assertEqual(read(self.args.out / "base-recipes.json"), [])
        gaps = read(self.args.out / "gaps.json")
        self.assertEqual(gaps["unmatched"], [{"target": TARGET, "capture_sha256": self.digest}])

    def test_aliases(self):
        _, _, paths = bind.pinned(self.args.work)
        for owner in (IDN, UNI):
            real, soname, link = intl.library_paths(owner)
            claims = self.info["input_owners"]
            for name in (real, soname, link):
                for prefix in ("/usr/lib64/", "//usr/lib64/", bind.GCC_LIB64, "/lib64/"):
                    path = prefix + Path(name).name
                    item = {
                        "path": path,
                        "sha256": paths[name]["sha256"],
                        "size": paths[name]["size"],
                    }
                    links = []
                    if prefix == "/lib64/":
                        links.append({"link": "/lib64", "target": "usr/lib64"})
                    if name != real:
                        links.append({"link": name, "target": Path(real).name})
                    if path != real:
                        item.update(real=real, symlinks=links)
                    result = bind.library(item, owner, claims, paths)
                    self.assertEqual((result["path"], result["installed_path"]), (path, name))

    def test_pins_files_and_unsafe_paths(self):
        work = self.args.work
        for name in ("base-recipes.json", "base-evidence.json", "MIT", f"upstream/{IDN}/COPYING"):
            path = work / name
            old = path.read_bytes()
            path.write_bytes(old + b" ")
            self.reject("SHA-256")
            path.write_bytes(old)
        link = work / "MIT"
        other = self.root / "terms"
        link.rename(other)
        link.symlink_to(other)
        self.reject("unsafe file")
        self.args.out = work / "bound"
        self.reject("output inside inputs")

    def test_stale_or_edited_draft(self):
        for path in (self.installed, self.effective, self.raw):
            old = path.read_bytes()
            path.write_bytes(old + b" ")
            self.reject("stale")
            path.write_bytes(old)
        original = read(self.args.draft)
        for change in (
            lambda d: d.update(snapshot="0" * 64),
            lambda d: d.update(release_matches=d["release_matches"] * 2),
            lambda d: d["owners"][IDN].update(redistributable=True),
            lambda d: d["owners"][IDN]["observations"][TARGET].update(restrict=""),
            lambda d: d["packages"][TARGET]["approved"].update(fake={}),
            lambda d: d["packages"][TARGET]["candidates"][self.digest].update(role="test"),
            lambda d: d["packages"][TARGET]["candidates"][self.digest]["input_owners"].update(
                {self.items[IDN]["path"]: UNI}
            ),
        ):
            data = deepcopy(original)
            change(data)
            save(self.args.draft, data)
            self.reject("draft|snapshot|release matches")
        self.args.draft.write_text('{"owners": {}, "owners": {}}')
        self.reject("duplicate key")

    def test_missing_release_match(self):
        self.prepare(release=False)
        self.reject("missing release match")

    def test_selection_and_records(self):
        (row,) = self.rows
        for rows in (
            [],
            [row, row],
            [[*row[:3], "../1.json", row[4]]],
            [[TARGET, "0" * 24, *row[2:]]],
            [[*row[:4], "changed"]],
            [[TARGET + "0", *row[1:]]],
            [[*row[:2], "G" * 64, *row[3:]]],
            [[*row[:2], "0" * 64, *row[3:]]],
        ):
            select(self.args.candidates, rows)
            self.reject("selection|identity|target|absent")
        select(self.args.candidates, [row])
        duplicate = self.raw.with_name("duplicate.json")
        duplicate.write_bytes(self.raw.read_bytes())
        self.reject("duplicate capture")
        duplicate.unlink()
        duplicate.symlink_to(self.raw)
        self.reject("unsafe file")

    def test_capture_digest_distinguishes_equal_case_ids(self):
        other = self.raw.with_name("2.json")
        second = save(other, dict(self.record, seconds=3.25))
        self.prepare()
        cases = read(self.args.draft)["packages"][TARGET]["candidates"]
        self.assertNotEqual(self.digest, second)
        self.assertEqual(cases[self.digest]["case_id"], cases[second]["case_id"])
        row = self.rows[0]
        select(self.args.candidates, [[*row[:2], second, *row[3:]]])
        self.reject("identity")
        select(self.args.candidates, [row])
        self.assertTrue(bind.bind(self.args))
        (use,) = read(self.args.out / "evidence.json")["bindings"][IDN]["uses"]
        self.assertEqual((use["capture_sha256"], use["record"]), (self.digest, self.raw.name))

    def test_target_identity_and_build(self):
        status = self.folder / "status"
        status.write_text("1")
        self.reject("failed build")
        status.write_text("0")
        for key, value in (
            ("CFLAGS", "-O2 -g"),
            ("CXXFLAGS", "-O0 -g0"),
            ("RESTRICT", "foo? ( fetch )"),
            ("cpv", TARGET + "0"),
        ):
            save(self.effective, dict(FLAGS, **{key: value}))
            self.prepare()
            self.reject("debug|restricted|effective CPV")
        save(self.effective, FLAGS)
        record = self.record
        for edit in (
            {"cwd": f"/var/tmp/portage/{TARGET}0/work"},
            {"env": {"PF": "client-1"}},
            {"cpv": TARGET + "0"},
            {"target": TARGET + "0"},
            {"env": {"EBUILD_PHASE": "configure"}},
            {"args": ["@missing"]},
            {"args": []},
            {"args": ["-o", "other"]},
            {"args": ["-o", "client,debug", "bad\0name"]},
            {"response_files": [self.items[UNI]]},
            {"case_id": "0" * 24},
            {"mode": "lld"},
        ):
            self.record = dict(record, **edit)
            self.prepare()
            self.reject("CPV|GNU|probe|response file|identity|output argument")
        self.info["target"] = TARGET + "0"
        save(self.installed, self.info)
        self.reject("installed target")

    def test_fresh_draft_wrong_installed_metadata(self):
        package = self.info["packages"][0]
        fields = (
            "BINPKGMD5 CFLAGS CXXFLAGS INHERITED BUILD_ID BUILD_TIME SLOT CHOST USE LICENSE "
            "ebuild_sha256 build_environment_sha256 contents_sha256 repository EAPI LDFLAGS"
        )
        for key in fields.split():
            with self.subTest(field=key):
                self.info["packages"][0] = dict(package, **{key: "different"})
                self.prepare()
                self.reject(key)
        for value in (None, " ", "bindist", "test", "a? ( mirror )", "fetch"):
            self.info["packages"][0] = dict(package, RESTRICT=value)
            self.prepare()
            self.reject("RESTRICT")
        for key in ("BINPKGMD5", "USE", "LICENSE", "BUILD_TIME"):
            self.info["packages"][0] = {k: v for k, v in package.items() if k != key}
            self.prepare()
            self.reject(key)
        self.info["packages"].append(package)
        save(self.installed, self.info)
        self.reject("duplicate key")

    def test_conflicting_owner_or_missing_claim(self):
        claims = self.info["input_owners"]
        real, soname, _ = intl.library_paths(IDN)
        for wrong in (UNI, TARGET, IDN + "-r1"):
            claims[real] = wrong
            self.prepare()
            self.reject("owner")
        self.info["packages"][0]["cpv"] = IDN + "-r1"
        claims[soname] = IDN + "-r1"
        self.prepare()
        self.reject("owner")
        self.info["input_owners"] = {}
        self.prepare()
        self.reject("owner")

    def test_path_and_hash_controls_even_with_fresh_draft(self):
        item = self.items[IDN]
        for edit in (
            {"path": "/tmp/libidn2.so.0"},
            {"path": "/evil/../usr/lib64/libidn2.so.0"},
            {"path": "/usr/lib64/libidn2.so.01"},
            {"path": "libidn2.so.0"},
            {"symlinks": []},
            {"symlinks": [{"link": item["path"], "target": "elsewhere"}]},
            {"real": "/usr/lib64/libidn2.so.0.4.1"},
            {"owner": UNI},
            {"size": item["size"] + 1},
            {"size": float(item["size"])},
            {"sha256": "b" * 64},
            {"error": ""},
            {"response_file": True},
            {"real_path": "/elsewhere"},
        ):
            with self.subTest(edit=edit):
                self.record["inputs"][1] = dict(item, **edit)
                self.prepare()
                self.reject("path|symlink|owner|size|input group")


PUBLIC = os.getenv("BIND35_PUBLIC")
MANIFESTS = {
    "pilot": intl.MANIFEST,
    "part-01": "ada3e2171c3707a2f11f320081b8528834a89ad2ab7bd20fae7740dce652450c",
    "part-02": "193708307afe64386a0da83dc1f9d62b75cfb70da3338694c6085518dfd965a2",
}


def public_input(entry):
    item = {k: entry[k] for k in ("path", "sha256", "size")}
    if entry["real_path"]:
        item["real"] = entry["real_path"]
    if links := parse(entry["symlinks"]):
        item["symlinks"] = links
    return item


def public_record(row):
    # Test-only projection. The private JSON bytes and depfile are unavailable.
    fields = (
        "argv0 args cwd flavor exit output output_kind output_size output_sha256 output_build_id"
    )
    record = {k: row[k] for k in fields.split()}
    record.update(inputs=[], response_files=[], env=parse(row["env"]), depfile=True)
    record["env"]["EBUILD_PHASE"] = row["ebuild_phase"]
    for i in row["inputs"]:
        record["response_files" if i["response_file"] else "inputs"].append(public_input(i))
    return record


@unittest.skipUnless(PUBLIC, "set BIND35_PUBLIC for pinned public data")
class Public(unittest.TestCase):
    def test_release_spellings(self):
        root = Path(PUBLIC).resolve()
        _, _, paths = bind.pinned(root / "stage")
        index = root / "release/invocations.parquet"
        intl.base.verify(index, "0034a69853a423494e2bcf6a69b27b3cbd75790d293f93db39f4fdecb870fbd5")
        counts = Counter()
        owners = pa.array([IDN, UNI])
        # Exercise real spellings, including GCC's ../.. and Linux's leading //.
        for batch in pq.ParquetFile(index).iter_batches(columns=["inputs"], batch_size=2048):
            inputs = pc.list_flatten(batch.column(0))
            selected = pc.is_in(inputs.field("owner"), value_set=owners)
            for entry in pc.filter(inputs, selected).to_pylist():
                owner = entry["owner"]
                hit = bind.library(public_input(entry), owner, {entry["path"]: owner}, paths)
                self.assertEqual(hit["path"], entry["path"])
                counts[owner] += 1
        self.assertEqual(counts, {IDN: 1680, UNI: 1943})

    def inventory(self, root, evidence, paths):
        # Independently walk every VDB claim, including the directory links.
        tar = root / "inputs/base.tar"
        intl.base.verify(tar, evidence["base_tar_sha256"])
        fields = [
            "BINPKGMD5",
            "CFLAGS",
            "CXXFLAGS",
            "LDFLAGS",
            "INHERITED",
            "LICENSE",
            "USE",
            "BUILD_ID",
            "BUILD_TIME",
            "SLOT",
            "CHOST",
            "EAPI",
            "repository",
            "RESTRICT",
        ]
        installed, claims = [], {}
        with tarfile.open(tar) as archive:
            base = owner_paths.Base(archive)
            for owner in (IDN, UNI):
                row = {"cpv": owner}
                for field in fields:
                    member = base.members.get(f"/var/db/pkg/{owner}/{field}")
                    if member:
                        row[field] = archive.extractfile(member).read().decode().strip()
                self.assertEqual(row.keys(), {"cpv", *fields} - {"RESTRICT"})
                installed.append(row)
            for name, item in paths.items():
                owner = item["owner"]
                for prefix in ("/usr/lib64/", "//usr/lib64/", "/lib64/", bind.GCC_LIB64):
                    path = prefix + Path(name).name
                    probe = base.inspect(path)
                    self.assertFalse(probe["issues"])
                    self.assertEqual(probe["base_owner"], owner)
                    self.assertEqual(
                        probe["claims"][0]["contents_sha256"],
                        evidence["builds"][owner]["contents_sha256"],
                    )
                    claims[path] = owner
                    entry = {k: probe[k] for k in ("path", "real", "symlinks")}
                    entry.update(probe["base"])
                    hit = bind.library(entry, owner, claims, paths)
                    self.assertEqual(hit["installed_path"], name)
        self.assertEqual(len(claims), 24)
        return installed, claims

    def verify_part(self, folder, evidence, recipes):
        sums = intl.manifest(folder / "SHA256SUMS", MANIFESTS[folder.name])
        for name in (
            "packages.parquet",
            "invocations.parquet",
            "objects.parquet",
            "recipes.json",
            "provenance.json",
        ):
            intl.base.verify(folder / name, sums[name])
        provenance = read(folder / "provenance.json")
        self.assertEqual(provenance["base_tar_sha256"], evidence["base_tar_sha256"])
        self.assertEqual(provenance["sources"], evidence["sources"])
        if folder.name != "pilot":
            rows = {r["cpv"]: r for r in read(folder / "recipes.json")}
            for owner in (IDN, UNI):
                recipe, other = recipes[owner], rows[owner]
                self.assertEqual(recipe["flags"]["USE"], other["use"])
                self.assertEqual(recipe["flags"]["LICENSE"], other["license"])
                self.assertEqual(recipe["ebuild_sha256"], other["installed_ebuild_sha256"])
                self.assertEqual(
                    recipe["build_environment_sha256"], other["build_environment_sha256"]
                )
                self.assertEqual(recipe["archives"][0]["sha256"], other["archives"][0]["sha256"])

    def project(self, root, captures, evidence, recipes, installed, claims):
        targets, controls, expected = {}, [], {IDN: [], UNI: []}
        for part in MANIFESTS:
            folder = root / part
            self.verify_part(folder, evidence, recipes)
            objects = {
                r["sha256"]: r for r in pq.read_table(folder / "objects.parquet").to_pylist()
            }
            pkgs = {r["cpv"]: r for r in pq.read_table(folder / "packages.parquet").to_pylist()}
            count = 0
            for case in pq.read_table(folder / "invocations.parquet").to_pylist():
                cpv = case["cpv"]
                owners = {i["owner"] for i in case["inputs"]} & {IDN, UNI}
                if part == "pilot":
                    self.assertFalse(owners)
                    controls.append(cpv)
                elif not owners:
                    continue
                else:
                    self.assertEqual(owners, {IDN, UNI})
                count += 1
                dest = captures / cpv.replace("/", "__")
                record = public_record(case)
                filename = case["case_id"] + ".json"
                digest = save(dest / "records/links-bfd" / filename, record)
                # Public indexes can omit details of the original link. Select by
                # the recomputed fixture ID, never by a published ID or filename.
                cid = review.dataset.case_id(record)
                self.assertEqual(cid == case["case_id"], part == "pilot")
                for item in case["inputs"]:
                    if item["owner"] in expected:
                        obj = objects[item["sha256"]]
                        self.assertEqual(obj["owners"], [item["owner"]])
                        self.assertEqual(obj["size"], item["size"])
                        self.assertTrue(obj["release_match"])
                        expected[item["owner"]].append(
                            (cpv, digest, cid, case["output_sha256"], item["path"], item["sha256"])
                        )
                if cpv in targets:
                    continue
                pkg = pkgs[cpv]
                flags = {
                    k.upper(): pkg[k] for k in ("cflags", "cxxflags", "license", "use", "restrict")
                }
                targets[cpv] = {"cpv": cpv, "effective": flags}
                save(dest / "effective.json", flags)
                (dest / "status").write_text(str(pkg["bfd_exit"]))
                save(
                    dest / "records/installed.json",
                    {"target": cpv, "packages": installed, "input_owners": claims},
                )
            self.assertEqual(count, {"pilot": 2, "part-01": 14, "part-02": 10}[part])
        return targets, controls, expected

    def test_debug_cases(self):
        root = Path(PUBLIC).resolve()
        stage = root / "stage"
        evidence, recipes, paths = bind.pinned(stage)
        installed, claims = self.inventory(root, evidence, paths)

        with tempfile.TemporaryDirectory() as tmp:
            private = Path(tmp)
            args = Namespace(
                work=stage,
                captures=private / "recaptured",
                draft=private / "draft.json",
                candidates=private / "selected.csv",
                store=root / "release/store",
                out=private / "bound",
            )
            targets, controls, expected = self.project(
                root, args.captures, evidence, recipes, installed, claims
            )
            objects = root / "release/objects.parquet"
            intl.base.verify(
                objects, "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42"
            )
            subprocess.run(
                [
                    sys.executable,
                    "-B",
                    review.__file__,
                    "--captures",
                    args.captures,
                    "--release-objects",
                    objects,
                    "--out",
                    args.draft,
                    *(arg for cpv in targets for arg in ("--cpv", cpv)),
                ],
                check=True,
            )
            draft = read(args.draft)
            rows = candidates(draft, targets)
            self.assertEqual(len(rows), 26)
            target, _, digest, name, output = next(r for r in rows if r[0] not in controls)
            select(args.candidates, [[target, Path(name).stem, digest, name, output]])
            with self.assertRaisesRegex(ValueError, "candidate identity mismatch"):
                bind.bind(args)
            self.assertFalse(args.out.exists())
            select(args.candidates, rows)
            command = [sys.executable, "-B", bind.__file__]
            for key in ("work", "captures", "draft", "candidates", "store"):
                command += ["--" + key, getattr(args, key)]
            subprocess.run([*command, "--out", args.out], check=True)
            data = read(args.out / "evidence.json")
            self.assertEqual(set(data["owners"]), {IDN, UNI})
            self.assertTrue(data["snapshot_checked"])
            report = notice_review(args, list(targets.values()), {})
            self.assertTrue(report["issues"])  # No target or other shared notices supplied.
            for owner in (IDN, UNI):
                binding = data["bindings"][owner]
                self.assertEqual(len(binding["uses"]), 24)
                keys = ("target", "capture_sha256", "case_id", "output_sha256", "path", "sha256")
                self.assertCountEqual(
                    [tuple(use[k] for k in keys) for use in binding["uses"]], expected[owner]
                )
                self.assertEqual(len(binding["observations"]), 4)
                self.assertTrue(
                    all(o["stored_zst_sha256"] for o in binding["observations"].values())
                )
                self.assertNotIn(owner, report["uncovered"])
                self.assertFalse(report["owners"][owner]["redistributable"])
                self.assertIn("notices/" + owner.replace("/", "__") + ".txt", report["files"])
            select(args.candidates, candidates(draft, controls))
            out = private / "controls"
            result = subprocess.run([*command, "--out", out], check=False)
            self.assertEqual(result.returncode, 1)
            self.assertEqual(read(out / "evidence.json")["owners"], {})
            self.assertFalse(read(out / "evidence.json")["snapshot_checked"])
            self.assertEqual(len(read(out / "gaps.json")["unmatched"]), 2)


if __name__ == "__main__":
    unittest.main()
