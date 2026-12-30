"""Run directly. See binding35.md for the optional caches and local rebuild."""

import bz2
import csv
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import pyarrow.parquet as pq
import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_notices
import review_owners
from review_owners import sha
from shared_inputs.Numa import bind35, extract
from shared_inputs.Numa.extract import CPV, LIB, LINKS, REAL

TARGET = "app-test/client-1.2-r1"
OTHER = "app-test/other-2"
FLAGS = {"LICENSE": "MIT", "USE": "test", "RESTRICT": ""}
INSTALLED = {
    "cpv": CPV,
    "BUILD_ID": "7",
    "LICENSE": "GPL-2",
    "RESTRICT": "",
    "USE": "abi_x86_64 amd64 elibc_glibc kernel_linux",
}
PUBLIC = os.getenv("NUMA_FIXTURE")
PILOT = os.getenv("NUMA_PILOT")
DEBUG = os.getenv("NUMA_DEBUG")
REBUILD = os.getenv("NUMA_REBUILD")
IRQ = "sys-apps/irqbalance-1.9.5"


def save(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(obj, indent=2) + "\n", encoding="utf-8")
    return path


def load(path):
    return review_owners.parse(path.read_bytes())


def library(path):
    return {
        "path": path,
        "real": REAL,
        "sha256": LIB,
        "size": 59904,
        "symlinks": [{"link": path, "target": "libnuma.so.1.0.0"}],
    }


def record(target=TARGET):
    return {
        "argv0": "ld",
        "args": ["-o", "a,b", "app.o", "@args", "-lnuma"],
        "cwd": "/var/tmp/portage/" + target + "/work",
        "output": "a,b",
        "flavor": "bfd",
        "depfile": True,
        "exit": 0,
        "output_kind": "dyn",
        "output_size": 42,
        "output_sha256": "a" * 64,
        "stderr": "omit this diagnostic",
        "inputs": [{"path": "app.o", "size": 5, "sha256": "b" * 64}, library(LINKS[0])],
        "response_files": [{"path": "args", "size": 6, "sha256": "c" * 64}],
    }


class Fixture(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.captures = self.root / "recaptured"
        self.draft = self.root / "draft.json"
        self.csv = self.root / "candidates.csv"
        self.out = self.root / "bound"
        self.work = self.root / "work"

    def capture(self, target=TARGET, raw=None, pkg=INSTALLED, flags=FLAGS):
        folder = self.captures / target.replace("/", "__")
        save(folder / "effective.json", flags)
        (folder / "status").write_text("0\n")
        self.inst = save(
            folder / "records/installed.json",
            {
                "target": target,
                "packages": [pkg] if pkg else [],
                "input_owners": {k: CPV for k in [*LINKS, REAL]} if pkg else {},
            },
        )
        self.link = save(folder / "records/links-bfd/1.json", raw or record(target))
        return folder

    def write_csv(self, rows):
        with self.csv.open("w", newline="", encoding="utf-8") as stream:
            writer = csv.writer(stream)
            writer.writerow(bind35.HEADER)
            writer.writerows(rows)

    def select(self, targets=(TARGET,), matches=(LIB,)):
        draft, inventory = review_owners.scan(self.captures, targets)
        draft["release_matches"] = list(matches)
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.draft, draft)
        return self.from_draft(draft)

    def from_draft(self, draft):
        rows = [
            [target, case["case_id"], digest, case["record"], case["output"]]
            for target, pkg in draft["packages"].items()
            for digest, case in pkg["candidates"].items()
        ]
        self.write_csv(rows)
        return rows

    def bind(self, status=0, **kwargs):
        self.assertEqual(
            bind35.bind(
                self.work, self.captures, self.draft, self.csv, self.out, **kwargs
            ),
            status,
        )
        evidence = load(self.out / "evidence.json")
        gaps = load(self.out / "gaps.json")
        self.assertTrue(evidence["review_required"] and gaps["review_required"])
        self.assertFalse(evidence["packages"])
        self.assertEqual(evidence["snapshot"], load(self.draft)["snapshot"])
        self.assertEqual(evidence["candidates_sha256"], sha(self.csv.read_bytes()))
        self.assertFalse(gaps["redistributable"])
        self.assertNotIn('"approved"', json.dumps([gaps, evidence]))
        if not evidence["owners"]:
            self.assertFalse((self.out / "sources").exists())
            self.assertEqual(load(self.out / "base-recipes.json"), [])
        else:
            self.assertEqual(set(evidence["owners"]), {CPV})
            self.assertIs(evidence["owners"][CPV]["redistributable"], False)
        return evidence["owners"], gaps

    def review(self):
        # Test-only reviewer lookup. The binder itself supplies no selection.
        evidence = load(self.out / "evidence.json")
        (digest,) = load(self.draft)["packages"][TARGET]["candidates"]
        owners = load(self.draft)["packages"][TARGET]["candidates"][digest][
            "input_owners"
        ]
        evidence["packages"][TARGET] = {"approved": {digest: {"input_owners": owners}}}
        return review_notices.review(
            SimpleNamespace(
                recipes=save(
                    self.root / "target.json", [{"cpv": TARGET, "effective": FLAGS}]
                ),
                base_recipes=self.out / "base-recipes.json",
                captures=self.captures,
                sources=self.out / "sources",
                public_part=None,
                out=self.root / "stage",
                evidence=save(self.root / "combined.json", evidence),
            )
        )


class Offline(Fixture):
    def setUp(self):
        super().setUp()
        self.folder = self.capture()
        self.rows = self.select()
        # Small local substitutes exercise the production hash checks. The CLI
        # has no pin overrides. Public tests below use untouched extractor output.
        entries = []
        for path in LINKS:
            item = library(path)
            item["real_path"] = item.pop("real")
            item["symlinks"] = json.dumps(item["symlinks"])
            entries.append(dict(item, owner=CPV, response_file=False))
        save(
            self.work / "mapping.json",
            {
                "owner": CPV,
                "inputs": entries,
                "sources": "test",
                "tree": "test",
                "patch": {},
                "objects": [],
            },
        )
        save(
            self.work / "base-recipes.json",
            [
                {
                    "cpv": CPV,
                    "flags": {
                        **{k: INSTALLED[k] for k in ("USE", "BUILD_ID", "LICENSE")},
                        "CFLAGS": "-O2",
                        "CXXFLAGS": "-O2",
                        "INHERITED": "autotools",
                    },
                    "ebuild_sha256": "1" * 64,
                    "build_environment_sha256": "2" * 64,
                }
            ],
        )
        self.notice = self.work / "Numa/test"
        self.notice.parent.mkdir()
        self.notice.write_bytes(b"Copyright example")
        ref = {"path": "Numa/test", "sha256": sha(self.notice.read_bytes())}
        save(
            self.work / "evidence.json",
            {
                "packages": {},
                "owners": {
                    CPV: {
                        "license": "GPL-2",
                        "restrict": "",
                        "upstream": [ref],
                        "texts": {"GPL-2": ref},
                        "exceptions": ["check SGI"],
                    }
                },
            },
        )
        pins = {name: sha((self.work / name).read_bytes()) for name in bind35.PINS}
        self.enterContext(patch.object(bind35, "PINS", pins))

    def reject(self, reason):
        with self.assertRaisesRegex(ValueError, reason):
            self.bind()
        self.assertFalse(self.out.exists())

    def test_only_selected_records_and_no_partial_owner(self):
        raw = record()
        raw["inputs"].append(library(LINKS[1]))
        save(self.link, raw)
        # An unselected candidate with other bytes cannot contribute.
        save(
            self.link.with_name("2.json"),
            dict(
                raw,
                args=["-o", "bad"],
                output="bad",
                inputs=[dict(library(LINKS[0]), sha256="9" * 64)],
                response_files=[],
            ),
        )
        rows = self.select()
        self.write_csv(rows[:1])
        entries, gaps = self.bind()
        self.assertEqual(entries[CPV]["restrict"], "")
        self.assertEqual(entries[CPV]["exceptions"], ["check SGI"])
        self.assertEqual([u["path"] for u in gaps["uses"]], LINKS)
        self.assertEqual(
            {u["capture_sha256"] for u in gaps["uses"]}, {sha(self.link.read_bytes())}
        )
        self.assertTrue(gaps["snapshot_checked"])
        self.assertFalse(gaps["targets"][TARGET]["store_checked"])
        self.assertTrue(any("metadata only" in w for w in gaps["warnings"]))
        self.assertTrue(any("response expansion" in w for w in gaps["warnings"]))
        self.assertNotIn("omit this diagnostic", json.dumps(gaps))
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        self.assertTrue(
            all(
                p.stat().st_mode & 0o777 == 0o600
                for p in self.out.rglob("*")
                if p.is_file()
            )
        )
        self.write_csv(rows)
        self.out = self.root / "both"
        self.assertFalse(self.bind(1)[0])
        self.assertEqual(len(load(self.out / "gaps.json")["uses"]), 3)

        self.write_csv(rows[:1])
        self.link.with_name("2.json").unlink()
        self.out = self.root / "export"
        exported, gaps = self.bind()
        self.assertEqual(exported, entries)
        self.assertTrue(gaps["snapshot_checked"])

    def test_missing_restrict_stays_unknown(self):
        inst = load(self.inst)
        del inst["packages"][0]["RESTRICT"]
        save(self.inst, inst)
        self.select()
        entries, gaps = self.bind(1)
        self.assertNotIn("restrict", entries[CPV])
        self.assertIn("RESTRICT", gaps["targets"][TARGET]["installed"]["missing"])
        result = self.review()
        self.assertIn(f"{CPV}: unknown RESTRICT", result["issues"])
        self.assertEqual(
            result["uncovered"][CPV], [[TARGET, self.rows[0][2], "inputs", LINKS[0]]]
        )
        self.assertEqual(result["uncovered"], gaps["uncovered"])

    def test_wrong_or_missing_installed_fields(self):
        for i, (key, value) in enumerate(
            [
                ("BUILD_ID", "8"),
                ("BUILD_ID", 7),
                ("BUILD_TIME", "1797420440"),
                ("BINPKGMD5", "0" * 32),
                ("SLOT", "1"),
                ("CHOST", "i686-pc-linux-gnu"),
                ("USE", INSTALLED["USE"] + " test"),
                ("LICENSE", "LGPL-2.1"),
                ("RESTRICT", "test"),
                ("RESTRICT", "foo? ( mirror )"),
                ("RESTRICT", "bindist"),
                ("RESTRICT", "fetch"),
                ("RESTRICT", None),
                ("ebuild_sha256", "0" * 64),
                ("build_environment_sha256", "3" * 64),
                ("USE", None),
                ("LICENSE", None),
                ("BUILD_ID", None),
                ("LDFLAGS", "changed"),
                ("CFLAGS", "-O0"),
                ("CXXFLAGS", "-O0"),
                ("FFLAGS", "-O0"),
                ("INHERITED", "mismatch"),
            ]
        ):
            with self.subTest(key=key, value=value):
                pkg = {**INSTALLED, key: value}
                if value is None and key != "RESTRICT":
                    del pkg[key]
                self.capture(pkg=pkg)
                self.select()
                self.out = self.root / f"attempt{i}"
                entries, gaps = self.bind(1)
                self.assertFalse(entries)
                self.assertIn(key, gaps["targets"][TARGET]["installed"]["issues"][0])

    def test_path_and_bytes(self):
        for index, change in enumerate(
            [
                {"path": "/tmp/libnuma.so"},
                {"path": REAL},
                {"path": "//usr/lib64/libnuma.so"},
                {"path": "/usr/lib64/other/../libnuma.so"},
                {"sha256": "0" * 64},
                {"size": 1},
                {"real": None},
                {"real": "/tmp/libnuma.so.1.0.0"},
                {"symlinks": []},
                {"symlinks": [{"link": LINKS[0], "target": REAL}]},
                {"response_file": True},
                {"real_path": "/other"},
            ]
        ):
            with self.subTest(change=change):
                raw = record()
                raw["inputs"][1].update(change)
                save(self.link, raw)
                self.select()
                self.out = self.root / f"attempt{index}"
                entries, gaps = self.bind(1)
                self.assertFalse(entries)
                self.assertTrue(gaps["uses"][0]["issues"])

    def test_repeated_path_and_response(self):
        raw = record()
        raw["inputs"].append(dict(library(LINKS[0]), size=0))
        raw["response_files"].append(library(LINKS[0]))
        raw["args"].append("@" + LINKS[0])
        save(self.link, raw)
        self.select()
        entries, gaps = self.bind(1)
        self.assertFalse(entries)
        uses = gaps["uses"]
        self.assertEqual(
            [(u["group"], u["index"]) for u in uses],
            [("inputs", 1), ("inputs", 2), ("response_files", 1)],
        )
        self.assertEqual(uses[1]["issues"], ["size mismatch"])
        self.assertIn("response file", uses[2]["issues"][0])

    def test_owner_needs_installed_evidence(self):
        other = CPV + "-r1"
        for i, claims in enumerate(
            [{}, {LINKS[0]: other}, {LINKS[0]: CPV, REAL: other}]
        ):
            inst = load(self.inst)
            inst.update(
                input_owners=claims, packages=[INSTALLED, dict(INSTALLED, cpv=other)]
            )
            save(self.inst, inst)
            self.select()
            self.out = self.root / f"attempt{i}"
            entries, gaps = self.bind(1)
            self.assertFalse(entries)
            self.assertIn("expected exact installed owner", gaps["uses"][0]["issues"])

    def test_conflicting_owner_on_unmapped_input_blocks_whole_owner(self):
        inst = load(self.inst)
        inst["input_owners"]["/opt/conflicting"] = CPV
        inst["input_owners"]["/opt/real"] = OTHER
        inst["packages"].append({"cpv": OTHER})
        save(self.inst, inst)
        raw = record()
        raw["inputs"].append(
            {
                "path": "/opt/conflicting",
                "real": "/opt/real",
                "size": 42,
                "sha256": "d" * 64,
            }
        )
        save(self.link, raw)
        self.select()
        entries, gaps = self.bind(1)
        self.assertFalse(entries)
        self.assertEqual(gaps["uses"][0]["issues"], [])
        self.assertEqual(gaps["uses"][1]["proof"]["issue"], "conflict")
        self.assertIn("unmapped path", gaps["uses"][1]["issues"])
        self.assertIn(CPV, gaps["uncovered"])
        self.assertIn("(unresolved)", gaps["uncovered"])

    def test_mixed_targets_and_subset(self):
        self.capture(OTHER, pkg=dict(INSTALLED, BUILD_ID="9"))
        rows = self.select((TARGET, OTHER))
        self.assertFalse(self.bind(1)[0])
        self.write_csv(rows[:1])
        (self.captures / OTHER.replace("/", "__")).rename(self.root / "elsewhere")
        self.out = self.root / "subset"
        entries, gaps = self.bind()
        self.assertIn(CPV, entries)
        self.assertFalse(gaps["snapshot_checked"])
        self.assertTrue(any("whole snapshot" in w for w in gaps["warnings"]))
        self.assertEqual(set(gaps["targets"]), {TARGET})
        draft = load(self.draft)
        draft["owners"][CPV]["redistributable"] = True
        save(self.draft, draft)
        self.out = self.root / "edited"
        self.reject("edited owner")

    def test_stale_or_edited(self):
        draft = load(self.draft)
        for path in [self.link, self.inst, self.folder / "effective.json"]:
            data = path.read_bytes()
            path.write_bytes(data + b"\n")
            self.reject("stale or edited")
            path.write_bytes(data)
        for key, value in [
            ("input_owners", {}),
            ("inputs", {}),
            ("role", "shipped"),
            ("owners_reviewed", True),
            ("evidence", {}),
        ]:
            changed = deepcopy(draft)
            changed["packages"][TARGET]["candidates"][self.rows[0][2]][key] = value
            save(self.draft, changed)
            self.reject("stale or edited")
        save(self.draft, dict(draft, snapshot="3" * 64))
        self.reject("snapshot")
        self.select(matches=())
        self.reject("release match")
        self.draft.write_text('{"packages": {}, "packages": {}}')
        self.reject("duplicate key")

    def test_capture_identity(self):
        for change, message in [
            ({"cwd": "/var/tmp/portage/" + TARGET + "0/work"}, "outside exact CPV"),
            ({"env": {"PF": "other-1"}}, "CPV mismatch"),
            ({"cpv": OTHER}, "CPV mismatch"),
            ({"case_id": "1" * 24}, "identity"),
            ({"args": ["-o", "different"], "response_files": []}, "output argument"),
            ({"response_files": []}, "response files"),
            ({"env": {"EBUILD_PHASE": "configure"}}, "configure probe"),
        ]:
            raw = dict(record(), **change)
            save(self.link, raw)
            self.select()
            self.reject(message)
        (self.folder / "status").write_text("1")
        self.reject("unsuccessful build")

    def test_invalid_csv(self):
        for i, value in enumerate(
            ["../outside-1", "a" * 24, "a" * 64, "../1.json", "wrong"]
        ):
            row = self.rows[0].copy()
            row[i] = value
            self.write_csv([row])
            self.reject("invalid identity|selected identity|SHA-256")
        self.write_csv(self.rows * 2)
        self.reject("duplicate selection")
        self.write_csv([])
        self.reject("empty selection")
        self.csv.write_text("cpv,record\n")
        self.reject("expected cpv")

    def test_pins_and_paths(self):
        for path in [self.notice, *(self.work / k for k in bind35.PINS)]:
            data = path.read_bytes()
            path.write_bytes(data + b"\n")
            self.reject("SHA-256")
            path.write_bytes(data)
        duplicate = self.link.with_name("copy.json")
        shutil.copyfile(self.link, duplicate)
        self.reject("duplicate capture")
        duplicate.unlink()
        duplicate.symlink_to(self.link)
        self.reject("unsafe file")
        duplicate.unlink()
        self.out = self.work / "nested"
        self.reject("inside input")
        self.out = self.root / "existing"
        self.out.mkdir()
        with self.assertRaisesRegex(ValueError, "destination exists"):
            self.bind()

    def test_status_and_store_presence(self):
        (self.folder / "status").unlink()
        entries, gaps = self.bind()
        self.assertTrue(entries)
        self.assertFalse(gaps["targets"][TARGET]["status_checked"])
        self.assertTrue(any("no build status" in w for w in gaps["warnings"]))
        self.out = self.root / "missing-store"
        missing = self.root / "empty"
        missing.mkdir()
        with self.assertRaises(FileNotFoundError):
            self.bind(store=missing)
        self.assertFalse(self.out.exists())

    def test_corrupt_store(self):
        directory = self.folder / "store" / LIB[:2]
        directory.mkdir(parents=True)
        (directory / (LIB + ".zst")).write_bytes(
            zstandard.ZstdCompressor().compress(bytes(59904))
        )
        self.reject("store bytes")


def projected(row):
    # Public rows lack original JSON bytes and depfile status. Recompute a
    # fresh identifier for each temporary test record, preserving its inputs.
    raw = {
        k: row[k]
        for k in (
            "argv0",
            "args",
            "cwd",
            "output",
            "flavor",
            "exit",
            "output_kind",
            "output_sha256",
            "output_size",
        )
    }
    raw.update(
        inputs=[], response_files=[], depfile=True, env=json.loads(row["env"] or "{}")
    )
    for item in row["inputs"]:
        entry = {k: item[k] for k in ("path", "size", "sha256")}
        if item["real_path"]:
            entry["real"] = item["real_path"]
        if links := json.loads(item["symlinks"]):
            entry["symlinks"] = links
        raw["response_files" if item["response_file"] else "inputs"].append(entry)
    return raw


@unittest.skipUnless(PUBLIC, "set NUMA_FIXTURE to fetch.sh output")
class Pinned(Fixture):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.public = Path(PUBLIC)
        cls.extraction = Path(tmp.name) / "extracted"
        extract.extract(cls.public, cls.extraction)

    def setUp(self):
        super().setUp()
        self.work = self.extraction
        self.store = self.root / "store"
        (self.store / LIB[:2]).mkdir(parents=True)
        shutil.copyfile(self.public / "lib.zst", self.store / LIB[:2] / (LIB + ".zst"))

    def ownership(self, targets):
        subprocess.run(
            [
                sys.executable,
                "-B",
                bind35.DEBUG / "review_owners.py",
                "--captures",
                self.captures,
                "--release-objects",
                self.public / "root-objects.parquet",
                "--out",
                self.draft,
                *(s for t in targets for s in ("--cpv", t)),
            ],
            check=True,
        )
        return self.from_draft(load(self.draft))

    def test_real_outputs_and_cli(self):
        recipe, owner, mapping, paths, texts = bind35.public(self.work)
        self.assertEqual(len(texts), 11)
        self.assertEqual(len(mapping["inputs"]), 277)
        self.assertEqual(set(paths), {*LINKS, bind35.GCC_ALIAS})
        self.assertEqual(recipe["flags"]["BUILD_ID"], "7")
        archive = zstandard.ZstdDecompressor().decompress(
            (self.public / "dep.zst").read_bytes(), max_output_size=112640
        )
        self.assertEqual(sha(archive), extract.DEP)
        fields = dict(bind35.BUILD)
        self.assertEqual(
            hashlib.md5(archive, usedforsecurity=False).hexdigest(),
            fields.pop("BINPKGMD5"),
        )
        meta = extract.unpack(archive, extract.PF + "-7/", ["metadata.tar.xz"])
        captured = extract.unpack(
            meta["metadata.tar.xz"], "metadata/", [*fields, "environment.bz2"]
        )
        env = bz2.decompress(captured.pop("environment.bz2"))
        self.assertIn(
            f'declare -x FFLAGS="{recipe["flags"]["CFLAGS"]}"'.encode(),
            env.splitlines(),
        )
        self.assertEqual({k: v.decode().strip() for k, v in captured.items()}, fields)
        consumers = {r["consumer"] for r in mapping["inputs"]}
        rows = pq.read_table(
            self.public / "root-packages.parquet",
            columns=["cpv", "dependencies"],
            filters=[("cpv", "in", sorted(consumers | {CPV}))],
        ).to_pylist()
        self.assertEqual(len(rows), 13)
        for row in rows:
            dep = dict(json.loads(row["dependencies"]))[CPV]
            if row["cpv"] == CPV:
                self.assertNotEqual(dep["BUILD_TIME"], fields["BUILD_TIME"])
            else:
                self.assertEqual(
                    dep, {k: {**bind35.BUILD, **recipe["flags"]}[k] for k in dep}
                )

        # Explicit restriction is a positive control, not a VDB observation.
        self.capture(pkg=dict(recipe["flags"], cpv=CPV, RESTRICT=owner["restrict"]))
        self.ownership([TARGET])
        subprocess.run(
            [
                sys.executable,
                "-B",
                Path(bind35.__file__),
                "--work",
                self.work,
                "--captures",
                self.captures,
                "--draft",
                self.draft,
                "--candidates",
                self.csv,
                "--store",
                self.store,
                "--out",
                self.out,
            ],
            check=True,
        )
        self.assertTrue(
            load(self.out / "gaps.json")["targets"][TARGET]["store_checked"]
        )
        self.assertEqual(load(self.out / "base-recipes.json"), [recipe])
        self.assertEqual(load(self.out / "evidence.json")["packages"], {})
        result = self.review()
        self.assertEqual(set(result["uncovered"]), {TARGET})
        self.assertIs(result["owners"][CPV]["redistributable"], False)
        self.assertEqual(len(result["owners"][CPV]["notices"]), 3)
        notice = (
            self.root / "stage/notices/sys-process__numactl-2.0.19.txt"
        ).read_bytes()
        self.assertIn(
            b"SGI publishes it under the terms of the GNU General Public License, v2",
            notice,
        )
        self.assertIn(b"Copyright 2010 Intel Corporation", notice)
        self.assertTrue(any("relinking" in text for text in result["warnings"]))

    @unittest.skipUnless(PILOT, "set NUMA_PILOT to the complete pinned part")
    def test_pilot_does_not_select_numa(self):
        import validate

        pilot = Path(PILOT)
        summary = validate.validate(
            pilot,
            "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd",
            self.public / "src-sources.parquet",
            self.public / "root-objects.parquet",
        )
        self.assertEqual(summary["cases"], 2)
        targets = {r["cpv"]: r["effective"] for r in load(pilot / "recipes.json")}
        for row in validate.table(pilot, "invocations"):
            self.capture(row["cpv"], projected(row), None, targets[row["cpv"]])
        self.ownership(targets)
        entries, gaps = self.bind(1)
        self.assertFalse(entries or gaps["uses"])
        self.assertEqual(sum(map(len, gaps["uncovered"].values())), 38)
        self.assertIn("no selected libnuma input", gaps["issues"])

    def shard(self, name, digest):
        part = Path(DEBUG) / name
        manifest = (part / "SHA256SUMS").read_bytes()
        self.assertEqual(sha(manifest), digest)
        hashes = {
            p: h
            for h, p in (line.split("  ", 1) for line in manifest.decode().splitlines())
        }
        for filename in ["invocations.parquet", "recipes.json"]:
            self.assertEqual(sha((part / filename).read_bytes()), hashes[filename])
        recipes = {r["cpv"]: r for r in load(part / "recipes.json")}
        return recipes, pq.read_table(part / "invocations.parquet").to_pylist()

    @unittest.skipUnless(
        REBUILD and DEBUG, "set NUMA_REBUILD and NUMA_DEBUG for a real capture"
    )
    def test_rebuilt_irqbalance(self):
        # A new, local source build. Rescan the actual VDB and capture files
        # with no substituted metadata, release IDs or public store objects.
        _, links = self.shard(bind35.GCC_PART, bind35.GCC_MANIFEST)
        (published,) = [link for link in links if link["cpv"] == IRQ]
        self.captures = Path(REBUILD)
        (row,) = self.ownership([IRQ])
        self.assertEqual(row[1], published["case_id"])
        entries, gaps = self.bind(1)
        (use,) = gaps["uses"]
        self.assertEqual(use["path"], bind35.GCC_ALIAS)
        self.assertFalse(use["issues"])
        target = gaps["targets"][IRQ]
        self.assertTrue(
            gaps["snapshot_checked"]
            and target["store_checked"]
            and target["status_checked"]
        )
        self.assertEqual(
            target["records"][row[2]]["output_sha256"], published["output_sha256"]
        )
        self.assertEqual(
            target["installed"]["fields"]["BINPKGMD5"], bind35.BUILD["BINPKGMD5"]
        )
        self.assertNotIn("restrict", entries[CPV])
        self.assertEqual(
            gaps["issues"], ["missing installed RESTRICT, verify independently"]
        )
        raw = load(
            self.captures / IRQ.replace("/", "__") / "records/links-bfd" / row[3]
        )
        self.assertFalse(raw["response_files"])
        self.assertEqual(
            [(i["path"], i["sha256"], i["size"]) for i in raw["inputs"]],
            [(i["path"], i["sha256"], i["size"]) for i in published["inputs"]],
        )

    @unittest.skipUnless(DEBUG, "set NUMA_DEBUG to the public corpus root")
    def test_debug_inputs(self):
        parts = {
            bind35.GCC_PART: bind35.GCC_MANIFEST,
            "gentoo-debug/recovery-20261229/w020/part-02": "796d9f6003a2da95f5d0be241d7a1eb2d0bff3a9519808079edf66f5fe03db36",
            "gentoo-debug/recovery-20261229-b/w006/part-02": "29cc2afb8c58a108e99c2eb2d18061a393d929a523dcd5576306e9f87dc1fb6c",
            "gentoo-debug/wave-20261228-c/g04": "a1d43b5e719efae9215eb860f65ecd7b07bfac1c323fc6472548d5755afe6a26",
            "gentoo-debug/wave-20261228/g22": "2d15106995387b5a4084d3f0e254e09d4273c2080ee01b8d16046e6cd6d86685",
        }
        (recipe,) = load(self.work / "base-recipes.json")
        folders = {}
        for name, digest in parts.items():
            recipes, links = self.shard(name, digest)
            dep = recipes[CPV]
            # Project only the published fields for this shard. collect.py
            # omits missing fields. A null recipe restriction stays unknown.
            installed = {k: v for k, v in dep.get("flags", {}).items() if v is not None}
            installed.update(cpv=CPV, LICENSE=dep["license"])
            if "use" in dep:
                installed["USE"] = dep["use"]
            if "ebuild_sha256" in dep:
                installed["ebuild_sha256"] = dep["ebuild_sha256"]
            if "binary" in dep:
                self.assertEqual(dep["binary"]["sha256"], extract.DEP)
            if name == bind35.GCC_PART:
                self.assertEqual(dep["object"]["sha256"], extract.DEP)
                self.assertEqual(dep["build_id"], recipe["flags"]["BUILD_ID"])
                self.assertEqual(dep["targets"], [IRQ])
                installed["BUILD_ID"] = dep["build_id"]
            for i, row in enumerate(links):
                hits = [inp for inp in row["inputs"] if "libnuma.so" in inp["path"]]
                if not hits:
                    continue
                self.assertEqual([i["owner"] for i in hits], [CPV])
                target = row["cpv"]
                if target not in folders:
                    info = recipes[target]
                    folders[target] = self.capture(
                        target,
                        projected(row),
                        None if target == CPV else installed,
                        {"LICENSE": info["license"]},
                    )
                else:
                    save(
                        folders[target] / f"records/links-bfd/link-{i}.json",
                        projected(row),
                    )

        rows = self.ownership(folders)
        self.write_csv([r for r in rows if r[0] != CPV])
        entries, gaps = self.bind(1, store=self.store)
        self.assertFalse(entries)
        self.assertEqual(len(gaps["targets"]), 4)
        for target, info in gaps["targets"].items():
            self.assertEqual(
                info["installed"]["issues"],
                [] if target == IRQ else ["missing BUILD_ID"],
            )
        self.assertCountEqual(
            [u["path"] for u in gaps["uses"]], [bind35.GCC_ALIAS] * 5 + [LINKS[1]]
        )
        self.assertTrue(
            all(not u["issues"] and u["sha256"] == LIB for u in gaps["uses"])
        )
        self.assertTrue(all(t["store_checked"] for t in gaps["targets"].values()))

        # Only the irqbalance part gives an explicit installed build ID.
        self.write_csv([r for r in rows if r[0] == IRQ])
        self.out = self.root / "irqbalance"
        entries, gaps = self.bind(1, store=self.store)
        self.assertNotIn("restrict", entries[CPV])
        self.assertEqual(
            gaps["issues"], ["missing installed RESTRICT, verify independently"]
        )
        self.assertEqual(gaps["gcc_alias"]["manifest_sha256"], parts[bind35.GCC_PART])

        # Same CPV, build-local library. Its five uses cannot reuse the owner.
        self.write_csv([r for r in rows if r[0] == CPV])
        self.out = self.root / "self"
        entries, gaps = self.bind(1)
        self.assertFalse(entries)
        self.assertTrue(any("selected numactl target" in i for i in gaps["issues"]))
        self.assertEqual(
            sum(u["path"] == "./.libs/libnuma.so" for u in gaps["uses"]), 5
        )
        self.assertTrue(all(u["issues"] for u in gaps["uses"]))


if __name__ == "__main__":
    unittest.main()
