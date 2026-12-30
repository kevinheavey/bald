"""Offline JoinCompress checks. See binding35.md for the public fixture."""

import csv
import hashlib
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from argparse import Namespace
from contextlib import redirect_stderr
from pathlib import Path
from unittest.mock import patch

import bind35 as bind
import extract
import pyarrow.compute as pc
import pyarrow.parquet as pq
import zstandard
from extract import LZ4, ZSTD

TARGET = "test/consumer-1-r1"
OTHER = "test/other-1"
DEBUG = Path(__file__).resolve().parents[2]
FLAGS = {"LICENSE": "MIT", "USE": "amd64", "RESTRICT": ""}
ZSTD32 = "c0ba2bd5fc85763b6dacb25571b3a737729cca66bcc2b638966247468c906ab5"


def save(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    return bind.sha(path.read_bytes())


def load(path):
    return json.loads(path.read_bytes())


def record(target, inputs, output="example,one"):
    category, pf = target.split("/")
    return {
        "argv0": "ld",
        "args": ["-o", output, "@./args"],
        "cwd": f"/var/tmp/portage/{target}/work",
        "env": {"CATEGORY": category, "PF": pf, "EBUILD_PHASE": "compile"},
        "output": output,
        "output_size": 13,
        "output_kind": "exec",
        "output_sha256": "a" * 64,
        "flavor": "bfd",
        "depfile": True,
        "exit": 0,
        "inputs": [{"path": "one.o", "sha256": "b" * 64, "size": 8}, *inputs],
        "response_files": [{"path": "./args", "sha256": "c" * 64, "size": 4}],
    }


def capture(root, target, packages, mapping, raw, effective=FLAGS):
    folder = root / target.replace("/", "__")
    links = folder / "records/links-bfd"
    links.mkdir(parents=True)
    (folder / "status").write_text("0\n")
    save(folder / "effective.json", effective)
    save(
        folder / "records/installed.json",
        {
            "target": target,
            "packages": packages,
            "input_owners": mapping,
        },
    )
    save(links / "one.json", raw)
    return folder


def rows(draft):
    return [
        [cpv, c["case_id"], digest, c["record"], c["output"]]
        for cpv, package in draft["packages"].items()
        for digest, c in package["candidates"].items()
    ]


class Batch(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = self.root = Path(temp.name)
        self.work, self.captures = root / "work", root / "recaptured"
        self.csv, self.draft = root / "candidates.csv", root / "draft.json"
        self.args = [
            "--work",
            str(self.work),
            "--captures",
            str(self.captures),
            "--candidates",
            str(self.csv),
            "--draft",
            str(self.draft),
        ]
        self.out = root / "bound"

    def select(self, selected):
        with self.csv.open("w", newline="") as stream:
            writer = csv.writer(stream)
            writer.writerow(bind.HEADER)
            writer.writerows(selected)

    def invoke(self, argv):
        return bind.main(argv)

    def run_bind(self, status=0, *extra):
        self.out = self.root / f"out-{len(list(self.root.glob('out-*')))}"
        code = self.invoke([*self.args, *extra, "--out", str(self.out)])
        gaps = load(self.out / "gaps.json")
        self.assertEqual(code, status, gaps)
        evidence = load(self.out / "evidence.json")
        self.assertTrue(evidence["review_required"] and gaps["review_required"])
        self.assertEqual(gaps["snapshot"], load(self.draft)["snapshot"])
        self.assertEqual(gaps["draft_sha256"], bind.sha(self.draft.read_bytes()))
        self.assertEqual(gaps["candidates_sha256"], bind.sha(self.csv.read_bytes()))
        self.assertEqual(
            evidence["binding_sha256"],
            {
                name: bind.sha((self.out / name).read_bytes())
                for name in ("gaps.json", "base-recipes.json")
            },
        )
        self.assertEqual(evidence["packages"], {})
        self.assertNotIn('"approved"', json.dumps([gaps, evidence]))
        base = load(self.out / "base-recipes.json")
        self.assertEqual({r["cpv"] for r in base}, set(evidence["owners"]))
        for owner in evidence["owners"].values():
            self.assertIs(owner["redistributable"], False)
        return evidence["owners"], gaps

    def reject(self, message):
        errors = io.StringIO()
        with redirect_stderr(errors), self.assertRaises(SystemExit) as exc:
            bind.main([*self.args, "--out", str(self.out)])
        self.assertEqual(exc.exception.code, 2)
        self.assertRegex(errors.getvalue(), message)
        self.assertFalse(self.out.exists())

    def review(self, target, flags=FLAGS):
        # The notice reviewer must still ask for target and case decisions.
        recipes = self.root / "targets.json"
        save(recipes, [{"cpv": target, "effective": flags}])
        result = bind.notices.review(
            Namespace(
                recipes=recipes,
                base_recipes=self.out / "base-recipes.json",
                captures=self.captures,
                sources=self.work,
                evidence=self.out / "evidence.json",
                public_part=None,
                out=self.root / "review",
            )
        )
        self.assertEqual(set(result["uncovered"]), {target})
        self.assertTrue(all(i.startswith(target) for i in result["issues"]))
        self.assertIn(f"{target}: no selected records", result["issues"])
        self.assertTrue(result["review_required"])
        for cpv in (LZ4, ZSTD):
            self.assertIs(result["owners"][cpv]["redistributable"], False)
            self.assertIn("notices/GPL-2.txt", result["owners"][cpv]["notices"])
        return result


class Synthetic(Batch):
    def setUp(self):
        super().setUp()
        self.work.mkdir()
        self.items, self.packages, self.mapping = {}, [], {}
        source = {
            "release": extract.RELEASE,
            "sources": extract.SOURCES,
            "pilot": extract.PILOT,
            "tree": "0" * 40,
            "owners": {},
            "inputs": {},
            "packages": {},
            "review_required": True,
        }
        recipes = []
        for cpv, token, license_text in [
            (LZ4, "BSD-2", "BSD-2 GPL-2"),
            (ZSTD, "BSD", "|| ( BSD GPL-2 )"),
        ]:
            name, version = cpv.split("/")[1].split("-")
            alias = f"/usr/lib64/lib{name}.so"
            real = alias + "." + version
            links = {alias: f"lib{name}.so.1", alias + ".1": Path(real).name}
            self.mapping[alias] = self.mapping[real] = cpv
            data = cpv.encode()
            ref = source["inputs"][cpv] = {
                "real_path": real,
                "symlinks": links,
                "path_counts": {alias: 1},
                "size": len(data),
                "sha256": bind.sha(data),
                "container_sha256": "d" * 64,
            }
            self.items[cpv] = {
                "path": alias,
                "real": real,
                "sha256": ref["sha256"],
                "size": ref["size"],
                "symlinks": [{"link": k, "target": v} for k, v in links.items()],
            }
            flags = {
                "USE": "amd64",
                "RESTRICT": "test",
                "LICENSE": license_text,
                "CFLAGS": "-O2",
                "CXXFLAGS": "-O2",
                "INHERITED": "meson",
            }
            recipes.append(
                {
                    "cpv": cpv,
                    "flags": flags,
                    "location": name,
                    "ebuild_sha256": "e" * 64,
                    "build_environment_sha256": "f" * 64,
                }
            )
            self.packages.append({"cpv": cpv, **flags, **bind.BUILD[cpv]})
            source["owners"][cpv] = {
                "license": license_text,
                "restrict": "test",
                "exceptions": ["review headers"],
                "upstream": [self.text(name)],
                "texts": {k: self.text(k) for k in (token, "GPL-2")},
            }
        # Only the synthetic tests substitute pins. The integration test never does.
        self.enterContext(
            patch.object(bind, "EVIDENCE", save(self.work / "evidence.json", source))
        )
        self.enterContext(
            patch.object(
                bind, "RECIPES", save(self.work / "base-recipes.json", recipes)
            )
        )
        self.folder = self.add_target(TARGET)
        self.links = self.folder / "records/links-bfd"
        self.link = self.links / "one.json"
        self.installed = self.folder / "records/installed.json"
        self.scan()

    def text(self, name):
        path = self.work / name
        path.write_text("fixture " + name)
        return {"path": name, "sha256": bind.sha(path.read_bytes())}

    def add_target(self, cpv):
        return capture(
            self.captures,
            cpv,
            self.packages,
            self.mapping,
            record(cpv, self.items.values()),
        )

    def scan(self, *targets, matches=None):
        draft, inv = bind.review.scan(self.captures, targets or [TARGET])
        if matches is None:
            matches = sorted(i["sha256"] for i in self.items.values())
        draft["release_matches"] = matches
        draft["snapshot"] = bind.sha(json.dumps([draft, inv], sort_keys=True).encode())
        save(self.draft, draft)
        self.selected = rows(draft)
        self.select(self.selected)
        return draft

    def test_both_owners(self):
        owners, gaps = self.run_bind()
        self.assertEqual(set(owners), {LZ4, ZSTD})
        self.assertEqual(owners[ZSTD]["license"], "|| ( BSD GPL-2 )")
        self.assertEqual(owners[LZ4]["exceptions"], ["review headers"])
        self.assertTrue(gaps["snapshot_checked"])
        self.assertEqual(gaps["targets"][TARGET]["effective"], FLAGS)
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        for path in self.out.iterdir():
            self.assertEqual(path.stat().st_mode & 0o777, 0o600)
        for cpv, row in gaps["owners"].items():
            self.assertEqual(row["status"], "matched")
            (use,) = row["uses"]
            self.assertEqual(use["capture_sha256"], self.selected[0][2])
            self.assertEqual(use["path"], self.items[cpv]["path"])
            self.assertFalse(row["builds"][TARGET]["store_verified"])
            self.assertIn("ebuild_sha256", row["builds"][TARGET]["unverified"])
        self.review(TARGET)
        original = self.out
        self.run_bind()
        for path in original.iterdir():
            self.assertEqual(path.read_bytes(), (self.out / path.name).read_bytes())
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            bind.main([*self.args, "--out", str(original)])

    def test_supplement_identifies_the_selection(self):
        save(self.links / "two.json", record(TARGET, self.items.values(), "second"))
        self.scan()
        results = []
        for row in self.selected:
            self.select([row])
            self.run_bind()
            results.append(load(self.out / "evidence.json"))
        first, second = results
        self.assertEqual(first["owners"], second["owners"])
        self.assertNotEqual(
            first["binding_sha256"]["gaps.json"], second["binding_sha256"]["gaps.json"]
        )

    def test_selection_only(self):
        other = self.add_target(OTHER)
        save(self.link, record(TARGET, [self.items[ZSTD]]))
        save(self.links / "two.json", record(TARGET, [self.items[LZ4]], "two"))
        self.scan(TARGET, OTHER)
        self.select([r for r in self.selected if r[0] == TARGET and r[3] == "one.json"])
        other.rename(self.root / "elsewhere")
        owners, gaps = self.run_bind()
        self.assertEqual(set(owners), {ZSTD})
        self.assertFalse(gaps["snapshot_checked"])
        self.assertEqual(gaps["owners"][LZ4]["status"], "unused")
        save(self.link, record(TARGET, []))
        self.scan()
        self.select([r for r in self.selected if r[3] == "one.json"])
        self.assertEqual(self.run_bind(1)[0], {})

    def test_build_and_terms(self):
        original = load(self.installed)
        for key in sorted(self.packages[0].keys() - {"cpv"}):
            for value in (None, "fetch"):
                with self.subTest(field=key, value=value):
                    row = original["packages"][0].copy()
                    if value is None:
                        del row[key]
                    else:
                        row[key] = value
                    save(
                        self.installed, dict(original, packages=[row, self.packages[1]])
                    )
                    self.scan()
                    owners, gaps = self.run_bind(1)
                    self.assertEqual(set(owners), {ZSTD})
                    self.assertIn(
                        key, str(gaps["owners"][LZ4]["builds"][TARGET]["issues"])
                    )

    def test_path_hash_and_conflicts(self):
        good = self.items[ZSTD]
        for change in (
            {"path": "/copy/libzstd.so"},
            {"path": "/usr/lib64/./libzstd.so"},
            {"sha256": "e" * 64},
            {"size": good["size"] + 1},
            {"real": "/wrong"},
            {"real_path": "/wrong"},
            {"symlinks": []},
            {"symlinks": good["symlinks"][::-1]},
            {"owner": ZSTD + "-r1"},
        ):
            with self.subTest(change=change):
                save(self.link, record(TARGET, [dict(good, **change)]))
                self.scan()
                owners, gaps = self.run_bind(1)
                self.assertFalse(owners)
                self.assertTrue(gaps["owners"][ZSTD]["uses"][0]["issues"])
        save(self.link, record(TARGET, [good]))
        for claims in (
            {},
            {good["path"]: ZSTD + "-r1"},
            {**self.mapping, good["path"]: LZ4},
        ):
            save(
                self.installed,
                {"target": TARGET, "packages": self.packages, "input_owners": claims},
            )
            self.scan()
            self.assertFalse(self.run_bind(1)[0])

    def test_installed_aliases(self):
        raw = self.items[ZSTD]
        save(self.link, record(TARGET, [raw]))
        original = load(self.installed)
        for key in ("path", "real"):
            save(self.installed, dict(original, input_owners={raw[key]: ZSTD}))
            self.scan()
            self.assertEqual(set(self.run_bind()[0]), {ZSTD})
        # The draft resolves this raw and real path pair. An intermediate
        # symlink claimed by another package still contradicts that result.
        link = raw["symlinks"][1]["link"]
        save(self.installed, dict(original, input_owners={**self.mapping, link: LZ4}))
        self.scan()
        owners, gaps = self.run_bind(1)
        self.assertFalse(owners)
        (use,) = gaps["owners"][ZSTD]["uses"]
        self.assertEqual(use["proposed_owner"], ZSTD)
        self.assertIn("missing or conflicting installed path ownership", use["issues"])

    def test_conflict_anywhere_withholds_that_owner(self):
        other = self.add_target(OTHER)
        raw = record(OTHER, [], "second")
        raw["response_files"].append(self.items[LZ4])
        raw["args"].append("@" + self.items[LZ4]["path"])
        save(other / "records/links-bfd/one.json", raw)
        self.scan(OTHER, TARGET)
        owners, gaps = self.run_bind(1)
        self.assertEqual(set(owners), {ZSTD})
        uses = gaps["owners"][LZ4]["uses"]
        self.assertEqual(len(uses), 2)
        self.assertEqual({u["group"] for u in uses}, {"inputs", "response_files"})
        raw = record(OTHER, [self.items[LZ4], dict(self.items[LZ4], size=0)])
        save(other / "records/links-bfd/one.json", raw)
        self.scan(OTHER, TARGET)
        self.assertEqual(set(self.run_bind(1)[0]), {ZSTD})

    def test_release_membership_and_store(self):
        self.scan(matches=[])
        self.assertFalse(self.run_bind(1)[0])
        self.scan()
        for cpv, item in self.items.items():
            digest = item["sha256"]
            blob = self.folder / "store" / digest[:2] / (digest + ".zst")
            blob.parent.mkdir(parents=True, exist_ok=True)
            blob.write_bytes(zstandard.ZstdCompressor().compress(cpv.encode()))
        encoder = zstandard.ZstdCompressor(
            write_checksum=True, write_content_size=False
        )
        blob.write_bytes(
            encoder.compress(cpv[:3].encode()) + encoder.compress(cpv[3:].encode())
        )
        _, gaps = self.run_bind()
        self.assertTrue(gaps["owners"][ZSTD]["builds"][TARGET]["store_verified"])
        self.out = self.root / "bad"
        corrupt = bytes(item["size"])
        blob.write_bytes(zstandard.ZstdCompressor().compress(corrupt))
        self.reject("store mismatch")
        frame = encoder.compress(cpv.encode())
        for bad in (frame[:-1], frame + encoder.compress(b"x")):
            blob.write_bytes(bad)
            self.reject("truncated frame|extra frame")
        blob.unlink()
        self.reject(digest)
        blob.symlink_to(self.root / "outside.zst")
        (self.root / "outside.zst").write_bytes(frame)
        self.reject("unsafe file")

    def test_selection_identity(self):
        (row,) = self.selected
        for selected in (
            [],
            [row, row],
            [row[:-1]],
            *[
                [row[:i] + [v] + row[i + 1 :]]
                for i, v in enumerate(
                    (TARGET + "0", "0" * 24, "0" * 64, "../one.json", "other")
                )
            ],
        ):
            self.select(selected)
            self.reject("selection|fields|candidate|target")
        self.csv.write_text("cpv,record\n")
        self.reject("expected cpv")

    def test_changed_capture_and_evidence(self):
        for path, reason in (
            (self.link, "candidate"),
            (self.installed, "installed_sha256"),
            (self.folder / "effective.json", "effective_sha256"),
            (self.folder / "status", "failed build"),
            (self.work / "evidence.json", "SHA-256"),
            (self.work / "base-recipes.json", "SHA-256"),
            (self.work / "GPL-2", "SHA-256"),
            (self.work / "lz4", "SHA-256"),
        ):
            raw = path.read_bytes()
            path.write_bytes(b"1" if path.name == "status" else raw + b" ")
            self.reject(reason)
            path.write_bytes(raw)
        (self.links / "copy.json").write_bytes(self.link.read_bytes())
        self.reject("duplicate capture")
        (self.links / "copy.json").unlink()
        self.link.rename(self.root / "copy.json")
        self.link.symlink_to(self.root / "copy.json")
        self.reject("unsafe file")

    def test_edited_draft(self):
        for key, value in (
            ("role", "shipped"),
            ("owners_reviewed", True),
            ("inputs", {}),
            ("input_owners", {}),
        ):
            draft = self.scan()
            draft["packages"][TARGET]["candidates"][self.selected[0][2]][key] = value
            save(self.draft, draft)
            self.reject("candidate")
        draft = self.scan()
        draft["owners"][ZSTD]["redistributable"] = True
        save(self.draft, draft)
        self.reject("reviewed owner")
        draft = self.scan()
        save(self.links / "extra.json", record(TARGET, [], "extra"))
        self.reject("snapshot")
        (self.links / "extra.json").unlink()
        save(self.draft, dict(draft, snapshot="0" * 64))
        self.reject("snapshot")
        self.draft.write_text('{"packages":{},"packages":{}}')
        self.reject("duplicate key")

    def test_missing_install_and_contradictory_build(self):
        # Identical bytes alone do not tie this target to an installed build.
        for installed in (
            [],
            [dict(self.packages[0], cpv=LZ4 + "-r1")],
            [dict(self.packages[0], ebuild_sha256="a" * 64)],
            [dict(self.packages[0], build_environment_sha256="a" * 64)],
            [dict(self.packages[0], RESTRICT="foo? ( mirror )")],
        ):
            save(
                self.installed,
                {
                    "target": TARGET,
                    "packages": installed + [self.packages[1]],
                    "input_owners": self.mapping,
                },
            )
            self.scan()
            owners, gaps = self.run_bind(1)
            self.assertEqual(set(owners), {ZSTD})
            self.assertTrue(gaps["owners"][LZ4]["builds"][TARGET]["issues"])

    def test_wrong_effective_or_link_identity(self):
        path = self.folder / "effective.json"
        for changes in (
            {"cpv": OTHER},
            {"PF": "other-1"},
            {"LICENSE": ""},
            {"USE": None},
            {"RESTRICT": "bindist"},
            {"RESTRICT": "x? ( fetch )"},
        ):
            save(path, dict(FLAGS, **changes))
            self.scan()
            self.reject("effective")
        save(path, FLAGS)
        raw = load(self.link)
        for changes, message in (
            ({"cp": "test/other"}, "identity"),
            ({"env": {"CPV": OTHER}}, "identity"),
            ({"case_id": "a" * 24}, "identity"),
            ({"argv0": "ld\0"}, "identity"),
            ({"response_files": []}, "response files"),
            (
                {"args": ["-o", "elsewhere"], "response_files": []},
                "inconsistent output",
            ),
        ):
            save(self.link, dict(raw, **changes))
            self.scan()
            self.reject(message)

    def test_owner_cannot_be_another_target(self):
        self.add_target(LZ4)
        self.scan(TARGET, LZ4)
        self.select([r for r in self.selected if r[0] == TARGET])
        owners, gaps = self.run_bind(1)
        self.assertEqual(set(owners), {ZSTD})
        self.assertIn("owner is also a draft target", gaps["owners"][LZ4]["issues"])
        self.assertIn(
            "draft owner LICENSE differs from pinned terms",
            gaps["owners"][LZ4]["issues"],
        )

    def test_wrong_target_or_probes(self):
        for field, value in (
            ("cpv", OTHER),
            ("cwd", "/var/tmp/portage/" + TARGET + "0/work"),
            ("env", {"PF": "other-1"}),
        ):
            save(self.link, dict(record(TARGET, self.items.values()), **{field: value}))
            self.scan()
            self.reject("CPV")
        save(self.link, record(TARGET, self.items.values(), "conftest"))
        draft = self.scan()
        self.assertFalse(self.selected)
        self.assertIn("one.json", draft["packages"][TARGET]["excluded"])


def public_item(i):
    item = {k: i[k] for k in ("path", "size", "sha256")}
    if i["real_path"]:
        item["real"] = i["real_path"]
    if links := json.loads(i["symlinks"]):
        item["symlinks"] = links
    return item


def public_record(case):
    # The original JSON is private. Reconstruct only a local test fixture.
    keys = (
        "argv0",
        "args",
        "cwd",
        "flavor",
        "output",
        "exit",
        "output_kind",
        "output_sha256",
        "output_size",
        "output_build_id",
    )
    return {
        **{k: case[k] for k in keys},
        "depfile": True,
        "env": dict(json.loads(case["env"]), EBUILD_PHASE=case["ebuild_phase"]),
        "inputs": [public_item(i) for i in case["inputs"] if not i["response_file"]],
        "response_files": [
            public_item(i) for i in case["inputs"] if i["response_file"]
        ],
    }


@unittest.skipUnless(os.getenv("BIND35_PUBLIC"), "set BIND35_PUBLIC per binding35.md")
class Pinned(Batch):
    def invoke(self, argv):
        return subprocess.run(
            [sys.executable, "-B", bind.__file__, *argv], check=False
        ).returncode

    def test_public(self):
        root = Path(os.environ["BIND35_PUBLIC"]).resolve()
        cache = root / "cache"
        extract.stage(cache, self.work)
        evidence, recipes = bind.public(self.work)
        hashes = load(cache / "provenance.json")["release_files"]
        extract.verify(root / "packages.parquet", hashes["packages.parquet"])
        extract.verify(
            root / "configurations.parquet", hashes["src/configurations.parquet"]
        )
        pilot = root / "pilot"
        files = extract.manifest(cache / "SHA256SUMS", extract.MANIFEST)
        for name in (
            "invocations.parquet",
            "recipes.json",
            "base-recipes.json",
            "root-symlinks.json",
        ):
            extract.verify(pilot / name, files[name])

        self.assertEqual(load(pilot / "root-symlinks.json"), bind.validate.ROOT_LINKS)
        target = "dev-libs/librdkafka-2.12.1"
        (package,) = pq.read_table(
            root / "packages.parquet", filters=[("cpv", "=", target)]
        ).to_pylist()
        self.assertTrue(package["build_ok"])
        deps = dict(json.loads(package["dependencies"]))
        installed = self.public_inventory(root, cache, recipes, deps)
        self.check_paths(root, evidence, installed)

        # All inputs of a real GNU release link and both debug pilot negatives.
        (case,) = pq.read_table(
            cache / "invocations.parquet",
            filters=[
                ("cpv", "=", target),
                ("case_id", "=", "e672c2b35960a549bb077015"),
            ],
        ).to_pylist()
        pilot_cases = pq.read_table(pilot / "invocations.parquet").to_pylist()
        self.assertEqual(sum(len(c["inputs"]) for c in pilot_cases), 38)
        targets = {r["cpv"]: r["effective"] for r in load(pilot / "recipes.json")}
        targets[target] = {k: package[k.lower()] for k in FLAGS}
        licenses = {
            r["cpv"]: r["license"]
            for r in pq.read_table(
                cache / "licenses.parquet", columns=["cpv", "license"]
            ).to_pylist()
        }
        for row in [case, *pilot_cases]:
            cpv = row["cpv"]
            mapping = {
                i["path"]: i["owner"]
                for i in row["inputs"]
                if i["owner"] and i["owner"] != cpv
            }
            if cpv == target:
                packages = installed + [
                    {"cpv": o, "LICENSE": licenses[o]}
                    for o in sorted(set(mapping.values()) - set(bind.BUILD))
                ]
            else:
                packages = [
                    {"cpv": r["cpv"], **r["flags"]}
                    for r in load(pilot / "base-recipes.json")
                ]
            raw = public_record(row)
            self.assertEqual(bind.review.dataset.case_id(raw), row["case_id"])
            capture(self.captures, cpv, packages, mapping, raw, targets[cpv])
        comparison = self.debug_comparisons(root, installed, licenses, recipes)
        self.draft_for(cache, [*targets, *comparison])
        candidates = rows(load(self.draft))
        self.assertEqual(len(candidates), 7)
        self.select([r for r in candidates if r[0] in targets and r[0] != target])
        self.assertFalse(self.run_bind(1)[0])
        store = self.root / "objects"
        for owner, filename in ((LZ4, "lz4.so.zst"), (ZSTD, "zstd.so.zst")):
            digest = evidence["inputs"][owner]["sha256"]
            bucket = store / digest[:2]
            bucket.mkdir(parents=True)
            shutil.copyfile(cache / filename, bucket / (digest + ".zst"))

        for cpv, wanted in comparison.items():
            self.select([r for r in candidates if r[0] == cpv])
            owners, gaps = self.run_bind(int(len(wanted) != 2))
            self.assertEqual(set(owners), wanted)
            for owner in wanted:
                self.assertTrue(gaps["owners"][owner]["builds"][cpv]["store_verified"])
            if wanted == {LZ4}:  # ugrep sees both ABIs in each of its two GNU links.
                uses = gaps["owners"][ZSTD]["uses"]
                self.assertEqual(len(uses), 4)
                self.assertEqual(sum(bool(u["issues"]) for u in uses), 2)
            elif wanted == {ZSTD}:  # borgbackup rebuilt LZ4 at the same CPV.
                (use,) = gaps["owners"][LZ4]["uses"]
                self.assertIn("object SHA-256 or size mismatch", use["issues"])
        self.select(candidates)
        owners, gaps = self.run_bind(1, "--store", str(store))
        self.assertFalse(owners)
        self.assertTrue(gaps["snapshot_checked"])

        self.select([r for r in candidates if r[0] == target])
        owners, gaps = self.run_bind(0, "--store", str(store))
        self.assertEqual(set(owners), {LZ4, ZSTD})
        for owner, detail in gaps["owners"].items():
            (use,) = detail["uses"]
            self.assertEqual(use["target"], target)
            self.assertTrue(detail["builds"][target]["store_verified"])
            self.assertEqual(
                owners[owner], dict(evidence["owners"][owner], redistributable=False)
            )
        self.review(target, targets[target])

    def public_inventory(self, root, cache, recipes, deps):
        installed = []
        with tarfile.open(cache / "lz4.gpkg") as archive:
            md = extract.read(archive, "lz4-1.11.1-2/metadata.tar.xz")
        with (
            tarfile.open(fileobj=io.BytesIO(md), mode="r:xz") as meta,
            tarfile.open(cache / "base.tar", mode="r:") as base,
        ):
            for cpv, tar, prefix in (
                (LZ4, meta, "metadata"),
                (ZSTD, base, "./var/db/pkg/" + ZSTD),
            ):
                row = recipes[cpv]
                flags = row["flags"]
                fields = {
                    k: extract.read(tar, prefix + "/" + k).decode().strip()
                    for k in bind.BUILD[cpv]
                    if k != "BINPKGMD5" or cpv != LZ4
                }
                if cpv == LZ4:
                    fields["BINPKGMD5"] = hashlib.md5(
                        (cache / "lz4.gpkg").read_bytes(), usedforsecurity=False
                    ).hexdigest()
                self.assertEqual(fields, bind.BUILD[cpv])
                observed = {**flags, **fields}
                self.assertEqual(deps[cpv], {k: observed[k] for k in deps[cpv]})
                installed.append({"cpv": cpv, **observed})
                (config,) = pq.read_table(
                    root / "configurations.parquet",
                    filters=[("cpv", "=", cpv), ("use", "=", flags["USE"])],
                ).to_pylist()
                self.assertEqual(config["ebuild_sha256"], row["ebuild_sha256"])
                self.assertEqual(
                    [extract.URL + f for f in config["files"]],
                    [a["url"] for a in row["archives"]],
                )
        return installed

    def draft_for(self, cache, targets):
        subprocess.run(
            [
                sys.executable,
                "-B",
                DEBUG / "review_owners.py",
                "--captures",
                self.captures,
                "--release-objects",
                cache / "objects.parquet",
                "--out",
                self.draft,
                *(a for cpv in targets for a in ("--cpv", cpv)),
            ],
            check=True,
        )

    def debug_store(self, part, records, folder):
        # Seven small byte ranges from three independent authenticated indexes.
        objects = {
            o["sha256"]: o for o in pq.read_table(part / "objects.parquet").to_pylist()
        }
        inputs = {
            i["sha256"]: (i["owner"], i["size"])
            for c in records
            for i in c["inputs"]
            if i["owner"] in bind.BUILD
        }
        self.assertEqual(len(inputs), 3 if part.name == "ugrep" else 2)
        for digest, (owner, size) in inputs.items():
            name = "zstd32" if digest == ZSTD32 else {LZ4: "lz4", ZSTD: "zstd"}[owner]
            blob = (part / (name + ".zst")).read_bytes()
            obj = objects[digest]
            self.assertEqual(
                (obj["owners"], obj["size"], obj["stored_size"]),
                ([owner], size, len(blob)),
            )
            data = bind.validate.decode_member(blob, size)
            self.assertEqual((len(data), bind.sha(data)), (size, digest))
            self.assertEqual(
                data[:5], b"\x7fELF" + (b"\x01" if digest == ZSTD32 else b"\x02")
            )
            bucket = folder / "store" / digest[:2]
            bucket.mkdir(parents=True, exist_ok=True)
            (bucket / (digest + ".zst")).write_bytes(blob)

    def debug_inventory(self, part, target, files, installed, pins):
        name = part.name
        packages = {r["cpv"]: r.copy() for r in installed}
        recipes = load(part / "recipes.json")
        if name == "blosc":
            deps = recipes[target]["dependencies"]
            self.assertEqual(deps[LZ4]["sha256"], extract.GPKG)
            for cpv, row in packages.items():
                for k in deps[cpv].keys() & row.keys():
                    self.assertEqual(row[k], deps[cpv][k])
        if name == "ugrep":
            extract.verify(part / "dependencies.json", files["dependencies.json"])
            (dep,) = [r for r in load(part / "dependencies.json") if r["cpv"] == LZ4]
            self.assertEqual(dep["sha256"], extract.GPKG)
            self.assertEqual(dep["build_time"], packages[LZ4]["BUILD_TIME"])
            self.assertEqual(dep["use"], packages[LZ4]["USE"])
        if name == "borg":
            (rebuilt,) = [r for r in recipes if r["cpv"] == LZ4]
            self.assertNotIn(extract.GPKG, rebuilt["private_binpkg_sha256"])
            packages[LZ4] = {
                "cpv": LZ4,
                "CFLAGS": rebuilt["dependency_cflags"],
                "LICENSE": rebuilt["license"],
                "USE": rebuilt["use"],
            }
            (zstd,) = [r for r in recipes if r["cpv"] == ZSTD]
            ebuild = zstd["installed_ebuild_sha256"]
        else:
            (zstd,) = [r for r in load(part / "base-recipes.json") if r["cpv"] == ZSTD]
            for k, v in zstd["flags"].items():
                self.assertEqual(packages[ZSTD][k], v)
            ebuild = zstd["ebuild_sha256"]
        environment = zstd["build_environment_sha256"]
        self.assertEqual(ebuild, pins[ZSTD]["ebuild_sha256"])
        self.assertEqual(environment, pins[ZSTD]["build_environment_sha256"])
        packages[ZSTD].update(
            ebuild_sha256=ebuild, build_environment_sha256=environment
        )
        return packages

    def debug_comparisons(self, root, installed, licenses, pins):
        # The extra shards supply public observations. Build a test installed
        # inventory using the independently verified GPKG and VDB fields.
        expected = {}
        for name, target, pin, wanted in [
            (
                "blosc",
                "dev-libs/c-blosc2-3.5.0",
                "3af72845e4e8ee1cc262cd8e042e6237df810ec156de08949d870f00c1c0e34a",
                {LZ4, ZSTD},
            ),
            (
                "ugrep",
                "sys-apps/ugrep-7.5.0",
                "225b3b04f5febc29886db2c81d58d52e58bb08f3ff5f625c1284bda775b3dc86",
                {LZ4},
            ),
            (
                "borg",
                "app-backup/borgbackup-1.4.5",
                "b131c485bd56d4377e1f4252868106694b7bba166b0def94c25ac524e8a9a6ff",
                {ZSTD},
            ),
        ]:
            part = root / name
            files = extract.manifest(part / "SHA256SUMS", pin)
            for f in (
                "packages.parquet",
                "invocations.parquet",
                "recipes.json",
                "provenance.json",
                "base-recipes.json",
                "objects.parquet",
            ):
                extract.verify(part / f, files[f])
            provenance = load(part / "provenance.json")
            self.assertEqual(
                provenance["base_tar_sha256"],
                load(root / "cache/provenance.json")["base_tar_sha256"],
            )
            self.assertEqual(
                provenance.get("sources", provenance.get("source_release")),
                extract.SOURCES,
            )
            filters = [("cpv", "=", target)]
            (pkg,) = pq.read_table(
                part / "packages.parquet", filters=filters
            ).to_pylist()
            self.assertTrue(pkg["build_ok"])
            self.assertEqual(pkg["cflags"], "-O0 -g -pipe")
            records = pq.read_table(
                part / "invocations.parquet", filters=filters
            ).to_pylist()
            selected = [
                r for r in records if any(i["owner"] == LZ4 for i in r["inputs"])
            ]
            mapping = {
                i["path"]: i["owner"]
                for r in selected
                for i in r["inputs"]
                if i["owner"] != target
            }
            packages = self.debug_inventory(part, target, files, installed, pins)
            packages = list(packages.values()) + [
                {"cpv": o, "LICENSE": licenses[o]}
                for o in sorted(set(mapping.values()) - set(bind.BUILD))
            ]
            folder = capture(
                self.captures,
                target,
                packages,
                mapping,
                public_record(selected[0]),
                {k: pkg[k.lower()] for k in FLAGS},
            )
            for n, case in enumerate(selected[1:]):
                save(
                    folder / "records/links-bfd" / f"more-{n}.json", public_record(case)
                )
            self.debug_store(part, selected, folder)
            expected[target] = wanted
        return expected

    def check_paths(self, root, evidence, installed):
        cache = root / "cache"
        count = {LZ4: 0, ZSTD: 0}
        consumers = {LZ4: set(), ZSTD: set()}
        wandio = "net-libs/wandio-4.2.6"
        unmapped = []
        (other,) = pq.read_table(
            cache / "objects.parquet", filters=[("sha256", "=", ZSTD32)]
        ).to_pylist()
        self.assertIs(other["shared"], False)
        negatives = 0
        for batch in pq.ParquetFile(cache / "invocations.parquet").iter_batches(
            columns=["inputs", "cpv", "flavor"], batch_size=2048
        ):
            items = pc.list_flatten(batch.column(0))
            owners = pc.struct_field(items, "owner")
            mask = pc.or_(pc.equal(owners, LZ4), pc.equal(owners, ZSTD))
            parents = pc.list_parent_indices(batch.column(0)).filter(mask)
            for index, i in zip(
                parents.to_pylist(), items.filter(mask).to_pylist(), strict=True
            ):
                cpv = i["owner"]
                self.assertFalse(i["response_file"])
                use = bind.observe(
                    cpv,
                    evidence["inputs"][cpv],
                    public_item(i),
                    cpv,
                    {i["path"]: cpv},
                    "inputs",
                )
                if i["sha256"] == ZSTD32:
                    self.assertTrue(use["issues"])
                    negatives += 1
                else:
                    self.assertFalse(use["issues"], use)
                    count[cpv] += 1
                    target = batch.column(1)[index].as_py()
                    consumers[cpv].add(target)
                    if target == wandio and cpv == LZ4:
                        unmapped.append(batch.column(2)[index].as_py())
        self.assertEqual(count, {LZ4: 1521, ZSTD: 4121})
        self.assertEqual(negatives, 8)
        self.assertEqual(unmapped, ["lld"] * 4)
        self.assertEqual(
            {k: len(v) for k, v in consumers.items()}, {LZ4: 50, ZSTD: 161}
        )

        # Public occurrences include probes and unsuccessful builds. A
        # matching path alone does not guarantee installed build evidence.
        targets = sorted(consumers[LZ4] | consumers[ZSTD])
        packages = pq.read_table(
            root / "packages.parquet",
            columns=["cpv", "dependencies", "build_ok"],
            filters=[("cpv", "in", targets)],
        ).to_pylist()
        self.assertEqual(len(targets), 181)
        self.assertEqual(sum(not r["build_ok"] for r in packages), 10)
        rows = bind.review.unique(
            (r["cpv"], dict(json.loads(r["dependencies"]))) for r in packages
        )
        missing = []
        for row in installed:
            owner = row["cpv"]
            expected = {k: row[k] for k in ("USE", "SLOT", "BINPKGMD5", "BUILD_TIME")}
            for target in consumers[owner]:
                if owner in rows[target]:
                    self.assertEqual(rows[target][owner], expected)
                else:
                    missing.append((target, owner))
        self.assertEqual(missing, [(wandio, LZ4)])


if __name__ == "__main__":
    unittest.main()
