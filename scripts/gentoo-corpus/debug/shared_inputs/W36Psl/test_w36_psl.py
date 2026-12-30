"""Offline libpsl tests. Set W36PSL_CACHE for public integration checks."""

import contextlib
import csv
import io
import json
import os
import sys
import tempfile
import unittest
from hashlib import blake2b, sha512
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

import pyarrow as pa
import pyarrow.parquet as pq
import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import bind36 as binding
import owner_psl
import psl_installed as installed
import psl_sources
import review_metadata
import review_notices
import review_owners
from psl_sources import CPV, DIST, manifest_entry
from review_owners import parse, sha

TARGET = "app-test/consumer-1.0"
CACHE = os.environ.get("W36PSL_CACHE")
INDEX = os.environ.get("W36PSL_INDEX")
BASE_SHA = "c0917b3e21340ea2a3505498aebe0b2f79b26addc0c3676cfe17cd56078fc76c"
REF_SHA = "610df3db7e23a2ab44d73122244d00195194a798feeaf3231abb5d830500107f"


def save(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    data = obj if isinstance(obj, bytes) else json.dumps(obj, sort_keys=True).encode()
    path.write_bytes(data)
    return sha(data)


class Batch:
    """Temporary captures exercising the actual ownership scanner and CSV interface."""

    def __init__(self, root, work, report, compressed, target=TARGET):
        self.root, self.work, self.target = root, work, target
        self.captures = root / "recaptured"
        self.folder = self.captures / target.replace("/", "__")
        self.draft = root / "draft.json"
        self.csv = root / "candidates.csv"
        self.output = root / "supplement.json"
        digest = binding.SHARED
        self.object = self.folder / "store" / digest[:2] / (digest + ".zst")
        save(self.object, compressed)
        self.flags = dict(
            CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g3 -pipe", USE="", LICENSE="MIT", RESTRICT=""
        )
        self.base = dict(cpv=CPV, **{k: report["installed"]["fields"][k] for k in binding.BUILD})
        self.paths = {binding.REAL: CPV}
        self.inst = dict(target=target, packages=[self.base], input_owners=self.paths)
        items = []
        for path, info in report["inputs"]["aliases"].items():
            items.append(
                dict(
                    path=path,
                    real=binding.REAL,
                    size=info["size"],
                    sha256=digest,
                    symlinks=info["symlinks"],
                )
            )
            self.paths[path] = CPV
            self.paths.update({s["link"]: CPV for s in info["symlinks"]})
        self.record = dict(
            argv0="ld",
            args=["main.o", "@opts"],
            cwd=f"/var/tmp/portage/{target}/work",
            inputs=[dict(path="main.o", sha256="1" * 64, size=40), *items],
            response_files=[dict(path="opts", sha256="2" * 64, size=5)],
            flavor="bfd",
            exit=0,
            depfile=True,
            output="app,debug",
            output_kind="dyn",
            output_size=10,
            output_sha256="3" * 64,
        )
        self.link = self.folder / "records/links-bfd/link.json"
        save(self.folder / "status", b"0\n")

    def capture(self):
        save(self.folder / "effective.json", self.flags)
        save(self.folder / "records/installed.json", self.inst)
        self.digest = save(self.link, self.record)
        self.row = [
            self.target,
            review_owners.dataset.case_id(self.record),
            self.digest,
            self.link.name,
            self.record["output"],
        ]
        with self.csv.open("w", newline="") as stream:
            csv.writer(stream).writerows([binding.HEADER, self.row])

    def prepare(self, index=None, more=()):
        self.capture()
        if index is None:
            index = self.root / "objects.parquet"
            pq.write_table(pa.table({"sha256": [binding.SHARED]}), index)
        args = ["--captures", self.captures, "--release-objects", index, "--out", self.draft]
        for cpv in [self.target, *more]:
            args.extend(["--cpv", cpv])
        self.draft.unlink(missing_ok=True)
        with patch("sys.argv", ["review_owners.py", *map(str, args)]):
            review_owners.main()

    def run(self, *args):
        argv = [
            "--captures",
            self.captures,
            "--work",
            self.work,
            "--draft",
            self.draft,
            "--candidates",
            self.csv,
            "--out",
            self.output,
            *args,
        ]
        return binding.main(list(map(str, argv)))

    def join(self, store=None):
        return binding.bind(self.captures, self.draft, self.csv, self.work, store)


class Offline(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        work = self.root / "stage"
        data = b"libpsl fixture"
        digest = sha(data)
        self.enterContext(patch.object(binding, "SHARED", digest))
        alias = binding.LIB + ".5"
        fields = {k: "fixture-" + k for k in binding.BUILD}
        fields.update(LICENSE="MIT", RESTRICT="test")
        text = {"path": "notice", "sha256": save(work / "notice", b"example")}
        report = dict(
            owners={CPV: dict(upstream=[text], texts={}, exceptions=["Check coverage."])},
            installed=dict(
                fields=fields, ebuild_sha256="4" * 64, build_environment_sha256="5" * 64
            ),
            objects={digest: dict(size=len(data))},
            provenance=dict(base_tar_sha256="6" * 64),
            inputs=dict(
                aliases={
                    alias: dict(
                        size=len(data), symlinks=[dict(link=alias, target="libpsl.so.5.3.8")]
                    )
                }
            ),
            source=dict(archive=dict(sha256=save(work / "distfiles" / DIST, b"archive"))),
            base_recipes_sha256=save(work / "base-recipes.json", []),
            references_sha256=save(work / "references.json", {}),
        )
        self.enterContext(patch.object(binding, "EVIDENCE", save(work / "evidence.json", report)))
        self.batch = Batch(self.root, work, report, zstandard.compress(data))
        self.batch.prepare()

    def test_private_cli(self):
        x = self.batch
        self.assertEqual(x.run(), 0)
        self.assertEqual(x.output.stat().st_mode & 0o777, 0o600)
        result = parse(x.output.read_bytes())
        self.assertIs(result["review_required"], True)
        self.assertIs(result["owners"][CPV]["redistributable"], False)
        self.assertTrue(result["snapshot_checked"])
        self.assertTrue(result["uses"][CPV][0]["store_checked"])
        self.assertIn("Missing private ebuild", str(result["gaps"]))
        self.assertNotIn("approved", x.output.read_text())
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
            x.run()
        self.assertEqual(error.exception.code, 2)

    def test_unselected_target(self):
        x = self.batch
        other = "app-test/other-2"
        root = x.captures / other.replace("/", "__")
        save(root / "effective.json", x.flags)
        save(root / "records/installed.json", dict(x.inst, target=other))
        save(root / "records/links-bfd/another.json", dict(x.record, output="another"))
        x.prepare(more=[other])
        root.rename(self.root / "elsewhere")
        self.assertFalse(x.join()["snapshot_checked"])
        draft = parse(x.draft.read_bytes())
        draft["owners"][CPV]["redistributable"] = True
        save(x.draft, draft)
        with self.assertRaisesRegex(ValueError, "edited owner"):
            x.join()

    def test_multi_consumer_withholding(self):
        x = self.batch
        ref = binding.recovered(x.work)
        y = Batch(self.root, x.work, ref, x.object.read_bytes(), "app-test/other-2")
        for correct in (True, False):
            if not correct:
                del y.base["RESTRICT"]
            y.capture()
            x.prepare(more=[y.target])
            with x.csv.open("a", newline="") as stream:
                csv.writer(stream).writerow(y.row)
            result = x.join()
            self.assertTrue(result["snapshot_checked"])
            self.assertEqual(len(result["uses"][CPV]), 2)
            self.assertEqual(CPV in result["owners"], correct)
        self.assertIn("missing or mismatched installed RESTRICT", result["gaps"][CPV])

    def test_independent_input_claims(self):
        x = self.batch
        x.record["inputs"][0]["symlinks"] = [dict(link="/usr/lib64/libpsl.so", target="x")]
        x.prepare()
        result = x.join()
        self.assertEqual(len(result["uses"][CPV]), 2)
        self.assertFalse(result["owners"])
        del x.record["inputs"][0]["symlinks"]
        x.record["inputs"][0]["response_file"] = True
        x.prepare()
        with self.assertRaisesRegex(ValueError, "inconsistent input metadata"):
            x.join()

    def test_cache_pin_and_offline_default(self):
        cache = self.root / "empty"
        cache.mkdir()
        out = self.root / "review"
        with patch.object(owner_psl.flex, "fetch", side_effect=AssertionError("not offline")):
            with self.assertRaises(FileNotFoundError):
                owner_psl.extract(cache, out)
            save(cache / owner_psl.flex.MANIFESTS[owner_psl.flex.ROOT], b"bad manifest")
            with self.assertRaisesRegex(ValueError, "cache mismatch"):
                owner_psl.extract(cache, out)
        self.assertFalse(out.exists())

    def test_selection_is_exact(self):
        x = self.batch
        for i, value in enumerate(["app-test/other-1", "0" * 24, "a" * 64, "two.json", "app"]):
            row = x.row.copy()
            row[i] = value
            with self.subTest(i=i), x.csv.open("w", newline="") as stream:
                csv.writer(stream).writerows([binding.HEADER, row])
            with self.assertRaises(ValueError):
                x.join()
        for body in (
            [],
            [binding.HEADER],
            [binding.HEADER, x.row, x.row],
            [binding.HEADER, [*x.row[:3], "../link.json", x.row[4]]],
        ):
            stream = io.StringIO()
            csv.writer(stream).writerows(body)
            with self.assertRaises(ValueError):
                binding.selection(stream.getvalue().encode())

    def test_stale_draft_and_capture(self):
        x = self.batch
        for path in (x.link, x.folder / "effective.json", x.folder / "records/installed.json"):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.assertRaisesRegex(ValueError, "stale"):
                x.join()
            path.write_bytes(raw)
        draft = parse(x.draft.read_bytes())
        draft["packages"][TARGET]["candidates"][x.digest]["owners_reviewed"] = True
        save(x.draft, draft)
        with self.assertRaisesRegex(ValueError, "edited"):
            x.join()

    def test_build_and_claims(self):
        x = self.batch
        item = x.record["inputs"][1]
        for field in binding.BUILD + (
            "ebuild_sha256",
            "build_environment_sha256",
            "environment_sha256",
        ):
            with self.subTest(field=field), patch.dict(x.base, {field: "wrong"}):
                x.prepare()
                self.assertEqual(x.join()["owners"], {})
        with patch.dict(x.base, {"ebuild_sha256": "4" * 64, "environment_sha256": "5" * 64}):
            x.prepare()
            self.assertNotIn("Missing private ebuild", str(x.join()["gaps"]))
        for key in (binding.REAL, item["path"]):
            with self.subTest(key=key), patch.dict(x.paths, {key: "net-libs/libpsl-0.23.4"}):
                x.prepare()
                self.assertFalse(x.join()["owners"])

    def test_bad_occurrence_withholds_all(self):
        x = self.batch
        good = x.record["inputs"][1]
        other = dict(good, path="/usr/lib64///libpsl.so.5")
        x.record["inputs"].append(other)
        x.prepare()
        result = x.join()
        self.assertEqual(result["uses"][CPV][0]["issues"], [])
        self.assertIn("unverified spelling", result["gaps"][CPV])
        self.assertFalse(result["owners"])
        x.record["inputs"].pop()
        for change in (
            dict(size=1),
            dict(size=True),
            dict(real=binding.LIB),
            dict(sha256="7" * 64),
            dict(symlinks=[]),
            dict(response_file=True),
            dict(owner="net-libs/libpsl-0.23.4"),
            dict(real_path="/usr/lib64/wrong"),
        ):
            with self.subTest(change=change), patch.dict(good, change):
                x.prepare()
                self.assertEqual(x.join()["owners"], {})
        x.record["response_files"] = [x.record["inputs"].pop()]
        x.record["args"][-1] = "@" + good["path"]
        x.prepare()
        self.assertIn("wrong input group", x.join()["gaps"][CPV])

    def test_link_requirements(self):
        x = self.batch
        for flags, values in (
            (x.flags, dict(CFLAGS="-g -O2")),
            (x.flags, dict(CXXFLAGS="-O0 -g0")),
            (x.flags, dict(RESTRICT="mirror")),
            (x.flags, dict(LICENSE="")),
            (x.record, dict(mode="lld")),
            (x.record, dict(response_files=[])),
            (x.record, dict(output="conftest")),
            (x.record, dict(cpv="app-test/other-2")),
            (x.record, dict(cwd="/var/tmp/portage/app-test/other-2/work")),
        ):
            with self.subTest(values=values), patch.dict(flags, values):
                x.prepare()
                with self.assertRaises(ValueError):
                    x.join()
        save(x.folder / "status", b"1")
        with self.assertRaisesRegex(ValueError, "failed build"):
            x.join()

    def test_store_and_missing_match(self):
        x = self.batch
        shared = self.root / "shared"
        (x.folder / "store").rename(shared)
        self.assertEqual(x.run(), 1)
        self.assertEqual(parse(x.output.read_bytes())["owners"], {})
        self.assertIn(CPV, x.join(shared)["owners"])
        index = self.root / "different.parquet"
        pq.write_table(pa.table({"sha256": ["a" * 64]}), index)
        x.prepare(index)
        self.assertIn("not the shared release object", x.join(shared)["gaps"][CPV])
        x.record["inputs"].pop()
        x.prepare()
        self.assertIn("No selected", str(x.join()["gaps"]))

    def test_corruption_and_symlinks(self):
        x = self.batch
        raw = x.object.read_bytes()
        for data in (zstandard.compress(b"X" * len(b"libpsl fixture")), raw[:-1], raw + raw):
            x.object.write_bytes(data)
            with self.assertRaises((ValueError, zstandard.ZstdError)):
                x.join()
        x.object.unlink()
        with self.assertRaises(OSError):
            x.join()
        save(self.root / "object", raw)
        x.object.symlink_to(self.root / "object")
        with self.assertRaisesRegex(ValueError, "unsafe file"):
            x.join()

    def test_changed_recovery(self):
        x = self.batch
        for path in (
            "notice",
            "distfiles/" + DIST,
            "evidence.json",
            "references.json",
            "base-recipes.json",
        ):
            file = x.work / path
            old = file.read_bytes()
            file.write_bytes(old + b" ")
            with self.assertRaises(ValueError):
                x.join()
            file.write_bytes(old)

    def test_dist_and_table(self):
        data = b"payload"
        line = f"DIST {DIST} {len(data)} BLAKE2B {blake2b(data).hexdigest()} SHA512 {sha512(data).hexdigest()}\n".encode()
        manifest_entry(line, "DIST", DIST, data)
        for bad in (line * 2, line.replace(b"BLAKE2B", b"SHA256"), line[:-2] + b"x\n"):
            with self.assertRaises(ValueError):
                manifest_entry(bad, "DIST", DIST, data)
        for bad in (b"tag\0", b"table", b"table table tag\0"):
            with self.assertRaises(ValueError):
                installed.suffix_match(bad, (b"table", "tag"))


@unittest.skipUnless(CACHE, "set W36PSL_CACHE to a verified local cache")
class Public(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        temp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(temp.cleanup)
        cls.root = Path(temp.name).resolve()
        cls.work = cls.root / "review"
        cls.cache = Path(CACHE)
        with patch.object(owner_psl.flex, "fetch", side_effect=AssertionError("not offline")):
            cls.digest = owner_psl.extract(
                cls.cache, cls.work, indexes=Path(INDEX) if INDEX else None
            )
        cls.report = binding.recovered(cls.work)

    def test_installed_and_release(self):
        r = self.report
        self.assertEqual(self.digest, binding.EVIDENCE)
        self.assertEqual(r["base_recipes_sha256"], BASE_SHA)
        self.assertEqual(r["references_sha256"], REF_SHA)
        self.assertEqual(r["packages"], {})
        self.assertEqual(r["provenance"]["pilot_matches"], 0)
        self.assertEqual(r["inputs"]["cases"], 382)
        self.assertEqual(r["inputs"]["consumers"], 18)
        self.assertEqual(r["inputs"]["paths"], {binding.LIB: 213, binding.LIB + ".5": 169})
        self.assertEqual(r["inputs"]["failed"], 14)
        self.assertEqual(r["installed"]["elf"][binding.REAL]["sha256"], binding.SHARED)
        self.assertEqual(r["installed"]["elf"][binding.REAL]["size"], 83904)
        self.assertEqual(r["installed"]["fields"]["RESTRICT"], "test")
        self.assertEqual(r["source"]["suffix_data"]["size"], 56267)
        self.assertEqual(len(r["source"]["eclasses"]), 16)
        self.assertEqual(len(r["source"]["git"]["matched_members"]), 19)
        self.assertEqual(r["installed"]["elf"][binding.REAL]["idn2_imports"], ["idn2_lookup_u8"])
        self.assertEqual(len(r["full_build_snapshots"]), 19)
        release = owner_psl.flex.Release(self.cache, offline=True)
        with self.assertRaisesRegex(ValueError, "tagged source differs"):
            psl_sources.tag_members(release, {"src/psl.c": b"altered"})
        target = r["release_target"]
        self.assertEqual(target["elf"][binding.REAL]["size"], 75480)
        self.assertEqual(target["library_input_to_tool"]["size"], 78688)
        self.assertEqual(len(target["units"]), 3)
        for path, link in target["links"].items():
            self.assertEqual(link["output_build_id"], target["elf"][path]["build_id"])
            self.assertNotEqual(link["output_build_id"], r["installed"]["elf"][path]["build_id"])
        with self.assertRaises(ValueError):
            owner_psl.extract(self.cache, self.work)

    def test_reviewers(self):
        r = self.report
        x = Batch(self.root, self.work, r, (self.cache / (binding.SHARED + ".zst")).read_bytes())
        x.prepare(self.cache / r["provenance"]["release_files"]["objects.parquet"])
        self.assertEqual(x.run(), 0)
        result = parse(x.output.read_bytes())
        self.assertEqual(len(result["uses"][CPV]), 4)
        self.assertTrue(all(u["store_checked"] for u in result["uses"][CPV]))
        self.assertFalse(result["owners"][CPV]["redistributable"])
        recipes = self.work / "base-recipes.json"
        (recipe,) = parse(recipes.read_bytes())
        errors = []
        review_metadata.archives(
            CPV, recipe["archives"], {}, owner_psl.flex.SOURCE, self.work / "distfiles", errors
        )
        self.assertFalse(errors)
        # A test-only selection for review_notices. Deliberately leave the consumer uncovered.
        case = parse(x.draft.read_bytes())["packages"][TARGET]["candidates"][x.digest]
        save(self.root / "targets.json", [{"cpv": TARGET, "effective": x.flags}])
        selection = {x.digest: {"input_owners": case["input_owners"]}}
        evidence = dict(owners=result["owners"], packages={TARGET: dict(approved=selection)})
        save(self.root / "notice-draft.json", evidence)
        args = SimpleNamespace(
            recipes=self.root / "targets.json",
            base_recipes=recipes,
            captures=x.captures,
            sources=self.work,
            public_part=None,
            evidence=self.root / "notice-draft.json",
            out=self.root / "notices",
        )
        draft = review_notices.review(args)
        self.assertEqual(set(draft["uncovered"]), {TARGET})
        self.assertFalse(draft["owners"][CPV]["redistributable"])
        self.assertEqual(len(draft["owners"][CPV]["notices"]), 3)
        combined = (args.out / "notices/net-libs__libpsl-0.23.3.txt").read_bytes()
        for phrase in (
            "Tim Rühsen",
            "Chromium Authors",
            "Mozilla Public",
            "Rich Felker",
            "Paul Vixie",
            "Adam M. Costello",
            "Daniel Kahn Gillmor",
            "Olle Liljenzin",
        ):
            self.assertIn(phrase.encode(), combined)

    @unittest.skipUnless(INDEX, "set W36PSL_INDEX for the all-shard audit")
    def test_debug_public(self):
        data = (self.work / "debug-references.json").read_bytes()
        self.assertEqual(
            sha(data), "a45fd1bdc9397177a226c91db24590ea46a6fa1623aada1b9f543e157cd9dfe1"
        )
        audit = parse(data)
        self.assertEqual(audit["parts"], 399)
        cases = audit["cases"]
        self.assertEqual(len(cases), 108)
        self.assertEqual(len({c["cpv"] for c in cases.values()}), 45)
        self.assertEqual(len({c["part"] for c in cases.values()}), 19)
        self.assertEqual(sum(k == c["canonical"] for k, c in cases.items()), 13)


if __name__ == "__main__":
    unittest.main()
