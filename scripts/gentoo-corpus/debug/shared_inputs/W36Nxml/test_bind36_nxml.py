"""Small private-format binding controls. No network, captures or releases required."""

import csv
import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path
from unittest.mock import patch

import bind36 as b
import zstandard
from nxml_inputs import CPV, LIB, REAL, parse, sha

TARGET = "app-test/consumer-1-r2"
RAW = b"test library"
DIGEST = sha(RAW)
FLAGS = {"LICENSE": "LGPL-2.1+", "USE": "amd64", "BUILD_TIME": "456", "BUILD_ID": "1"}
LINKS = [{"link": LIB, "target": Path(REAL).name}]


def save(path, data):
    raw = data if isinstance(data, bytes) else json.dumps(data, sort_keys=True).encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    return sha(raw)


class Binding(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.work = self.root / "stage"
        self.captures = self.root / "recaptured"
        self.folder = self.captures / TARGET.replace("/", "__")
        self.store = self.folder / "store"
        self.draft = self.root / "draft"
        self.csv = self.root / "selection"
        self.out = self.root / "result"
        self.flags = {
            "LICENSE": "MIT",
            "USE": "",
            "RESTRICT": "",
            "CFLAGS": "-O0 -g",
            "CXXFLAGS": "-O0 -g",
        }
        self.pkg = dict(cpv=CPV, RESTRICT="", **FLAGS)
        self.paths = {LIB: CPV, REAL: CPV}
        self.item = {
            "path": LIB,
            "real": REAL,
            "size": len(RAW),
            "sha256": DIGEST,
            "symlinks": LINKS,
        }
        self.rec = {
            "argv0": "ld",
            "cwd": f"/var/tmp/portage/{TARGET}/work",
            "args": ["main.o", "@opts"],
            "flavor": "bfd",
            "mode": "bfd",
            "exit": 0,
            "depfile": True,
            "output": "test,tool",
            "output_kind": "exec",
            "output_size": 42,
            "output_sha256": "3" * 64,
            "inputs": [{"path": "main.o", "sha256": "1" * 64, "size": 12}, self.item],
            "response_files": [{"path": "opts", "sha256": "2" * 64, "size": 3}],
        }
        save(self.folder / "status", b"0\n")
        self.notice = self.work / "credit"
        credit = {"path": "credit", "sha256": save(self.notice, b"credit")}
        owner = {
            "license": FLAGS["LICENSE"],
            "restrict": "",
            "redistributable": False,
            "upstream": [credit],
            "texts": {},
            "exceptions": ["review terms"],
        }
        recipe = {
            "cpv": CPV,
            "flags": FLAGS,
            "ebuild_sha256": "e" * 64,
            "build_environment_sha256": "b" * 64,
        }
        report = {
            "evidence_sha256": save(self.work / "evidence.json", {"owners": {CPV: owner}}),
            "base_recipes_sha256": save(self.work / "base-recipes.json", [recipe]),
            "dependency": {"gpkg_sha256": "a" * 64},
            "comparison_only": credit,
            "uses": [{"input": {"sha256": DIGEST, "size": len(RAW), "symlinks": LINKS}}],
        }
        release = save(self.work / "release.json", report)
        self.enterContext(patch.multiple(b, LIB_SHA=DIGEST, RELEASE_SHA=release))

    def prepare(self, *, match=True):
        save(self.folder / "effective.json", self.flags)
        save(
            self.folder / "records/installed.json",
            {"target": TARGET, "packages": [self.pkg], "input_owners": self.paths},
        )
        digest = save(self.folder / "records/links-bfd/1.json", self.rec)
        draft, inventory = b.review_owners.scan(self.captures, [TARGET])
        draft["release_matches"] = [DIGEST] if match else []
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.draft, draft)
        case = draft["packages"][TARGET]["candidates"][digest]
        with self.csv.open("w", newline="") as stream:
            csv.writer(stream).writerows(
                [b.part05.HEADER, [TARGET, case["case_id"], digest, "1.json", case["output"]]]
            )
        return draft

    def blob(self, raw=RAW):
        name = self.store / DIGEST[:2] / (DIGEST + ".zst")
        save(name, zstandard.ZstdCompressor().compress(raw))
        return name

    def bind(self, store=None):
        return b.bind(self.captures, self.draft, self.csv, self.work, store)

    def cli(self):
        return b.main(
            [
                "--work",
                str(self.work),
                "--captures",
                str(self.captures),
                "--draft",
                str(self.draft),
                "--candidates",
                str(self.csv),
                "--out",
                str(self.out),
            ]
        )

    def test_explicit_empty_and_exact_aliases(self):
        self.rec["inputs"].append(dict(self.item, path=b.GCC))
        self.prepare()
        self.blob()
        self.assertEqual(self.cli(), 0)
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o600)
        result = parse(self.out.read_bytes())
        self.assertEqual(result, self.bind(self.store))
        self.assertEqual([u["index"] for u in result["uses"][CPV]], [1, 2])
        self.assertTrue(result["snapshot_checked"] and result["review_required"])
        self.assertEqual(result["owners"][CPV]["restrict"], "")
        self.assertFalse(result["owners"][CPV]["redistributable"])
        self.assertNotIn("packages", result)
        self.assertNotIn("approved", json.dumps(result))
        with self.assertRaises(SystemExit) as ctx, redirect_stderr(io.StringIO()):
            self.cli()
        self.assertEqual(ctx.exception.code, 2)
        self.assertEqual(result, parse(self.out.read_bytes()))

    def test_missing_restrict(self):
        del self.pkg["RESTRICT"]
        self.prepare()
        self.blob()
        self.assertEqual(self.cli(), 1)
        result = parse(self.out.read_bytes())
        self.assertNotIn("restrict", result["owners"][CPV])
        self.assertTrue(result["uses"][CPV][0]["store_checked"])
        self.assertIsNone(result["uses"][CPV][0]["installed_restrict"])

    def test_missing_store(self):
        self.prepare()
        self.assertEqual(self.cli(), 1)
        self.assertFalse(parse(self.out.read_bytes())["uses"][CPV][0]["store_checked"])
        self.store.mkdir()
        with self.assertRaises(FileNotFoundError):
            self.bind()

    def test_bad_store(self):
        self.prepare()
        path = self.blob(b"x" * len(RAW))
        with self.assertRaisesRegex(ValueError, "store mismatch"):
            self.bind()
        self.blob()
        path.write_bytes(path.read_bytes()[:-1])
        with self.assertRaisesRegex(ValueError, "truncated"):
            self.bind()
        path.rename(self.root / "moved")
        path.symlink_to(self.root / "moved")
        with self.assertRaisesRegex(ValueError, "unsafe"):
            self.bind()

    def test_no_match_or_no_release(self):
        self.prepare(match=False)
        self.assertFalse(self.bind()["owners"])
        self.rec["inputs"].pop()
        self.prepare(match=False)
        self.assertEqual(self.cli(), 1)
        result = parse(self.out.read_bytes())
        self.assertFalse(result["owners"] or result["uses"][CPV])

    def test_response_and_repeat(self):
        self.rec["inputs"].append(dict(self.item, path=b.GCC, size=1))
        self.prepare()
        self.assertFalse(self.bind()["owners"])
        self.rec["inputs"].pop()
        self.rec["response_files"] = [self.item]
        self.rec["args"] = ["main.o", "@" + LIB]
        self.prepare()
        result = self.bind()
        self.assertEqual(len(result["uses"][CPV]), 2)
        self.assertFalse(result["owners"])
        self.rec["args"] = ["main.o"]
        self.prepare()
        with self.assertRaisesRegex(ValueError, "response"):
            self.bind()

    def test_alias_or_owner_conflict(self):
        for change in (
            {"size": 1},
            {"path": "/tmp/libnxml.so"},
            {"real": LIB},
            {"sha256": "5" * 64},
            {"symlinks": []},
            {"symlinks": LINKS * 2},
            {"owner": TARGET},
            {"path": REAL},
            {"path": LIB + ".0"},
        ):
            with self.subTest(change=change), patch.dict(self.item, change):
                self.prepare()
                self.assertFalse(self.bind()["owners"])
        for paths in ({LIB: CPV}, {REAL: CPV, LIB: TARGET}, {REAL: TARGET, LIB: CPV}, {}):
            self.paths = paths
            self.prepare()
            self.assertFalse(self.bind()["owners"])

    def test_build_conflicts(self):
        for key in (
            *FLAGS,
            "cpv",
            "RESTRICT",
            "environment_sha256",
            "ebuild_sha256",
            "build_environment_sha256",
            "gpkg_sha256",
        ):
            with self.subTest(key=key), patch.dict(self.pkg, {key: "net-libs/libnxml-0.18.5"}):
                self.prepare()
                self.assertFalse(self.bind()["owners"])
        self.pkg.update(ebuild_sha256="e" * 64, environment_sha256="b" * 64, gpkg_sha256="a" * 64)
        self.prepare()
        self.assertIn(CPV, self.bind()["owners"])

    def test_conflict_in_second_consumer_withholds_both(self):
        self.prepare()
        self.blob()
        other = "app-test/other-1"
        folder = self.captures / other.replace("/", "__")
        save(folder / "status", b"0")
        save(folder / "effective.json", self.flags)
        save(
            folder / "records/installed.json",
            {
                "target": other,
                "packages": [dict(self.pkg, BUILD_ID="2")],
                "input_owners": self.paths,
            },
        )
        rec = dict(self.rec, cwd=self.rec["cwd"].replace(TARGET, other))
        digest = save(folder / "records/links-bfd/1.json", rec)
        draft, inventory = b.review_owners.scan(self.captures, [TARGET, other])
        draft["release_matches"] = [DIGEST]
        draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
        save(self.draft, draft)
        case = draft["packages"][other]["candidates"][digest]
        with self.csv.open("a", newline="") as stream:
            csv.writer(stream).writerow([other, case["case_id"], digest, "1.json", case["output"]])
        result = self.bind()
        self.assertTrue(result["snapshot_checked"])
        self.assertFalse(result["owners"])
        self.assertEqual([u["store_checked"] for u in result["uses"][CPV]], [True, False])
        self.assertIn("missing or conflicting installed BUILD_ID", result["gaps"][CPV])

    def test_subset_and_cross_target(self):
        draft = self.prepare()
        draft["packages"]["app-test/other-1"] = {}
        save(self.draft, draft)
        self.assertFalse(self.bind()["snapshot_checked"])
        draft["packages"][CPV] = {}
        save(self.draft, draft)
        self.assertFalse(self.bind()["owners"])
        draft["owners"][CPV]["license"] = "GPL-3"
        save(self.draft, draft)
        with self.assertRaisesRegex(ValueError, "stale owner"):
            self.bind()

    def test_stale_or_invalid_inputs(self):
        draft = self.prepare()
        draft["snapshot"] = "0" * 64
        save(self.draft, draft)
        with self.assertRaisesRegex(ValueError, "stale"):
            self.bind()
        self.prepare()
        data = self.csv.read_bytes()
        for bad in (
            data + data.splitlines(True)[1],
            data.replace(b"1.json", b"../1.json"),
            data.replace(b"test,tool", b"wrong"),
            b"cpv\n",
        ):
            save(self.csv, bad)
            with self.assertRaises(ValueError):
                self.bind()
        save(self.csv, data)
        save(self.folder / "status", b"1")
        with self.assertRaisesRegex(ValueError, "failed build"):
            self.bind()
        save(self.folder / "status", b"0")
        for name in ("credit", "evidence.json", "base-recipes.json", "release.json"):
            path = self.work / name
            raw = path.read_bytes()
            save(path, raw + b" ")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                self.bind()
            save(path, raw)

    def test_invalid_debug_flags_and_identity(self):
        for values in (
            {"CFLAGS": "-O0 -O2 -g"},
            {"CXXFLAGS": "-O0 -g -g0"},
            {"RESTRICT": "fetch"},
            {"CATEGORY": "dev-libs"},
        ):
            with self.subTest(values=values), patch.dict(self.flags, values):
                self.prepare()
                with self.assertRaises(ValueError):
                    self.bind()
        for values in (
            {"cp": "net-libs/fake"},
            {"mode": "lld"},
            {"configuration": "release"},
            {"argv0": " "},
            {"cwd": "/var/tmp/portage/app-test/other-1/work"},
            {"env": {"PF": "other-1"}},
        ):
            with self.subTest(values=values), patch.dict(self.rec, values):
                self.prepare()
                with self.assertRaises(ValueError):
                    self.bind()


if __name__ == "__main__":
    unittest.main()
