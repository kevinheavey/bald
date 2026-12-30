"""Small private-format libmnl fixtures. No capture decisions are emitted."""

import csv
import io
import json
import tempfile
import unittest
from contextlib import redirect_stderr
from copy import deepcopy
from pathlib import Path
from unittest.mock import patch

import bind36 as b
from bind36 import CPV, parse, review_owners, sha, zstandard

TARGET = "app-test/consumer-1"
FLAGS = {"LICENSE": "MIT", "USE": "amd64", "RESTRICT": "", "CFLAGS": "-O0 -g", "CXXFLAGS": "-O0 -g"}


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data if isinstance(data, bytes) else json.dumps(data, sort_keys=True).encode())
    return path


class Batch:
    def __init__(self, root, work):
        self.work = work
        self.captures = root / "captures"
        self.folder = self.captures / TARGET.replace("/", "__")
        self.links = self.folder / "records/links-bfd"
        self.draft = root / "draft.json"
        self.csv = root / "candidates.csv"
        self.out = root / "supplement.json"
        self.flags = FLAGS.copy()
        mapping = parse((work / "mapping.json").read_bytes())
        shared = mapping["shared"]
        self.store = self.folder / "store"
        digest = shared["sha256"]
        self.object = self.store / digest[:2] / (digest + ".zst")
        self.base = mapping["installed"]["base"]
        self.package = {"cpv": CPV, **{k: self.base["flags"][k] for k in b.FIELDS}, "RESTRICT": ""}
        self.installed = {"target": TARGET, "packages": [self.package], "input_owners": {}}
        self.items = []
        for alias in shared["aliases"]:
            item = {
                "path": alias["path"],
                "symlinks": alias["symlinks"],
                "sha256": digest,
                "size": shared["size"],
                "real": shared["installed_path"],
            }
            self.items.append(item)
            for path in (item["path"], item["real"], item["symlinks"][0]["link"]):
                self.installed["input_owners"][path] = CPV
        self.rec = {
            "cwd": f"/var/tmp/portage/{TARGET}/work",
            "argv0": "ld",
            "args": ["main.o", "-lmnl", "@opts"],
            "inputs": [{"path": "main.o", "sha256": "1" * 64, "size": 12}, *self.items],
            "response_files": [{"path": "opts", "sha256": "2" * 64, "size": 5}],
            "flavor": "bfd",
            "mode": "bfd",
            "exit": 0,
            "depfile": True,
            "output": "with,comma",
            "output_kind": "exec",
            "output_size": 100,
            "output_sha256": "3" * 64,
        }
        write(self.folder / "status", b"0\n")

    def prepare(self, targets=(TARGET,), release=None):
        write(self.folder / "effective.json", self.flags)
        write(self.folder / "records/installed.json", self.installed)
        self.raw = write(self.links / "1.json", self.rec)
        self.digest = sha(self.raw.read_bytes())
        if release:
            args = [
                "review_owners.py",
                "--captures",
                str(self.captures),
                "--cpv",
                TARGET,
                "--release-objects",
                str(release),
                "--out",
                str(self.draft),
            ]
            with patch.object(b.sys, "argv", args):
                review_owners.main()
            draft = parse(self.draft.read_bytes())
        else:
            draft, inventory = review_owners.scan(self.captures, targets)
            draft["release_matches"] = sorted({i["sha256"] for i in self.items})
            draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
            write(self.draft, draft)
        case = draft["packages"][TARGET]["candidates"][self.digest]
        with self.csv.open("w", newline="") as stream:
            writer = csv.writer(stream)
            writer.writerow(b.HEADER)
            writer.writerow([TARGET, case["case_id"], self.digest, "1.json", case["output"]])
        return draft

    def join(self, store=None):
        return b.bind(self.captures, self.draft, self.csv, self.work, store)

    def cli(self, *extra):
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
                *extra,
            ]
        )


class Private(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        work = root / "work"
        data = b"fixture library"
        path = "/usr/lib64/libmnl.so"
        base = {
            "flags": dict.fromkeys(b.FIELDS, "fixture"),
            "saved": {"RESTRICT": ""},
            "ebuild_sha256": "e" * 64,
            "build_environment_sha256": "c" * 64,
        }
        base["flags"]["LICENSE"] = "LGPL-2.1"
        alias = {
            "path": path,
            "response_file": False,
            "symlinks": [{"link": path, "target": "libmnl.so.0.2.0"}],
        }
        shared = {
            "aliases": [alias],
            "installed_path": path + ".0.2.0",
            "sha256": sha(data),
            "size": len(data),
        }
        report = {
            "installed": {"base": base},
            "pins": {"base_tar_sha256": "b" * 64},
            "shared": shared,
            "notices": {"examples_only": []},
        }
        mapping = write(work / "mapping.json", report)
        recipe = write(work / "base-recipes.json", [{"cpv": CPV}])
        self.notice = write(work / "COPYING", b"notice")
        pin = {"path": "COPYING", "sha256": sha(self.notice.read_bytes())}
        owner = {
            "license": "LGPL-2.1",
            "restrict": "",
            "exceptions": [],
            "redistributable": False,
            "upstream": [pin],
            "texts": {"LGPL-2.1": pin},
        }
        evidence = {
            "owners": {CPV: owner},
            "files": {p.name: sha(p.read_bytes()) for p in [mapping, recipe]},
        }
        path = write(work / "evidence.json", evidence)
        self.enterContext(patch.object(b, "EVIDENCE", sha(path.read_bytes())))
        self.x = Batch(root, work)
        self.item = self.x.items[0]
        write(self.x.object, zstandard.compress(data))
        self.x.prepare()

    def test_cli_private_and_exclusive(self):
        x = self.x
        self.assertEqual(x.cli(), 0)
        self.assertEqual(x.out.stat().st_mode & 0o777, 0o600)
        raw = x.out.read_bytes()
        result = parse(raw)
        self.assertTrue(result["review_required"] and result["snapshot_checked"])
        self.assertIs(result["owners"][CPV]["redistributable"], False)
        self.assertNotIn("packages", result)
        self.assertNotIn("approved", result)
        [use] = result["uses"][CPV]
        self.assertEqual(
            (use["capture_sha256"], use["group"], use["index"]), (x.digest, "inputs", 1)
        )
        self.assertTrue(use["store_checked"])
        self.assertIn("Missing private", str(result["gaps"]))
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
            x.cli()
        self.assertEqual(error.exception.code, 2)
        self.assertEqual(x.out.read_bytes(), raw)

    def test_pinned_stage(self):
        for file in ("evidence.json", "mapping.json", "base-recipes.json", "COPYING"):
            p = self.x.work / file
            raw = p.read_bytes()
            p.write_bytes(raw + b" ")
            with self.subTest(file=file), self.assertRaisesRegex(ValueError, "SHA-256"):
                self.x.join()
            p.write_bytes(raw)

    def test_selection_and_snapshot(self):
        x = self.x
        header, line = x.csv.read_text().splitlines()
        for value in (
            "",
            line,
            header,
            header + "\n" + line + "\n" + line,
            header + "\n" + line.replace("1.json", "../1.json"),
            header + "\n" + line.replace("with,comma", "wrong"),
        ):
            x.csv.write_text(value + "\n")
            with self.subTest(value=value), self.assertRaises(ValueError):
                x.join()
        draft = x.prepare()
        draft["packages"][TARGET]["candidates"][x.digest]["role"] = "shipped"
        write(x.draft, draft)
        with self.assertRaisesRegex(ValueError, "edited"):
            x.join()
        x.prepare()
        write(x.raw, {**x.rec, "extra": "changed"})
        with self.assertRaisesRegex(ValueError, "stale"):
            x.join()

    def test_wrong_path_owner_hash_or_group(self):
        x = self.x
        for key, value in [
            ("path", "//usr/lib64/libmnl.so"),
            ("size", 0),
            ("sha256", "4" * 64),
            ("symlinks", []),
            ("real", "/tmp/libmnl.so"),
            ("owner", TARGET),
        ]:
            with self.subTest(key=key), patch.dict(self.item, {key: value}):
                x.prepare()
                self.assertFalse(x.join()["owners"])
        x.rec["response_files"].append(x.rec["inputs"].pop())
        x.rec["args"].append("@" + self.item["path"])
        x.prepare()
        self.assertFalse(x.join()["owners"])

    def test_wrong_build_and_terms(self):
        x = self.x
        for key in (*b.FIELDS, *b.HASHES, "environment_sha256", "RESTRICT"):
            with self.subTest(key=key), patch.dict(x.package, {key: "mirror"}):
                x.prepare()
                result = x.join()
                self.assertFalse(result["owners"])
                self.assertIn(key, str(result["gaps"]))
        x.package.update({key: x.base[key] for key in b.HASHES})
        x.prepare()
        self.assertFalse(x.join()["gaps"][CPV])

    def test_missing_restrict(self):
        x = self.x
        del x.package["RESTRICT"]
        x.prepare()
        self.assertEqual(x.cli(), 1)
        self.assertNotIn("restrict", parse(x.out.read_bytes())["owners"][CPV])

    def test_no_match_or_release_membership(self):
        x = self.x
        x.items.clear()
        x.prepare()
        self.assertIn("missing release match", str(x.join()["gaps"]))
        x.rec["inputs"].pop()
        x.prepare()
        self.assertEqual(x.cli(), 1)
        self.assertFalse(parse(x.out.read_bytes())["owners"])

    def test_exact_owner_and_conflicting_paths(self):
        x = self.x
        paths = x.installed["input_owners"]
        for change in ({self.item["real"]: TARGET}, {self.item["path"]: "net-libs/libmnl-1.0.4"}):
            with patch.dict(paths, change):
                x.prepare()
                self.assertFalse(x.join()["owners"])
        paths.pop(self.item["real"])
        x.prepare()
        self.assertFalse(x.join()["owners"])
        paths.clear()
        x.prepare()
        self.assertFalse(x.join()["owners"])

    def test_repeated_use_withholds_owner(self):
        x = self.x
        bad = {**self.item, "path": "/usr/local/lib/libmnl.so"}
        x.rec["inputs"].append(bad)
        x.prepare()
        self.assertEqual(x.cli(), 1)
        result = parse(x.out.read_bytes())
        self.assertEqual(len(result["uses"][CPV]), 2)
        self.assertFalse(result["owners"])
        self.assertIn("unverified path", str(result["gaps"]))

    def test_unselected_record_does_not_contribute(self):
        x = self.x
        other = {**x.rec, "args": ["a.o", "-lmnl", "@opts"], "output": "other"}
        write(x.links / "other.json", other)
        x.rec["inputs"] = x.rec["inputs"][:1]
        x.prepare()
        self.assertFalse(x.join()["uses"][CPV])

    def test_symlinked_capture_rejected(self):
        x = self.x
        other = x.raw.rename(x.folder / "copy")
        x.raw.symlink_to(other)
        with self.assertRaisesRegex(ValueError, "unsafe"):
            x.join()

    def test_store_modes(self):
        x = self.x
        other = x.store.rename(x.folder.parent / "shared")
        self.assertEqual(x.cli(), 1)
        self.assertFalse(parse(x.out.read_bytes())["uses"][CPV][0]["store_checked"])
        self.assertTrue(x.join(other)["uses"][CPV][0]["store_checked"])
        path = other / x.object.relative_to(x.store)
        good = path.read_bytes()
        for bad in [good[:-1], good + good, zstandard.compress(b"other")]:
            path.write_bytes(bad)
            with self.assertRaises((ValueError, zstandard.ZstdError)):
                x.join(other)
        path.rename(other / "blob")
        path.symlink_to(other / "blob")
        with self.assertRaisesRegex(ValueError, "unsafe file"):
            x.join(other)

    def test_bad_capture(self):
        x = self.x
        for changes in [{"mode": "lld"}, {"cwd": "/other"}, {"args": ["main.o"]}]:
            with patch.dict(x.rec, changes):
                x.prepare()
                with self.assertRaises(ValueError):
                    x.join()
        for changes in [
            {"CFLAGS": "-O0 -g -O1"},
            {"CXXFLAGS": "-O0 -g -g0"},
            {"RESTRICT": "fetch"},
        ]:
            with patch.dict(x.flags, changes):
                x.prepare()
                with self.assertRaises(ValueError):
                    x.join()
        write(x.folder / "status", b"1")
        with self.assertRaisesRegex(ValueError, "build failed"):
            x.join()

    def test_partial_and_conflicting_batch(self):
        x = self.x
        other = TARGET + "-r1"
        folder = x.captures / other.replace("/", "__")
        write(folder / "status", b"0")
        write(folder / "effective.json", x.flags)
        installed = deepcopy(x.installed)
        installed["target"] = other
        installed["packages"][0]["BUILD_TIME"] = "9999"
        write(folder / "records/installed.json", installed)
        write(
            folder / "records/links-bfd/2.json", {**x.rec, "cwd": f"/var/tmp/portage/{other}/work"}
        )
        draft = x.prepare((TARGET, other))
        partial = x.join()
        self.assertFalse(partial["snapshot_checked"])
        self.assertIn(CPV, partial["owners"])
        [(digest, case)] = draft["packages"][other]["candidates"].items()
        with x.csv.open("a", newline="") as stream:
            csv.writer(stream).writerow([other, case["case_id"], digest, "2.json", case["output"]])
        result = x.join(x.store)
        self.assertTrue(result["snapshot_checked"])
        self.assertEqual(len(result["uses"][CPV]), 2)
        self.assertFalse(result["owners"])


if __name__ == "__main__":
    unittest.main()
