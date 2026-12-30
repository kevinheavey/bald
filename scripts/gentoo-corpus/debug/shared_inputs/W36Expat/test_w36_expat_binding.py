"""Private-format fixtures for the Expat binder. No real capture or approval."""

import csv
import io
import json
import subprocess
import sys
import tempfile
import unittest
from contextlib import redirect_stderr
from pathlib import Path
from unittest.mock import patch

import zstandard

import bind36 as b
from bind36 import CPV, parse, sha
from expat_installed import LIB

TARGET = "app-test/consumer-1"
LINK = "/usr/lib64/libexpat.so"
PAYLOAD = b"synthetic expat library"


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(
        value if isinstance(value, bytes) else json.dumps(value, sort_keys=True).encode()
    )
    return path


class Batch:
    def __init__(self, root, work, report, target=TARGET):
        self.root = root
        self.work = work
        self.captures = root / "captures"
        self.target = target
        self.folder = self.captures / target.replace("/", "__")
        self.record = self.folder / "records/links-bfd/a.json"
        self.draft = root / "draft.json"
        self.csv = root / "selected.csv"
        self.out = root / "binding.json"
        self.flags = dict(
            LICENSE="MIT", USE="amd64", RESTRICT="", CFLAGS="-O0 -g", CXXFLAGS="-O0 -g2"
        )
        self.package = dict(report["base"]["flags"], cpv=CPV)
        self.installed = dict(target=target, packages=[self.package], input_owners={LIB: CPV})
        [obj] = report["inputs"].values()
        self.blob = self.folder / "store" / obj["sha256"][:2] / (obj["sha256"] + ".zst")
        self.rec = dict(
            cwd=f"/var/tmp/portage/{target}/work",
            argv0="ld",
            args=["main.o", "@opts"],
            inputs=[dict(path="main.o", sha256="a" * 64, size=20)],
            response_files=[dict(path="opts", sha256="b" * 64, size=10)],
            flavor="bfd",
            mode="bfd",
            exit=0,
            output="test,tool",
            output_kind="exec",
            output_size=89,
            output_sha256="c" * 64,
            depfile=True,
        )
        for name, alias in obj["aliases"].items():
            if alias["issues"]:
                continue
            entry = dict(path=name, sha256=obj["sha256"], size=obj["size"])
            if alias["real"]:
                entry.update(real=alias["real"], symlinks=alias["symlinks"])
            self.rec["inputs"].append(entry)
            self.installed["input_owners"][name] = CPV
        self.digest = obj["sha256"]
        save(self.folder / "status", b"0\n")

    def prepare(self, release=None, targets=None):
        save(self.folder / "records/installed.json", self.installed)
        save(self.folder / "effective.json", self.flags)
        save(self.record, self.rec)
        if release:
            subprocess.run(
                [
                    sys.executable,
                    "-B",
                    b.review_owners.__file__,
                    "--captures",
                    self.captures,
                    "--cpv",
                    self.target,
                    "--release-objects",
                    release,
                    "--out",
                    self.draft,
                ],
                check=True,
            )
            draft = parse(self.draft.read_bytes())
        else:
            draft, inventory = b.review_owners.scan(self.captures, targets or [self.target])
            draft["release_matches"] = [self.digest]
            draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
            save(self.draft, draft)
        self.raw_sha = sha(self.record.read_bytes())
        self.case = draft["packages"][self.target]["candidates"][self.raw_sha]
        with self.csv.open("w", newline="") as stream:
            writer = csv.writer(stream)
            writer.writerow(b.HEADER)
            writer.writerow(
                [self.target, self.case["case_id"], self.raw_sha, "a.json", self.rec["output"]]
            )
        return draft

    def run(self, *extra):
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

    def join(self):
        return b.bind(self.captures, self.draft, self.csv, self.work)


class Local(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        work = root / "stage"
        notice = dict(path="COPYING", sha256=sha(b"notice"))
        save(work / "COPYING", b"notice")
        owner = dict(license="MIT", restrict="test", upstream=[notice], texts={}, exceptions=[])
        base = dict(
            flags=dict(BUILD_TIME="1", USE="amd64 unicode", LICENSE="MIT", RESTRICT="test"),
            ebuild_sha256="1" * 64,
            build_environment_sha256="2" * 64,
        )
        links = [dict(link=LINK, target=Path(LIB).name)]
        aliases = {
            LINK: dict(real=LIB, symlinks=links, issues=[]),
            LIB: dict(real="", symlinks=[], issues=[]),
        }
        digest = sha(PAYLOAD)
        shared = dict(sha256=digest, size=len(PAYLOAD), installed_path=LIB, aliases=aliases)
        for filename in ("base-recipes.json", "references.json"):
            save(work / filename, [])
        self.report = dict(
            owners={CPV: owner},
            documentation=dict(texts={}, upstream=[]),
            base=base,
            debug_target={"internal_notices": []},
            inputs={digest: shared},
            references_sha256=sha(b"[]"),
            base_recipes_sha256=sha(b"[]"),
            pilot_provenance=b.validate.PINS,
        )
        self.evidence = save(work / "evidence.json", self.report)
        self.enterContext(patch.object(b, "EVIDENCE", sha(self.evidence.read_bytes())))
        self.x = Batch(root, work, self.report)
        save(self.x.blob, zstandard.compress(PAYLOAD))

    def rejected(self):
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as exc:
            self.x.run()
        self.assertEqual(exc.exception.code, 2)
        self.assertFalse(self.x.out.exists())

    def test_success_and_no_overwrite(self):
        x = self.x
        x.prepare()
        self.assertEqual(x.run(), 0)
        self.assertEqual(x.out.stat().st_mode & 0o777, 0o600)
        raw = x.out.read_bytes()
        report = parse(raw)
        self.assertTrue(report["review_required"] and report["snapshot_checked"])
        self.assertFalse(report["owners"][CPV]["redistributable"])
        self.assertNotIn("packages", report)
        self.assertTrue(any("Missing private" in gap for gap in report["gaps"][CPV]))
        self.assertEqual([r["index"] for r in report["uses"][CPV]], [1, 2])
        self.assertTrue(all(r["store_checked"] for r in report["uses"][CPV]))
        with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            x.run()
        self.assertEqual(raw, x.out.read_bytes())

    def test_subset(self):
        x = self.x
        other = Batch(x.root, x.work, self.report, "app-test/another-1")
        other.prepare()
        x.prepare(targets=[x.target, other.target])
        other.folder.rename(x.root / "not-selected")
        result = x.join()
        self.assertFalse(result["snapshot_checked"])
        self.assertEqual(list(result["targets"]), [x.target])
        self.assertIn(CPV, result["owners"])

    def test_stale_draft_or_raw_record(self):
        x = self.x
        draft = x.prepare()
        x.case["role"] = "test"
        save(x.draft, draft)
        self.rejected()
        x.prepare()
        x.record.write_bytes(x.record.read_bytes() + b"\n")
        self.rejected()

    def test_selection_and_identity(self):
        x = self.x
        x.prepare()
        raw = x.csv.read_bytes()
        for bad in (
            raw + raw.splitlines(keepends=True)[1],
            raw.replace(b"cpv,", b"owner,"),
            raw.replace(b"a.json", b"../a.json"),
            raw.replace(b"test,tool", b"other"),
            raw.replace(x.case["case_id"].encode(), b"0" * 24),
            raw.replace(x.raw_sha.encode(), b"a" * 64),
        ):
            with self.subTest(bad=bad):
                x.csv.write_bytes(bad)
                self.rejected()

    def test_invalid_capture(self):
        x = self.x
        for k, value in (
            ("CFLAGS", "-O0 -g -O2"),
            ("CXXFLAGS", "-O0 -g -g0"),
            ("RESTRICT", "bindist"),
        ):
            with patch.dict(x.flags, {k: value}):
                x.prepare()
                self.rejected()
        x.rec["args"].append("@missing")
        x.prepare()
        self.rejected()
        x.rec["args"].pop()
        x.prepare()
        save(x.folder / "status", b"1")
        self.rejected()

    def test_one_conflict_withholds_all(self):
        x = self.x
        alias = x.rec["inputs"][1]
        for field, changes in (
            (alias, dict(path="/lib64/libexpat.so")),
            (alias, dict(sha256="4" * 64)),
            (alias, dict(real=LINK)),
            (alias, dict(symlinks=[])),
            (alias, dict(size=1)),
            (alias, dict(owner="dev-libs/expat-2.10.0")),
            (x.installed["input_owners"], {LINK: "other/package-2"}),
            (x.package, dict(RESTRICT="")),
            (x.package, dict(BUILD_TIME="2")),
            (x.package, dict(USE="amd64")),
            (x.package, dict(environment_sha256="0" * 64)),
        ):
            with self.subTest(changes=changes), patch.dict(field, changes):
                x.prepare()
                result = x.join()
                self.assertFalse(result["owners"])
                self.assertTrue(any(r["issues"] for r in result["uses"][CPV]))
        del x.package["RESTRICT"]
        x.prepare()
        self.assertEqual(x.run(), 1)
        self.assertFalse(parse(x.out.read_bytes())["owners"])

    def test_no_owner_and_response_file(self):
        x = self.x
        alias = x.rec["inputs"][1]
        del x.rec["inputs"][1:]
        x.prepare()
        self.assertFalse(x.join()["owners"])
        x.rec["response_files"].append(alias)
        x.rec["args"].append("@" + LINK)
        x.prepare()
        result = x.join()
        self.assertFalse(result["owners"])
        self.assertIn("unexpected response file", result["gaps"][CPV])

    def test_store_corruption_links_and_absence(self):
        x = self.x
        x.prepare()
        data = x.blob.read_bytes()
        for broken in (data[:-1], data + zstandard.compress(b""), zstandard.compress(b"changed")):
            save(x.blob, broken)
            self.rejected()
        x.blob.unlink()
        self.rejected()
        x.blob.symlink_to(save(x.root / "elsewhere", data))
        self.rejected()
        x.blob.unlink()
        save(x.blob, data)
        store = x.root / "shared"
        (x.folder / "store").rename(store)
        self.assertEqual(x.run(), 1)
        result = parse(x.out.read_bytes())
        self.assertFalse(any(r["store_checked"] for r in result["uses"][CPV]))
        self.assertFalse(result["owners"][CPV]["redistributable"])
        self.assertIn("Private store absent", result["gaps"][CPV][-1])
        x.out = x.root / "shared-result.json"
        self.assertEqual(x.run("--store", str(store)), 0)

    def test_record_and_metadata_identity(self):
        x = self.x
        for entry, field, wrong in (
            (x.rec, "case_id", "0" * 24),
            (x.rec, "cpv", "app-test/unrelated-2"),
            (x.rec, "mode", "lld"),
            (x.flags, "PF", "unrelated-2"),
            (x.rec, "cwd", "/var/tmp/portage/app-test/consumer-123/work"),
        ):
            with self.subTest(field=field), patch.dict(entry, {field: wrong}):
                x.prepare()
                self.rejected()
        x.prepare()
        external = x.root / "other-record"
        x.record.rename(external)
        x.record.symlink_to(external)
        self.rejected()

    def test_private_build_hashes(self):
        x = self.x
        x.package.update(ebuild_sha256="1" * 64, environment_sha256="2" * 64)
        x.prepare()
        result = x.join()
        self.assertIn(CPV, result["owners"])
        self.assertEqual(result["gaps"][CPV], [])
        x.package.update(ebuild_sha256="0" * 64)
        x.prepare()
        self.assertFalse(x.join()["owners"])

    def test_missing_release_match_and_stale_projection(self):
        x = self.x
        other = Batch(x.root, x.work, self.report, "app-test/another-1")
        other.prepare()
        draft = x.prepare(targets=[other.target, x.target])
        draft["release_matches"] = []
        save(x.draft, draft)
        result = x.join()
        self.assertFalse(result["owners"])
        self.assertIn("missing release match", result["gaps"][CPV])
        x.case["suggested_role"] = "shipped"
        save(x.draft, draft)
        self.rejected()

    def test_modified_evidence(self):
        x = self.x
        x.prepare()
        for name in ("evidence.json", "base-recipes.json", "references.json", "COPYING"):
            path = x.work / name
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            self.rejected()
            path.write_bytes(raw)


if __name__ == "__main__":
    unittest.main()
