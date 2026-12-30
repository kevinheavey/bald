"""Small offline controls for the W36 installed zlib join."""

import contextlib
import csv
import io
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import bind36 as bind
import zstandard
from bind36 import ZLIB, review_owners, sha

CONSUMER = "dev-test/viewer-1.0"
LIB = "/usr/lib64/libz.so.1.4"
ALIAS = "/usr/lib64/libz.so"
CHAIN = [{"link": ALIAS, "target": "libz.so.1.4"}]
DATA = b"mock library"
DIGEST = sha(DATA)
FLAGS = {
    "LICENSE": "ZLIB",
    "USE": "abi_x86_64",
    "SLOT": "0/1",
    "BUILD_ID": "1",
    "CFLAGS": "-O2 -pipe",
    "BINPKGMD5": "f" * 32,
}
EFFECTIVE = {
    "CFLAGS": "-O0 -g",
    "CXXFLAGS": "-O0 -g3",
    "LDFLAGS": "-Wl,-O1",
    "RESTRICT": "",
    "USE": "",
    "LICENSE": "MIT",
}


def write(path, obj):
    data = (json.dumps(obj, sort_keys=True) + "\n").encode()
    path.write_bytes(data)
    return sha(data)


def draft_files(work, targets, matches):
    draft, inventory = review_owners.scan(work, targets)
    draft["release_matches"] = sorted(matches)
    draft["snapshot"] = sha(json.dumps([draft, inventory], sort_keys=True).encode())
    write(work / "draft.json", draft)
    with (work / "candidates.csv").open("w", newline="") as stream:
        csv_out = csv.writer(stream)
        csv_out.writerow(bind.HEADER)
        for cpv, package in draft["packages"].items():
            for digest, case in package["candidates"].items():
                csv_out.writerow(
                    [cpv, case["case_id"], digest, case["record"], case["output"]]
                )
    return draft


def run_cli(work, stage, out, *extra):
    return bind.main(
        [
            "--captures",
            str(work),
            "--draft",
            str(work / "draft.json"),
            "--candidates",
            str(work / "candidates.csv"),
            "--work",
            str(stage),
            "--out",
            str(out),
            *map(str, extra),
        ]
    )


class Binding(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.work = w = Path(tmp.name).resolve()
        self.stage = stage = w / "stage"
        stage.mkdir()
        (stage / "LICENSE").write_bytes(b"notice")
        (stage / "references.jsonl").write_bytes(b"")
        self.source = {
            "base_recipes_sha256": write(stage / "base-recipes.json", [{"cpv": ZLIB}]),
            "references": {"sha256": sha(b"")},
            "gaps": [],
            "base_tar_sha256": "c" * 64,
            "source": {"related_notices": []},
            "owners": {
                ZLIB: {
                    "license": "ZLIB",
                    "restrict": "",
                    "exceptions": [],
                    "upstream": [{"path": "LICENSE", "sha256": sha(b"notice")}],
                    "texts": {},
                }
            },
            "aliases": [{"path": ALIAS, "symlinks": CHAIN, "issues": []}],
            "reference": {
                "base": {
                    "library": {"path": LIB, "size": len(DATA), "sha256": DIGEST},
                    "flags": FLAGS,
                    "saved_restrict": "",
                    **{k: "a" * 64 for k in bind.HASHES},
                }
            },
        }
        self.enterContext(
            patch.object(bind, "EVIDENCE", write(stage / "evidence.json", self.source))
        )
        self.folder = w / CONSUMER.replace("/", "__")
        self.links = self.folder / "records/links-bfd"
        self.links.mkdir(parents=True)
        (self.folder / "status").write_text("0\n")
        self.inst = {
            "target": CONSUMER,
            "packages": [dict(FLAGS, cpv=ZLIB, RESTRICT="")],
            "input_owners": {LIB: ZLIB, ALIAS: ZLIB},
        }
        self.item = {
            "path": ALIAS,
            "real": LIB,
            "symlinks": CHAIN,
            "size": len(DATA),
            "sha256": DIGEST,
        }
        self.raw = {
            "argv0": "ld",
            "args": ["-o", "foo,so", "-lz"],
            "flavor": "bfd",
            "depfile": True,
            "cwd": f"/var/tmp/portage/{CONSUMER}/work",
            "output": "foo,so",
            "exit": 0,
            "output_sha256": "5" * 64,
            "output_kind": "dyn",
            "output_size": 100,
            "inputs": [self.item],
        }
        self.store = self.folder / "store"
        self.blob = self.store / DIGEST[:2] / (DIGEST + ".zst")
        self.blob.parent.mkdir(parents=True)
        self.blob.write_bytes(zstandard.compress(DATA))
        self.out = w / "bound.json"
        self.prepare()

    def prepare(self, matches=(DIGEST,), flags=EFFECTIVE):
        write(self.folder / "effective.json", flags)
        write(self.folder / "records/installed.json", self.inst)
        write(self.links / "case.json", self.raw)
        self.draft = draft_files(self.work, [CONSUMER], matches)

    def report(self, exit_code=0, *extra):
        self.assertEqual(run_cli(self.work, self.stage, self.out, *extra), exit_code)
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o600)
        result = json.loads(self.out.read_bytes())
        self.assertTrue(result["review_required"])
        self.assertNotIn("packages", result)
        return result

    def invalid(self, *extra):
        with (
            contextlib.redirect_stderr(io.StringIO()),
            self.assertRaises(SystemExit) as error,
        ):
            run_cli(self.work, self.stage, self.out, *extra)
        self.assertEqual(error.exception.code, 2)
        self.assertFalse(self.out.exists())

    def test_positive_join_keeps_gaps_and_no_decisions(self):
        report = self.report()
        self.assertTrue(report["snapshot_checked"])
        [use] = report["uses"][ZLIB]
        self.assertTrue(use["store_checked"])
        self.assertEqual(use["index"], 0)
        self.assertEqual(
            use["capture_sha256"], sha((self.links / "case.json").read_bytes())
        )
        self.assertEqual(report["owners"][ZLIB]["restrict"], "")
        self.assertFalse(report["owners"][ZLIB]["redistributable"])
        self.assertIn("hashes incomplete", str(report["gaps"]))
        self.assertNotIn("approved", self.out.read_text())
        old = self.out.read_bytes()
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            self.report()
        self.assertEqual(old, self.out.read_bytes())

    def test_no_restrict_or_store_never_inferred(self):
        del self.inst["packages"][0]["RESTRICT"]
        self.store.rename(self.work / "shared")
        self.prepare()
        result = self.report(1)
        self.assertNotIn("restrict", result["owners"][ZLIB])
        self.assertIn("store absent", str(result["gaps"]))
        self.assertFalse(result["uses"][ZLIB][0]["store_checked"])

    def test_shared_store_and_environment_alias(self):
        self.store.rename(self.work / "shared")
        self.inst["packages"][0].update(
            ebuild_sha256="a" * 64,
            environment_sha256="a" * 64,
            contents_sha256="a" * 64,
        )
        self.prepare()
        report = self.report(0, "--store", self.work / "shared")
        self.assertNotIn("hashes incomplete", str(report["gaps"]))

    def test_stale_metadata_record_and_draft(self):
        for path in [
            self.folder / "effective.json",
            self.folder / "records/installed.json",
            self.links / "case.json",
            self.folder / "status",
        ]:
            with self.subTest(path=path):
                old = path.read_bytes()
                path.write_bytes(old + (b"1" if path.name == "status" else b"\n"))
                self.invalid()
                path.write_bytes(old)
        self.draft["owners"][ZLIB]["redistributable"] = True
        write(self.work / "draft.json", self.draft)
        self.invalid()

    def test_tampered_evidence_files_or_links(self):
        for name in (
            "LICENSE",
            "references.jsonl",
            "base-recipes.json",
            "evidence.json",
        ):
            with self.subTest(name=name):
                path = self.stage / name
                saved = path.read_bytes()
                path.write_bytes(saved + b" ")
                self.invalid()
                path.write_bytes(saved)
        other = self.work / "other"
        (self.stage / "LICENSE").rename(other)
        (self.stage / "LICENSE").symlink_to(other)
        self.invalid()

    def test_invalid_selection(self):
        path = self.work / "candidates.csv"
        header, row = path.read_text().splitlines()
        for text in [
            header,
            row,
            f"{header}\n{row}\n{row}",
            f"{header}\n{row},oops",
            f"{header}\n{row.replace('case.json', '../case.json')}",
            f"{header}\n{row.replace('foo,so', 'other')}",
            f"{header}\n{row.replace(row.split(',')[1], 'b' * 24)}",
        ]:
            with self.subTest(text=text):
                path.write_text(text)
                self.invalid()

    def test_conflict_withholds_even_with_another_matching_input(self):
        # Repeated spelling and digest can pass the candidate scan even when
        # one of the two observations has an inconsistent chain.
        self.raw["inputs"].append(dict(self.item, symlinks=[]))
        self.prepare()
        result = self.report(1)
        self.assertFalse(result["owners"])
        self.assertEqual([r["index"] for r in result["uses"][ZLIB]], [0, 1])
        self.assertIn("symlink", str(result["gaps"]))

    def test_wrong_build_or_terms_withheld(self):
        for field, value in (
            ("RESTRICT", "bindist"),
            ("LICENSE", "MIT"),
            ("BUILD_ID", "2"),
            ("USE", "minizip"),
            ("environment_sha256", "0" * 64),
            ("BINPKGMD5", None),
            ("contents_sha256", "0" * 64),
            ("FFLAGS", "-O3"),
            ("A", "zlib-1.4.tar.xz extra"),
            ("ebuild_sha256", "0" * 64),
            ("RESTRICT", None),
        ):
            with self.subTest(field=field):
                self.inst["packages"] = [dict(FLAGS, cpv=ZLIB, RESTRICT="")]
                self.inst["packages"][0][field] = value
                self.prepare()
                self.assertFalse(self.report(1)["owners"])
                self.out.unlink()

    def test_subset_rescans_only_selected_packages_and_owners(self):
        original = (self.work / "candidates.csv").read_bytes()
        second = "dev-test/second-2"
        folder = self.work / second.replace("/", "__")
        (folder / "records/links-bfd").mkdir(parents=True)
        write(folder / "records/installed.json", dict(self.inst, target=second))
        write(folder / "effective.json", EFFECTIVE)
        write(
            folder / "records/links-bfd/other.json",
            dict(self.raw, cwd=f"/var/tmp/portage/{second}/work"),
        )
        draft = draft_files(self.work, [CONSUMER, second], [DIGEST])
        folder.rename(self.work / "unavailable")
        (self.work / "candidates.csv").write_bytes(original)
        result = self.report()
        self.assertFalse(result["snapshot_checked"])
        self.assertEqual(list(result["targets"]), [CONSUMER])
        self.assertIn("Global draft", str(result["gaps"]))
        self.out.unlink()
        draft["owners"][ZLIB]["observations"][CONSUMER]["license"] = "MIT"
        write(self.work / "draft.json", draft)
        self.invalid()

    def test_owner_is_also_a_target(self):
        # A draft containing zlib as a separate target cannot bind this shared owner.
        self.draft["packages"][ZLIB] = {}
        write(self.work / "draft.json", self.draft)
        report = self.report(1)
        self.assertFalse(report["owners"])
        self.assertIn("draft target", str(report["gaps"]))

    def test_conflicting_build_claims(self):
        self.inst["base_tar_sha256"] = "b" * 64
        self.inst["packages"][0].update(
            build_environment_sha256="0" * 64, environment_sha256="a" * 64
        )
        self.prepare()
        report = self.report(1)
        self.assertFalse(report["owners"])
        self.assertIn("base tar", str(report["gaps"]))
        self.assertIn("build_environment_sha256", str(report["gaps"]))

    def test_other_version_or_conflicting_path_withholds_all(self):
        other = "sys-libs/zlib-1.3.1"
        self.inst["packages"].append(dict(FLAGS, cpv=other))
        self.inst["input_owners"]["/usr/lib64/other"] = other
        self.raw["inputs"].append(
            {"path": "/usr/lib64/other", "sha256": "1" * 64, "size": 4}
        )
        self.prepare()
        report = self.report(1)
        self.assertFalse(report["owners"])
        self.assertEqual(
            [r["proposed_owner"] for r in report["uses"][ZLIB]], [ZLIB, other]
        )

    def test_exact_link_order_and_root_metadata(self):
        self.raw["root_symlinks"] = []
        self.prepare()
        self.invalid()
        del self.raw["root_symlinks"]
        self.item["symlinks"] = [{"link": "/lib64", "target": "usr/lib64"}, *CHAIN]
        self.prepare()
        self.assertFalse(self.report(1)["owners"])

    def test_bad_input_and_missing_claims(self):
        for change in (
            {"real": "/wrong"},
            {"sha256": "0" * 64},
            {"size": 42},
            {"path": "/unknown"},
            {"owner": "dev-test/other-3"},
        ):
            with self.subTest(change=change):
                self.raw["inputs"] = [dict(self.item, **change)]
                self.prepare()
                self.assertFalse(self.report(1)["owners"])
                self.out.unlink()
        self.raw["inputs"] = [self.item]
        self.inst["input_owners"] = {}
        self.prepare()
        self.assertFalse(self.report(1)["owners"])

    def test_unrelated_input_never_emits(self):
        self.raw["inputs"] = [{"path": "foo.o", "sha256": "3" * 64, "size": 1}]
        self.prepare(matches=[])
        self.assertFalse(self.report(1)["owners"])

    def test_missing_release_match(self):
        self.prepare(matches=[])
        self.assertFalse(self.report(1)["owners"])

    def test_response_and_bad_output(self):
        self.raw["inputs"] = [{"path": "foo.o", "sha256": "3" * 64, "size": 1}]
        self.raw["response_files"] = [self.item]
        self.prepare()
        self.invalid()
        self.raw["args"].append("@" + ALIAS)
        self.prepare()
        self.assertFalse(self.report(1)["owners"])
        self.out.unlink()
        self.raw["args"] = ["-o", "other"]
        self.raw["response_files"] = []
        self.prepare()
        self.invalid()

    def test_corrupt_missing_or_linked_store(self):
        good = self.blob.read_bytes()
        for bad in (
            good[:-1],
            good + zstandard.compress(b""),
            zstandard.compress(b"x" * len(DATA)),
        ):
            self.blob.write_bytes(bad)
            self.invalid()
        self.blob.unlink()
        self.invalid()
        other = self.work / "saved.zst"
        other.write_bytes(good)
        self.blob.symlink_to(other)
        self.invalid()

    def test_target_debug_flags(self):
        for flags in [
            dict(EFFECTIVE, CFLAGS="-O0 -g -O2"),
            dict(EFFECTIVE, CXXFLAGS="-O0 -g0"),
            dict(EFFECTIVE, RESTRICT="fetch"),
            dict(EFFECTIVE, PF="wrong-1"),
        ]:
            self.prepare(flags=flags)
            self.invalid()


if __name__ == "__main__":
    unittest.main()
