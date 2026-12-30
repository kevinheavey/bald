"""Offline W36Bg binding tests. Fixtures are synthetic and never decisions."""

import contextlib
import csv
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

import zstandard

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import review_owners
from pilot.wave32part07.bind_captures import HEADER
from review_owners import parse, sha
from shared_inputs.W36Bg import bind36
from shared_inputs.W36Bg.bind36 import CPV

TARGET = "sys-process/bcron-0.11"
SECOND = "net-mail/relay-ctrl-3.2"
SO = "/usr/lib64/bglibs/libbg.so"
REAL = "/usr/lib64/libbg.so.2.0.0"
CLI = "/usr/lib64/bglibs/libbg-cli.a"


def write(path, value):
    data = json.dumps(value, sort_keys=True).encode()
    path.write_bytes(data)
    return sha(data)


def read(path):
    return parse(path.read_bytes())


def select(draft, csv_file, targets):
    with csv_file.open("w", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(HEADER)
        for cpv in targets:
            for digest, candidate in draft["packages"][cpv]["candidates"].items():
                writer.writerow([cpv, candidate["case_id"], digest, candidate["record"],
                                 candidate["output"]])


def store_file(store, data):
    digest = sha(data)
    path = store / digest[:2] / (digest + ".zst")
    path.parent.mkdir(parents=True, exist_ok=True)
    zstd = zstandard.ZstdCompressor()
    path.write_bytes(zstd.compress(data[:2]) + zstd.compress(data[2:]))
    return path


class Capture:
    def __init__(self, root, report, flags, cpv=TARGET, output="bcrontab"):
        folder = root / cpv.replace("/", "__")
        self.folder = folder
        self.links = folder / "records/links-bfd"
        self.links.mkdir(parents=True)
        (folder / "status").write_bytes(b"0\n")
        self.effective = dict(LICENSE="GPL-2", RESTRICT="", USE="", CFLAGS="-O0 -g -pipe",
                              CXXFLAGS="-O0 -g -pipe")
        self.flags = dict(flags, cpv=CPV, RESTRICT="")
        self.paths = {SO: CPV, CLI: CPV, REAL: CPV}
        self.installed = dict(target=cpv, packages=[self.flags], input_owners=self.paths)
        inputs = []
        for name in (CLI, SO):
            obj = report["paths"][name]
            item = dict(path=name, sha256=obj["sha256"], size=obj["size"])
            if obj["real_path"]:
                item.update(real=obj["real_path"], symlinks=list(obj["symlinks"]))
            inputs.append(item)
        self.rec = dict(cpv=cpv, argv0="ld.bfd", args=["-o", output, "a.o"],
                        cwd=f"/var/tmp/portage/{cpv}/work/{cpv.split('/')[1]}",
                        flavor="bfd", exit=0, depfile=True, output=output, output_kind="exec",
                        output_size=1032, output_sha256="f" * 64, inputs=inputs)
        self.save()

    def save(self):
        write(self.folder / "effective.json", self.effective)
        write(self.folder / "records/installed.json", self.installed)
        write(self.links / "case.json", self.rec)


class Binding(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.captures = self.root / "captures"
        self.draft = self.root / "draft.json"
        self.csv = self.root / "candidates.csv"
        self.work = self.root / "work"
        self.notice = self.work / "sources/W36Bg/text"
        self.notice.parent.mkdir(parents=True)
        self.notice.write_bytes(b"fixture")
        item = dict(path="W36Bg/text", sha256=sha(b"fixture"))
        owner = dict(license="LGPL-2.1+", restrict="", upstream=[item], texts={},
                     redistributable=False, exceptions=["Resolve per-file terms."])
        dep = dict(flags={"LICENSE": "LGPL-2.1+", "BUILD_ID": "1", "USE": "amd64"},
                   gpkg_sha256="1" * 64, ebuild_sha256="2" * 64, build_environment_sha256="3" * 64,
                   saved_restrict="", saved_fortran={"FFLAGS": "-O2 -pipe"})
        self.dep = dep
        files = {
            "installed.json": write(self.work / "installed.json", dict(dependency=dep)),
            "roles.json": write(self.work / "roles.json", dict(release_consumers={})),
        }
        links = [dict(link=SO, target="libbg.so.2.0.0"),
                 dict(link=SO + ".2.0.0", target="../libbg.so.2.0.0")]
        self.data = {CLI: b"static content", SO: b"library content"}
        aliases = {
            name: dict(real_path=REAL if name == SO else "", size=len(data), sha256=sha(data),
                       symlinks=links if name == SO else [], response_file=False)
            for name, data in self.data.items()
        }
        self.report = dict(owners={CPV: owner}, paths=aliases, files=files, limitations=[])
        self.enterContext(patch.object(bind36, "EVIDENCE", write(self.work / "evidence.json", self.report)))
        self.cap = Capture(self.captures, self.report, dep["flags"])
        self.targets = [TARGET]
        self.store = self.cap.folder / "store"
        self.matches = sorted(sha(b) for b in self.data.values())
        self.refresh()

    def refresh(self, selected=None):
        self.cap.save()
        draft, inv = review_owners.scan(self.captures, self.targets)
        draft["release_matches"] = self.matches
        draft["snapshot"] = sha(json.dumps([draft, inv], sort_keys=True).encode())
        write(self.draft, draft)
        select(draft, self.csv, selected or self.targets)

    def bind(self, store=None):
        return bind36.bind(self.captures, self.draft, self.csv, self.work, store)

    def run_cli(self, code, *extra):
        out = self.root / "supplement.json"
        args = ["--work", str(self.work), "--captures", str(self.captures), "--draft",
                str(self.draft), "--candidates", str(self.csv), "--out", str(out), *extra]
        if code == 2:
            with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as exited:
                bind36.main(args)
            self.assertEqual(exited.exception.code, code)
        else:
            self.assertEqual(bind36.main(args), code)
        return out

    def fill(self):
        return {name: store_file(self.store, data) for name, data in self.data.items()}

    def test_full_selection_repeated_operand_store_and_exclusive_output(self):
        self.cap.rec["inputs"].append(self.cap.rec["inputs"][0])
        self.cap.flags.update(ebuild_sha256="2" * 64, environment_sha256="3" * 64)
        self.refresh()
        self.fill()
        out = self.run_cli(0)
        bound = read(out)
        self.assertEqual(out.stat().st_mode & 0o777, 0o600)
        self.assertTrue(bound["snapshot_checked"] and bound["review_required"])
        self.assertFalse(bound["owners"][CPV]["redistributable"])
        self.assertNotIn("packages", bound)
        self.assertEqual(bound["owners"][CPV]["restrict"], "")
        self.assertEqual(bound["gaps"][CPV], ["Resolve per-file terms."])
        rows = bound["uses"][CPV]
        self.assertEqual([(r["index"], r["path"]) for r in rows], [(0, CLI), (1, SO), (2, CLI)])
        self.assertTrue(all(row["store_checked"] for row in rows))
        self.run_cli(2)
        self.assertEqual(read(out), bound)

    def test_missing_store_and_unsupplied_hashes(self):
        bound = read(self.run_cli(1))
        self.assertTrue(all(not r["store_checked"] for r in bound["uses"][CPV]))
        self.assertIn("Private store absent", str(bound["owners"][CPV]["exceptions"]))
        self.assertIn("Missing private ebuild", str(bound["gaps"]))

    def test_missing_restrict_stays_unknown_with_shared_store(self):
        self.store = self.root / "shared"
        self.fill()
        del self.cap.flags["RESTRICT"]
        self.refresh()
        bound = read(self.run_cli(1, "--store", str(self.store)))
        self.assertNotIn("restrict", bound["owners"][CPV])
        self.assertTrue(all(r["store_checked"] and r["installed_restrict"] is None
                            for r in bound["uses"][CPV]))

    def test_one_wrong_build_withholds_whole_batch_and_subset_skips_absent_target(self):
        other = Capture(self.captures, self.report, self.dep["flags"], SECOND, "other")
        other.flags["BUILD_ID"] = "2"
        other.save()
        self.targets.append(SECOND)
        self.refresh()
        result = self.bind()
        self.assertEqual(result["owners"], {})
        self.assertIn("BUILD_ID", str(result["gaps"]))
        self.assertEqual(len(result["uses"][CPV]), 4)
        select(read(self.draft), self.csv, [TARGET])
        other.folder.rename(self.root / "absent")
        result = self.bind()
        self.assertIn(CPV, result["owners"])
        self.assertFalse(result["snapshot_checked"])
        draft = read(self.draft)
        draft["owners"][CPV]["observations"][TARGET]["license"] = "other"
        write(self.draft, draft)
        with self.assertRaisesRegex(ValueError, "owners"):
            self.bind()

    def test_missing_release_membership_build_and_hash_mismatches(self):
        for key, wrong in [("USE", "test"), ("RESTRICT", "bindist"), ("FFLAGS", "-O3"),
                           ("ebuild_sha256", "9" * 64), ("gpkg_sha256", "0" * 64),
                           ("environment_sha256", "1" * 64), ("build_environment_sha256", "0" * 64)]:
            with self.subTest(key=key), patch.dict(self.cap.flags, {key: wrong}):
                self.refresh()
                self.assertFalse(self.bind()["owners"])
        self.matches.pop()
        self.refresh()
        self.assertIn("missing release match", self.bind()["gaps"][CPV])

    def test_alias_order_size_real_owner_digest_and_response(self):
        item = self.cap.rec["inputs"][1]
        for key, wrong in [("symlinks", item["symlinks"][::-1]), ("size", 1), ("real", SO),
                           ("path", SO + ".2"), ("owner", SECOND), ("sha256", "9" * 64)]:
            with self.subTest(key=key), patch.dict(item, {key: wrong}):
                self.refresh()
                self.assertFalse(self.bind()["owners"])
        self.cap.rec["response_files"] = [self.cap.rec["inputs"].pop()]
        self.refresh()
        with self.assertRaisesRegex(ValueError, "response file"):
            self.bind()
        self.cap.rec["args"].append("@" + SO)
        self.refresh()
        self.assertIn("wrong input group", self.bind()["gaps"][CPV])

    def test_ownership_conflict_intermediate_and_real(self):
        for path in (REAL, SO + ".2.0.0", SO):
            with self.subTest(path=path), patch.dict(self.cap.paths, {path: SECOND}):
                self.refresh()
                self.assertFalse(self.bind()["owners"])
        del self.cap.paths[REAL]
        self.refresh()
        self.assertFalse(self.bind()["owners"])

    def test_no_owner_and_version_lead(self):
        self.cap.rec["inputs"] = [dict(path="x.o", size=4, sha256="7" * 64)]
        self.refresh()
        self.assertFalse(read(self.run_cli(1))["owners"])
        self.cap.paths["x.o"] = "dev-libs/bglibs-2.04-r4"
        self.refresh()
        self.assertEqual(len(self.bind()["uses"][CPV]), 1)

    def test_fresh_but_invalid_record_or_flags(self):
        for change in [dict(mode="lld"), dict(cpv=SECOND), dict(args=["-obad"]),
                       dict(case_id="0" * 24), dict(configuration="release"),
                       dict(env={"EBUILD_PHASE": "configure"})]:
            with self.subTest(change=change), patch.dict(self.cap.rec, change):
                self.refresh()
                with self.assertRaises(ValueError):
                    self.bind()
        for change in [dict(CFLAGS="-O0 -g -O3"), dict(CXXFLAGS="-O0 -g -g0"),
                       dict(CFLAGS="-O0 -g -ggdb0"),
                       dict(RESTRICT="fetch"), dict(LICENSE=""), dict(PF="wrong")]:
            with self.subTest(change=change), patch.dict(self.cap.effective, change):
                self.refresh()
                with self.assertRaises(ValueError):
                    self.bind()

    def test_ineligible_stale_sibling_and_edited_draft(self):
        draft = read(self.draft)
        draft["snapshot"] = "1" * 64
        write(self.draft, draft)
        with self.assertRaisesRegex(ValueError, "stale"):
            self.bind()
        self.refresh()
        write(self.cap.links / "failed.json", dict(self.cap.rec, exit=1))
        with self.assertRaisesRegex(ValueError, "stale"):
            self.bind()
        self.refresh()
        self.cap.flags["BUILD_ID"] = "3"
        self.cap.save()
        with self.assertRaisesRegex(ValueError, "stale"):
            self.bind()
        (self.cap.folder / "status").write_text("1")
        self.assertFalse(self.run_cli(2).exists())

    def test_selection_duplicates_unknown_case_and_identity(self):
        good = self.csv.read_text()
        line = good.splitlines()[-1]
        for content in [good + line + "\n", good.replace("case.json", "../case.json"),
                        good.replace("case.json", "bad.json"), good.replace("bcrontab", "other"),
                        good.replace(TARGET, SECOND), good.replace("capture_sha256", "sha256")]:
            self.csv.write_text(content)
            with self.assertRaises(ValueError):
                self.bind()

    def test_store_corruption_and_unsafe_files(self):
        path = self.fill()[CLI]
        data = path.read_bytes()
        for damaged in (data[:-1], data + data, zstandard.compress(b"wrong contents")):
            path.write_bytes(damaged)
            with self.assertRaises((ValueError, zstandard.ZstdError)):
                self.bind()
        path.unlink()
        with self.assertRaises(FileNotFoundError):
            self.bind()
        path.symlink_to(self.notice)
        with self.assertRaises(ValueError):
            self.bind()
        (self.cap.links / "sibling.json").symlink_to(self.cap.links / "case.json")
        with self.assertRaises(ValueError):
            self.bind()

    def test_modified_attachments_reports_and_evidence(self):
        for path in (self.notice, self.work / "roles.json", self.work / "evidence.json"):
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with self.assertRaises(ValueError):
                self.bind()
            path.write_bytes(original)


if __name__ == "__main__":
    unittest.main()
