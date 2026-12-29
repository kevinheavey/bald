"""Private-shape controls for the adapter. No private batch or builds needed."""

import csv
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from copy import deepcopy
from pathlib import Path

import bind_captures as binder
from bind_captures import ownership

MSMTP = "mail-mta/msmtp-1.8.34"
PERL = "dev-perl/perl-headers-0.0.2"
LIBC = "sys-libs/glibc-2.43-r7"
MIRROR = os.environ.get("WAVE32PART11_MIRROR")
PILOT = os.environ.get("WAVE32PART11_PILOT")
MANIFEST = "a9c4350180b91655b6780ee17637626efb24df9d73ed35070d5d9c892d0a94fd"


def csv_bytes(rows, header=binder.COLUMNS):
    text = io.StringIO(newline="")
    writer = csv.writer(text)
    writer.writerow(header)
    writer.writerows(rows)
    return text.getvalue().encode()


def read(path):
    return json.loads(path.read_bytes())


class Binding(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.out = self.root / "new"
        self.captures = self.root / "recaptured"
        self.targets = binder.recipe().TARGETS
        self.flags = {"RESTRICT": "test", "LICENSE": self.targets[MSMTP]["license"]}
        self.installed = {
            "target": MSMTP,
            "packages": [{"cpv": LIBC, "LICENSE": "LGPL-2.1+"}],
            "input_owners": {"/usr/lib64/libc.so": LIBC},
        }
        self.record = {
            "argv0": "ld",
            "args": ["@./args", "-o", "bin/a,b", "a.o"],
            "cwd": f"/var/tmp/portage/{MSMTP}/work",
            "env": {
                "CATEGORY": "mail-mta",
                "PF": "msmtp-1.8.34",
                "EBUILD_PHASE": "compile",
            },
            "inputs": [
                {"path": "a.o", "sha256": "a" * 64, "size": 2},
                {
                    "path": "/lib64/libc.so",
                    "real": "/usr/lib64/libc.so",
                    "sha256": "b" * 64,
                    "size": 3,
                },
            ],
            "response_files": [{"path": "./args", "sha256": "c" * 64, "size": 4}],
            "flavor": "bfd",
            "depfile": True,
            "exit": 0,
            "output": "bin/a,b",
            "output_sha256": "d" * 64,
            "output_size": 12,
            "output_kind": "dyn",
        }
        self.folder = self.captures / MSMTP.replace("/", "__")
        self.file = self.folder / "records/links-bfd/1.json"
        self.add_target(MSMTP)
        self.scan()

    def add_target(self, cpv, name="1.json"):
        folder = self.captures / cpv.replace("/", "__")
        links = folder / "records/links-bfd"
        links.mkdir(parents=True, exist_ok=True)
        installed = dict(self.installed, target=cpv)
        flags = dict(
            self.flags,
            LICENSE=self.targets[cpv]["license"],
            A=Path(self.targets[cpv]["archive"]).name,
        )
        binder.save(folder, "effective.json", flags)
        binder.save(folder, "records/installed.json", installed)
        record = deepcopy(self.record)
        if cpv != MSMTP:
            record["cwd"] = f"/var/tmp/portage/{cpv}/work"
            record["env"]["CATEGORY"], record["env"]["PF"] = cpv.split("/")
        binder.save(links, name, record)

    def scan(self, targets=(MSMTP,)):
        self.draft, _ = ownership.scan(self.captures, targets)
        self.package = self.draft["packages"][MSMTP]
        self.digest = ownership.sha(self.file.read_bytes())
        self.case = self.package["candidates"][self.digest]
        self.rows = self.candidates(self.draft)

    @staticmethod
    def candidates(draft):
        return [
            [c, rec["case_id"], digest, rec["record"], rec["output"]]
            for c, package in draft["packages"].items()
            for digest, rec in package["candidates"].items()
        ]

    def bind(self):
        selected, _ = binder.selection(csv_bytes(self.rows), self.targets)
        return binder.bind(self.captures, self.draft, selected, self.targets)

    def cli(self, status=2, work=None):
        path = self.root / "candidates.csv"
        path.write_bytes(csv_bytes(self.rows))
        proc = subprocess.run(
            [
                sys.executable,
                "-B",
                binder.__file__,
                "--captures",
                self.captures,
                "--draft",
                binder.save(self.root, "owners.json", self.draft),
                "--candidates",
                path,
                "--work",
                work or self.root,
                "--out",
                self.out,
            ],
            check=False,
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, status, proc.stderr)
        if status:
            self.assertNotIn("Traceback", proc.stderr)
            return proc.stderr
        return json.loads(proc.stdout)

    def test_mixed_subset_and_exact_paths(self):
        self.add_target(PERL)
        self.record["args"].append("-s")
        self.add_target(MSMTP, "2.json")
        self.scan((MSMTP, PERL))
        self.rows = [row for row in self.rows if row[0] == MSMTP and row[3] == "1.json"]
        self.rows.insert(0, ["other/pkg-2", "", "", "", ""])
        self.file.with_name("2.json").unlink()
        (self.captures / PERL.replace("/", "__")).rename(self.root / "unavailable")
        packages, terms, _, _ = self.bind()
        mapping = {"a.o": MSMTP, "./args": MSMTP, "/lib64/libc.so": LIBC}
        records = {self.digest: {"input_owners": mapping}}
        self.assertEqual(packages, {MSMTP: {"approved": records}})
        self.assertIsNone(terms[LIBC]["restrict"])
        self.assertEqual(terms[MSMTP]["restrict"], "test")
        self.assertEqual(set(terms), {MSMTP, LIBC})

    def test_malformed_or_ambiguous_selection(self):
        row = self.rows[0]
        for data in [
            csv_bytes([], reversed(binder.COLUMNS)),
            csv_bytes([]),
            csv_bytes([row[:-1]]),
            csv_bytes([[*row, "x"]]),
            csv_bytes([["other/pkg-1", *row[1:]]]),
            csv_bytes([row, row]),
            csv_bytes([row, [*row[:2], "e" * 64, *row[3:]]]),
            csv_bytes([[row[0], "a" * 24, *row[2:]], row]),
            *(
                csv_bytes([[*row[:3], name, row[4]]])
                for name in ("../1.json", "/1.json", "a\\1.json")
            ),
        ]:
            with self.subTest(data=data), self.assertRaises(ValueError):
                binder.selection(data, self.targets)

    def test_select_one_record_with_repeated_case_id(self):
        other = self.file.with_name("other.json")
        other.write_bytes(self.file.read_bytes() + b" ")
        self.scan()
        self.assertEqual(len(self.rows), 2)
        self.assertEqual(self.rows[0][1], self.rows[1][1])
        with self.assertRaisesRegex(ValueError, "duplicate selection"):
            self.bind()
        self.rows = [row for row in self.rows if row[3] == other.name]
        packages, _, _, _ = self.bind()
        self.assertEqual(
            list(packages[MSMTP]["approved"]), [ownership.sha(other.read_bytes())]
        )

    def test_hash_and_identity(self):
        row = self.rows[0]
        for index, value in [
            (1, "e" * 24),
            (2, "e" * 64),
            (3, "other.json"),
            (4, "a,b"),
        ]:
            with self.subTest(index=index), self.assertRaises((ValueError, OSError)):
                self.rows = [row.copy()]
                self.rows[0][index] = value
                self.bind()
        self.rows = [row]
        self.file.write_bytes(self.file.read_bytes() + b" ")
        self.assertIn("SHA-256 mismatch", self.cli())
        self.assertFalse(self.out.exists())

    def test_rehashed_record_still_needs_canonical_identity(self):
        self.record["args"].append("--strip-all")
        binder.save(self.file.parent, self.file.name, self.record)
        new = ownership.sha(self.file.read_bytes())
        self.rows[0][2] = new
        self.package["candidates"] = {new: self.case}
        with self.assertRaisesRegex(ValueError, "identity"):
            self.bind()

    def test_wrong_capture_context(self):
        for change in [
            {"cwd": f"/var/tmp/portage/{MSMTP}0/work"},
            {"env": {"PF": "other-1"}},
            {"env": {"CATEGORY": "net-libs"}},
            {"env": {"EBUILD_PHASE": "configure"}},
            {"mode": "test-bfd"},
            {"cpv": PERL},
            {"output_error": "failed"},
            {"response_files": []},
            {"inputs": [dict(self.record["inputs"][0], owner=LIBC)]},
            {"case_id": "f" * 24},
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                binder.save(self.file.parent, self.file.name, self.record | change)
                self.scan()
                self.bind()

    def test_draft_tampering(self):
        for change in [
            {"role": "shipped"},
            {"owners_reviewed": True},
            {"record": "renamed.json"},
            {"inputs": {}},
            {"evidence": {}},
            {"cwd": "/"},
            {"input_owners": {**self.case["input_owners"], "./args": LIBC}},
            {"input_owners": {**self.case["input_owners"], "stale": MSMTP}},
            {"input_owners": {"a.o": MSMTP, "/lib64/libc.so": LIBC}},
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.package["candidates"][self.digest] = self.case | change
                self.bind()
        self.scan()
        self.package["approved"] = {self.digest: {}}
        with self.assertRaisesRegex(ValueError, "unedited"):
            self.bind()
        for field, value in [
            ("license", "MIT"),
            ("redistributable", True),
            ("notices", ["fake"]),
        ]:
            self.scan()
            self.draft["owners"][LIBC][field] = value
            with self.assertRaisesRegex(ValueError, "inconsistent"):
                self.bind()
        self.scan()
        self.draft["owners"][LIBC]["observations"][MSMTP]["restrict"] = ""
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            self.bind()

    def test_unresolved_and_conflicting_owners(self):
        for mapping in [
            {},
            {"/usr/lib64/libc.so": "absent/lib-1"},
            {"/usr/lib64/libc.so": LIBC, "/lib64/libc.so": MSMTP},
        ]:
            self.installed["input_owners"] = mapping
            self.add_target(MSMTP)
            self.scan()
            with self.assertRaisesRegex(ValueError, "unresolved"):
                self.bind()

    def test_duplicate_key_and_build_failure(self):
        path = self.folder / "records/installed.json"
        path.write_bytes(b'{"target":"wrong/pkg-1",' + path.read_bytes()[1:])
        self.package["installed_sha256"] = ownership.sha(path.read_bytes())
        with self.assertRaisesRegex(ValueError, "duplicate key"):
            self.bind()
        self.add_target(MSMTP)
        self.scan()
        (self.folder / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "failed build"):
            self.bind()

    def test_cross_target_owner(self):
        self.add_target(PERL)
        self.installed["input_owners"]["/usr/lib64/libc.so"] = PERL
        self.installed["packages"].append(
            {"cpv": PERL, "LICENSE": self.targets[PERL]["license"]}
        )
        self.add_target(MSMTP)
        self.scan((PERL, MSMTP))
        with self.assertRaisesRegex(ValueError, "cross-target owner"):
            self.bind()

    def test_stale_or_incompatible_metadata(self):
        for name in ["effective.json", "records/installed.json"]:
            self.add_target(MSMTP)
            path = self.folder / name
            path.write_bytes(path.read_bytes() + b"\n")
            with self.assertRaisesRegex(ValueError, "changed"):
                self.bind()
        self.add_target(MSMTP)
        for name, value in [
            ("effective.json", self.flags | {"LICENSE": "GPL-2"}),
            ("effective.json", {"LICENSE": self.flags["LICENSE"]}),
            ("effective.json", self.flags | {"A": "wrong.tar.gz"}),
            ("records/installed.json", self.installed | {"target": PERL}),
            (
                "records/installed.json",
                self.installed | {"packages": [{"cpv": MSMTP, "LICENSE": "MIT"}]},
            ),
        ]:
            self.add_target(MSMTP)
            self.scan()
            key = "effective_sha256" if name == "effective.json" else "installed_sha256"
            self.package[key] = ownership.sha(
                binder.save(self.folder, name, value).read_bytes()
            )
            with self.subTest(name=name, value=value), self.assertRaises(ValueError):
                self.bind()

    def test_blocked_and_inconsistent_restrictions(self):
        for field in [self.flags, self.installed["packages"][0]]:
            for restriction in ("fetch", "foo? ( mirror )", "bindist"):
                field["RESTRICT"] = restriction
                self.add_target(MSMTP)
                self.scan()
                with self.assertRaisesRegex(ValueError, "blocked RESTRICT"):
                    self.bind()
            field["RESTRICT"] = ""
        self.add_target(MSMTP)
        self.installed["packages"][0]["RESTRICT"] = "test"
        self.add_target(PERL)
        self.scan((MSMTP, PERL))
        with self.assertRaisesRegex(ValueError, "conflicting terms"):
            self.bind()

    def test_refuse_changed_review_scope_or_clearance(self):
        owner = {"redistributable": False}
        report = {"review_required": True, "owners": {MSMTP: owner}, "issues": []}
        for change in [
            {"review_required": False},
            {"owners": {MSMTP: {"redistributable": True}}},
            {"owners": {MSMTP: owner, PERL: owner}},
            {"issues": [f"{MSMTP}: missing capture {self.digest}"]},
        ]:
            with self.subTest(change=change), self.assertRaises(ValueError):
                binder.check_review(report | change, {MSMTP}, set())

    def test_unsafe_file_or_invalid_mirror_leaves_no_output(self):
        self.assertIn("SHA256SUMS", self.cli())
        self.assertFalse(self.out.exists())
        backup = self.file.rename(self.root / "link")
        self.file.symlink_to(backup)
        with self.assertRaisesRegex(ValueError, "unsafe file"):
            self.bind()
        self.out.mkdir()
        self.assertIn("already exists", self.cli())
        self.assertEqual(list(self.out.iterdir()), [])

    @unittest.skipUnless(MIRROR, "needs pinned release mirror")
    def test_all_source_recipes_and_offline_reviewer(self):
        for cpv in self.targets:
            self.add_target(cpv)
        self.scan(self.targets)
        self.assertEqual(self.cli(0, MIRROR)["records"], 9)
        evidence = read(self.out / "notice-evidence.json")
        draft = read(self.out / "notice-draft.json")
        gaps = read(self.out / "gaps.json")
        self.assertEqual(set(evidence["packages"]), set(self.targets))
        self.assertEqual(gaps["sources_revision"], binder.recipe().REV)
        for cpv, source in read(self.out / "extract/members.json").items():
            data = json.dumps(source, sort_keys=True, separators=(",", ":")).encode()
            self.assertEqual(
                ownership.sha(data), gaps["source_review"][cpv]["members_sha256"]
            )
        self.assertTrue(draft["review_required"])
        self.assertTrue(
            all(o["redistributable"] is False for o in draft["owners"].values())
        )
        self.assertIn(f"{PERL}: missing upstream attribution", draft["issues"])
        self.assertFalse(evidence["owners"][PERL]["upstream"])
        self.assertEqual(len(gaps["shared_owners"][LIBC]["paths"]), len(self.targets))
        self.assertEqual(evidence["owners"][LIBC], {"license": "LGPL-2.1+"})
        self.assertEqual(evidence["owners"][MSMTP]["restrict"], "test")
        self.assertEqual(
            sum(len(t["missing_markers"]) for t in gaps["source_review"].values()), 105
        )
        self.assertEqual(
            sum(len(evidence["owners"][c]["upstream"]) for c in self.targets), 784
        )
        for cpv, source in read(self.out / "extract/owners.json")["owners"].items():
            self.assertEqual(evidence["owners"][cpv], dict(source, restrict="test"))
        for path in [self.out, *self.out.rglob("*")]:
            self.assertEqual(path.stat().st_mode & 0o077, 0, path)
        run = subprocess.run(
            [
                sys.executable,
                "-B",
                binder.review_notices.__file__,
                "--captures",
                self.captures,
                "--recipes",
                self.out / "recipes.json",
                "--base-recipes",
                self.out / "base-recipes.json",
                "--sources",
                self.out / "extract/sources",
                "--evidence",
                self.out / "notice-evidence.json",
                "--out",
                self.root / "restaged",
            ],
            check=False,
            capture_output=True,
        )
        self.assertEqual(run.returncode, 1, run.stderr)
        self.assertEqual(json.loads(run.stdout), draft)
        for name, digest in draft["files"].items():
            self.assertEqual(
                ownership.sha((self.root / "restaged" / name).read_bytes()), digest
            )

    @unittest.skipUnless(MIRROR, "needs pinned release mirror")
    def test_duplicate_raw_record_cannot_install_partial_stage(self):
        self.file.with_name("copy.json").write_bytes(self.file.read_bytes())
        self.assertIn("duplicate record", self.cli(work=MIRROR))
        self.assertFalse(self.out.exists())

    @unittest.skipUnless(MIRROR, "needs pinned release mirror")
    def test_partial_mirror_multiple_records_and_shared_response(self):
        mirror = self.root / "mirror"
        archive = self.targets[MSMTP]["archive"]
        for name in [
            "SHA256SUMS",
            archive,
            "gentoo/licenses/GPL-3",
            "gentoo/licenses/LGPL-2.1",
            "gentoo/mail-mta/msmtp/Manifest",
            "gentoo/mail-mta/msmtp/msmtp-1.8.34.ebuild",
        ]:
            dest = mirror / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(Path(MIRROR) / name, dest)
        (mirror / archive).write_bytes(b"unverified")
        self.assertIn("SHA-256 mismatch", self.cli(work=mirror))
        self.assertFalse(self.out.exists())
        shutil.copyfile(Path(MIRROR) / archive, mirror / archive)

        self.installed["packages"][0]["RESTRICT"] = ""
        self.installed["input_owners"]["/usr/share/args"] = LIBC
        self.record["response_files"][0]["path"] = "/usr/share/args"
        self.record["args"][0] = "@/usr/share/args"
        self.add_target(MSMTP)
        self.record["args"].append("-s")
        self.add_target(MSMTP, "2.json")
        binder.save(self.folder, "effective.json", self.flags)
        self.scan()
        self.assertEqual(self.cli(0, mirror)["records"], 2)
        gaps = read(self.out / "gaps.json")
        self.assertTrue(gaps["source_review"][MSMTP]["archive_list_missing"])
        self.assertEqual(gaps["shared_owners"][LIBC]["restrict"], "")
        self.assertNotIn(f"{LIBC}: unknown RESTRICT", gaps["issues"])
        responses = {
            digest
            for cpv, digest, group, name in gaps["shared_owners"][LIBC]["paths"]
            if cpv == MSMTP and group == "response_files" and name == "/usr/share/args"
        }
        self.assertEqual(responses, self.package["candidates"].keys())
        self.assertEqual(
            read(self.out / "recipes.json"), [{"cpv": MSMTP, "effective": self.flags}]
        )

    @unittest.skipUnless(MIRROR, "needs pinned release mirror")
    def test_target_only_still_requires_review(self):
        self.record["inputs"] = self.record["inputs"][:1]
        self.add_target(MSMTP)
        self.scan()
        self.assertEqual(self.cli(0, MIRROR)["issues"], 0)
        report = read(self.out / "notice-draft.json")
        self.assertTrue(report["review_required"])
        self.assertIs(report["owners"][MSMTP]["redistributable"], False)
        self.assertEqual(read(self.out / "base-recipes.json"), [])

    @unittest.skipUnless(
        PILOT and MIRROR, "needs complete public pilot and pinned mirror"
    )
    def test_public_pilot_shared_inputs(self):
        # The pilot targets are outside this part. Only their actual shared input
        # paths, digests and base flags exercise the private-format test case.
        import validate

        pilot = Path(PILOT)
        self.assertEqual(
            validate.validate(pilot, MANIFEST),
            {"packages": 2, "cases": 2, "objects": 20, "direct": 2},
        )
        public = validate.table(pilot, "invocations")
        self.assertTrue({r["cpv"] for r in public}.isdisjoint(self.targets))
        base = read(pilot / "base-recipes.json")
        self.installed["packages"] = [dict(r["flags"], cpv=r["cpv"]) for r in base]
        self.installed["input_owners"] = {}
        self.record["inputs"] = self.record["inputs"][:1]
        expected = {}
        for item in public[0]["inputs"]:
            if item["owner"] == public[0]["cpv"]:
                continue
            raw = {k: item[k] for k in ("path", "sha256", "size")}
            if item["real_path"]:
                raw["real"] = item["real_path"]
            raw["symlinks"] = json.loads(item["symlinks"])
            self.record["inputs"].append(raw)
            expected[raw["path"]] = item["owner"]
            if not raw["path"].startswith("/etc/"):
                self.installed["input_owners"][raw.get("real", raw["path"])] = item[
                    "owner"
                ]
        self.add_target(MSMTP)
        # Test-only small release index. The binder never uses release matches.
        original = self.root / "original.json"
        subprocess.run(
            [
                sys.executable,
                "-B",
                ownership.__file__,
                "--captures",
                self.captures,
                "--cpv",
                MSMTP,
                "--out",
                original,
                "--release-objects",
                pilot / "objects.parquet",
            ],
            check=True,
        )
        self.draft = read(original)
        self.assertEqual(len(self.draft["release_matches"]), 18)
        self.rows = self.candidates(self.draft)
        self.rows.extend([r["cpv"], r["case_id"], "", "", r["output"]] for r in public)
        self.assertEqual(self.cli(0, MIRROR)["shared_owners"], 4)
        gaps = read(self.out / "gaps.json")
        self.assertEqual(gaps["ignored_rows"], 2)
        self.assertEqual(list(gaps["selected"]), [MSMTP])
        self.assertEqual(len(gaps["possible_generators"]), 2)
        self.assertEqual(
            {
                p[-1]: owner
                for owner, entry in gaps["shared_owners"].items()
                for p in entry["paths"]
            },
            expected,
        )
        for row in base:
            owner = row["cpv"]
            self.assertIn(f"{owner}: unknown RESTRICT", gaps["issues"])
            self.assertIn(f"{owner}: missing upstream attribution", gaps["issues"])
            self.assertEqual(
                gaps["shared_owners"][owner]["license"], row["flags"]["LICENSE"]
            )
        self.assertEqual(list(read(self.out / "extract/members.json")), [MSMTP])
        self.assertEqual(
            (pilot / "notices/GPL-3.txt").read_bytes(),
            (self.out / "notice-stage/notices/GPL-3.txt").read_bytes(),
        )


if __name__ == "__main__":
    unittest.main()
