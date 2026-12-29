"""Offline checks for the wave32part03 binding. See binding.md for public inputs."""

from copy import deepcopy
import csv
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import pyarrow.parquet as pq

import bind_captures as bind
import review_owners

HERE = Path(__file__).resolve().parent
TARGET = "app-misc/tpipe-1.6-r2"
OTHER = "net-misc/sntpd-3.1-r1"
BASE = "sys-libs/glibc-2.43-r7"


def load(path):
    return json.loads(path.read_bytes())


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=1) + "\n")


def csv_bytes(rows, header=bind.HEADER):
    buf = io.StringIO(newline="")
    writer = csv.DictWriter(buf, fieldnames=header)
    writer.writeheader()
    writer.writerows(rows)
    return buf.getvalue().encode()


def candidate(draft, cpv, name):
    digest, case = next(
        (key, case)
        for key, case in draft["packages"][cpv]["candidates"].items()
        if case["record"] == name
    )
    return dict(
        cpv=cpv, case_id=case["case_id"], capture_sha256=digest, record=name, output=case["output"]
    )


class Captures(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.captures = self.root / "recaptured"
        self.work = self.root / "review"
        self.out = self.root / "bound"
        folder = self.fixture(TARGET)
        self.effective = folder / "effective.json"
        self.installed = folder / "records/installed.json"
        self.link = folder / "records/links-bfd/link.json"
        self.scan()

    def fixture(self, cpv):
        # Deliberately tiny test records. No effective values come from the extractor.
        folder = self.captures / cpv.replace("/", "__")
        category, pf = cpv.split("/")
        write(folder / "effective.json", {"LICENSE": " GPL-2 ", "RESTRICT": ""})
        write(
            folder / "records/installed.json",
            {
                "target": cpv,
                "packages": [{"cpv": BASE, "LICENSE": "LGPL-2.1+"}],
                "input_owners": {"/usr/lib64/libc.so": BASE},
            },
        )
        rec = {
            "argv0": "ld",
            "args": ["-o", "bin,target", "@args"],
            "cwd": "/var/tmp/portage/" + cpv + "/work",
            "env": {"CATEGORY": category, "PF": pf},
            "exit": 0,
            "flavor": "bfd",
            "output": "bin,target",
            "output_kind": "exec",
            "depfile": True,
            "output_size": 4,
            "output_sha256": "d" * 64,
            "inputs": [
                {"path": "a.o", "sha256": "a" * 64, "size": 1},
                {
                    "path": "/lib64/libc.so",
                    "real": "/usr/lib64/libc.so",
                    "sha256": "b" * 64,
                    "size": 2,
                },
            ],
            "response_files": [{"path": "./args", "sha256": "c" * 64, "size": 3}],
        }
        links = folder / "records/links-bfd"
        write(links / "link.json", rec)
        write(links / "other.json", dict(rec, output="other", args=["-o", "other"]))
        write(links / "probe.json", dict(rec, output="conftest"))
        return folder

    def scan(self, *more):
        self.draft, _ = review_owners.scan(self.captures, [TARGET, *more])
        self.row = candidate(self.draft, TARGET, "link.json")
        self.digest = self.row["capture_sha256"]

    def verify(self):
        return bind.check_target(self.captures, self.draft, TARGET, [self.row])

    def test_mixed_csv(self):
        other = dict(self.row, cpv="app-admin/fetchlog-1.6")
        rows = [self.row, candidate(self.draft, TARGET, "other.json")]
        self.assertEqual(bind.selection(csv_bytes([other, *rows]), {TARGET}), {TARGET: rows})
        for data in (
            csv_bytes([other]),
            csv_bytes([self.row] * 2),
            csv_bytes([], bind.HEADER[::-1]),
            csv_bytes([self.row]).rstrip() + b",extra\n",
            csv_bytes([]) + b"short,row\n",
            *(
                csv_bytes([dict(self.row, **bad)])
                for bad in (
                    {"case_id": "bad"},
                    {"capture_sha256": self.digest.upper()},
                    {"record": "../link.json"},
                    {"record": "/link.json"},
                    {"output": ""},
                )
            ),
        ):
            with self.subTest(data=data), self.assertRaises(ValueError):
                bind.selection(data, {TARGET})

    def test_path_owners(self):
        records, flags, effective, uncertain = self.verify()
        self.assertEqual(
            records,
            {
                self.digest: {
                    "input_owners": {
                        "./args": TARGET,
                        "/lib64/libc.so": BASE,
                        "a.o": TARGET,
                    }
                }
            },
        )
        self.assertEqual(effective, load(self.effective))
        self.assertEqual(flags[TARGET], {"LICENSE": "GPL-2", "RESTRICT": ""})
        self.assertNotIn("RESTRICT", flags[BASE])
        self.assertEqual(uncertain, [])

    def test_exact_bytes_and_paths(self):
        for path in (self.link, self.installed, self.effective):
            raw = path.read_bytes()
            path.write_bytes(raw + b" ")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                self.verify()
            path.write_bytes(raw)
        original = self.link.rename(self.root / "outside")
        self.link.symlink_to(original)
        with self.assertRaisesRegex(ValueError, "invalid record"):
            self.verify()

    def test_consistently_edited_candidate(self):
        for field, value in (("case_id", "0" * 24), ("output", "wrong")):
            self.scan()
            self.row[field] = value
            self.draft["packages"][TARGET]["candidates"][self.digest][field] = value
            with self.assertRaisesRegex(ValueError, "candidate mismatch"):
                self.verify()
        for field, value in (
            ("record", "other.json"),
            ("role", "shipped"),
            ("owners_reviewed", True),
            ("cwd", "/other"),
            ("inputs", {}),
            ("evidence", {}),
            ("input_owners", {}),
        ):
            self.scan()
            self.draft["packages"][TARGET]["candidates"][self.digest][field] = value
            with (
                self.subTest(field=field),
                self.assertRaisesRegex(ValueError, "candidate mismatch"),
            ):
                self.verify()

    def test_owner_mismatch(self):
        original = deepcopy(self.draft)
        for key, value in (("license", "MIT"), ("restrict", ""), ("blocked", ["fetch"])):
            self.draft = deepcopy(original)
            self.draft["owners"][BASE]["observations"][TARGET][key] = value
            with self.assertRaisesRegex(ValueError, "owner draft"):
                self.verify()
        self.draft = original
        self.draft["owners"][TARGET]["redistributable"] = True
        with self.assertRaisesRegex(ValueError, "owner draft"):
            self.verify()
        self.scan()
        owners = self.draft["packages"][TARGET]["candidates"][self.digest]["input_owners"]
        owners["./args"] = BASE
        with self.assertRaisesRegex(ValueError, "candidate mismatch"):
            self.verify()

    def test_conflicting_evidence(self):
        rec = load(self.link)
        write(self.link, dict(rec, env={"PF": "wrong-1"}))
        self.scan()
        with self.assertRaisesRegex(ValueError, "record CPV mismatch"):
            self.verify()
        write(self.link, rec)
        inst = load(self.installed)
        inst["input_owners"]["/lib64/libc.so"] = TARGET
        write(self.installed, inst)
        self.scan()
        with self.assertRaisesRegex(ValueError, "conflicting ownership"):
            self.verify()
        inst["packages"].append({"cpv": TARGET, "LICENSE": "GPL-2", "RESTRICT": "fetch"})
        write(self.installed, inst)
        self.scan()
        with self.assertRaisesRegex(ValueError, "terms differ"):
            self.verify()

    def test_wrong_build_or_capture_directory(self):
        rec = load(self.link)
        for cwd in (rec["cwd"].replace(TARGET, TARGET + "0"), rec["cwd"] + "/../work"):
            write(self.link, dict(rec, cwd=cwd))
            self.scan()
            with self.assertRaisesRegex(ValueError, "cwd outside exact CPV"):
                self.verify()
        write(self.link, rec)
        self.scan()
        (self.effective.parent / "status").write_text("1")
        with self.assertRaisesRegex(ValueError, "capture status"):
            self.verify()

    @unittest.skipUnless(
        os.getenv("WAVE32PART03_CACHE") and os.getenv("CAPTURE03_OBJECTS"),
        "requires pinned sources and release object index",
    )
    def test_review_commands(self):
        import extract_wave32part03 as wave

        # A target-only fixture allows a mechanically clean notice draft.
        # Keep two records with the same canonical case ID but distinct bytes.
        objects = Path(os.environ["CAPTURE03_OBJECTS"])
        self.assertEqual(
            bind.sha(objects.read_bytes()),
            "0c82b5f1612d2baee71571449e0adca3f33c5931b1cc6d3ef267805f6fb9ee42",
        )
        rec = load(self.link)
        rec["inputs"].pop()
        write(self.link, rec)
        write(self.link.with_name("again.json"), dict(rec, seconds=1))
        write(self.effective, {"LICENSE": "GPL-2", "RESTRICT": "test", "A": "tpipe-1.6.tar.gz"})
        debug = HERE.parents[1]
        subprocess.run(
            [
                sys.executable,
                "-B",
                debug / "review_owners.py",
                "--captures",
                self.captures,
                "--cpv",
                TARGET,
                "--release-objects",
                objects,
                "--out",
                self.root / "owners.json",
            ],
            check=True,
        )
        self.draft = load(self.root / "owners.json")
        rows = [candidate(self.draft, TARGET, name) for name in ("link.json", "again.json")]
        self.assertEqual(rows[0]["case_id"], rows[1]["case_id"])
        wave.build(Path(os.environ["WAVE32PART03_CACHE"]), self.work)
        self.run_cli(rows, 0, draft_path=self.root / "owners.json")
        evidence = load(self.out / "evidence.json")
        self.assertEqual(len(evidence["packages"][TARGET]["approved"]), 2)
        self.assertEqual(evidence["owners"][TARGET]["restrict"], "test")
        self.assertEqual(load(self.out / "base-recipes.json"), [])
        rerun = subprocess.run(
            [
                sys.executable,
                "-B",
                debug / "review_notices.py",
                "--captures",
                self.captures,
                "--recipes",
                self.out / "recipes.json",
                "--base-recipes",
                self.out / "base-recipes.json",
                "--evidence",
                self.out / "evidence.json",
                "--sources",
                self.work / "sources",
                "--out",
                self.root / "rerun",
            ],
            check=True,
            capture_output=True,
        )
        result = json.loads(rerun.stdout)
        self.assertEqual(result, load(self.out / "draft.json"))
        self.assertFalse(result["issues"])
        self.assertIs(result["owners"][TARGET]["redistributable"], False)

    def run_cli(self, rows, status, error=None, draft_path=None):
        if draft_path is None:
            draft_path = self.root / "draft.json"
            write(draft_path, self.draft)
        (self.root / "candidates.csv").write_bytes(csv_bytes(rows))
        result = subprocess.run(
            [
                sys.executable,
                "-B",
                HERE / "bind_captures.py",
                "--captures",
                self.captures,
                "--draft",
                draft_path,
                "--candidates",
                self.root / "candidates.csv",
                "--work",
                self.work,
                "--out",
                self.out,
            ],
            capture_output=True,
            text=True,
        )
        self.assertEqual(result.returncode, status, result.stderr)
        self.assertEqual(result.stdout, "")
        if error:
            self.assertIn(error, result.stderr)
            self.assertFalse(self.out.exists())

    @unittest.skipUnless(os.getenv("WAVE32PART03_CACHE"), "requires pinned source cache")
    def test_pinned_review(self):
        import extract_wave32part03 as wave

        wave.build(Path(os.environ["WAVE32PART03_CACHE"]), self.work)
        other = self.fixture(OTHER)
        write(other / "effective.json", {"LICENSE": "GPL-2"})
        queue = "net-libs/libnetfilter_queue-1.0.5-r1"
        archive = "libnetfilter_queue-1.0.5.tar.bz2"
        write(
            self.fixture(queue) / "effective.json",
            {"LICENSE": "GPL-2", "RESTRICT": "", "A": f"{archive} {archive}.sig"},
        )
        raw = load(self.link)
        raw["response_files"].append({"path": "/unknown", "sha256": "f" * 64, "size": 2})
        write(self.link, raw)
        self.scan(OTHER, queue)
        rows = [candidate(self.draft, cpv, "link.json") for cpv in (TARGET, OTHER, queue)]
        self.run_cli(rows, 1)
        self.assertEqual(self.out.stat().st_mode & 0o777, 0o700)
        for item in self.out.rglob("*"):
            self.assertEqual(item.stat().st_mode & 0o077, 0)
        draft = load(self.out / "draft.json")
        evidence = load(self.out / "evidence.json")
        gaps = load(self.out / "gaps.json")
        self.assertTrue(draft["review_required"])
        self.assertEqual(set(draft["owners"]), {TARGET, OTHER, queue, BASE})
        self.assertTrue(all(r["redistributable"] is False for r in draft["owners"].values()))
        self.assertEqual(set(evidence["packages"][TARGET]["approved"]), {self.digest})
        self.assertEqual(evidence["bindings"][TARGET]["records"], [self.row])
        self.assertEqual(evidence["owners"][TARGET]["restrict"], "")
        self.assertNotIn("restrict", evidence["owners"][OTHER])
        self.assertNotIn("upstream", evidence["owners"][BASE])
        self.assertEqual(gaps["members_without_ranges"][OTHER], ["src/logit.c", "src/server.c"])
        self.assertCountEqual(
            gaps["shared_owners"][BASE],
            [[r["cpv"], r["capture_sha256"], "inputs", "/lib64/libc.so"] for r in rows],
        )
        self.assertEqual(
            gaps["unresolved_or_generated"][0][:4],
            [TARGET, self.digest, "response_files", "/unknown"],
        )
        self.assertIn(f"{BASE}: missing upstream attribution", draft["issues"])
        self.assertIn(f"{BASE}: unknown RESTRICT", draft["issues"])
        self.assertIn(f"{OTHER}: unknown RESTRICT", draft["issues"])
        self.assertFalse(any("no selected records" in issue for issue in draft["issues"]))
        self.assertEqual(len(gaps["unselected_targets"]), 6)
        self.assertEqual(gaps["additional_compile_archives"], {queue: [archive + ".sig"]})
        self.assertCountEqual(gaps["missing_compile_archive_list"], [TARGET, OTHER])
        for name, digest in draft["files"].items():
            self.assertEqual(bind.sha((self.out / "stage" / name).read_bytes()), digest)
        self.assertEqual(
            (self.out / "stage/notices/GPL-2.txt").read_bytes(),
            (self.work / "sources/wave32part03/notices/GPL-2.txt").read_bytes(),
        )
        self.run_cli(rows, 2)
        self.assertEqual(load(self.out / "draft.json"), draft)

    @unittest.skipUnless(os.getenv("WAVE32PART03_CACHE"), "requires pinned source cache")
    def test_fail_closed(self):
        import extract_wave32part03 as wave

        wave.build(Path(os.environ["WAVE32PART03_CACHE"]), self.work)
        self.run_cli([dict(self.row, output="changed")], 2, "candidate mismatch")
        write(self.effective, {"LICENSE": "MIT", "RESTRICT": ""})
        self.scan()
        self.run_cli([self.row], 2, "effective LICENSE mismatch")
        for archives in ("wrong.tar", "tpipe-1.6.tar.gz tpipe-1.6.tar.gz"):
            write(self.effective, {"LICENSE": "GPL-2", "A": archives})
            self.scan()
            self.run_cli([self.row], 2, "wrong compile archive")
        write(self.effective, {"LICENSE": "GPL-2", "RESTRICT": "foo? ( bindist )"})
        self.scan()
        self.run_cli([self.row], 1)
        self.assertIn(
            f"{TARGET}: RESTRICT foo? ( bindist )", load(self.out / "draft.json")["issues"]
        )
        self.out = self.root / "next"
        self.fixture(OTHER)
        inst = load(self.installed)
        inst["packages"][0]["RESTRICT"] = ""
        write(self.installed, inst)
        self.scan(OTHER)
        self.run_cli(
            [self.row, candidate(self.draft, OTHER, "link.json")], 2, "inconsistent installed terms"
        )
        text = self.work / "sources/wave32part03/notices/GPL-2.txt"
        text.write_bytes(b"changed")
        self.run_cli([self.row], 2, "SHA-256 mismatch")
        evidence = self.work / "evidence.json"
        evidence.write_bytes(evidence.read_bytes() + b" ")
        self.run_cli([self.row], 2, "SHA-256 mismatch")

    @unittest.skipUnless(
        os.getenv("CAPTURE03_PART") and os.getenv("WAVE32PART03_CACHE"),
        "requires complete public pilot and pinned source cache",
    )
    def test_public_mixed_batch(self):
        import extract_wave32part03 as wave

        part = Path(os.environ["CAPTURE03_PART"])
        sums = wave.index(wave.verified(part, "", "SHA256SUMS", wave.PART_SUM, False))

        def public(name):
            return wave.verified(part, "", name, sums[name], False)

        targets = {r["cpv"]: r["effective"] for r in json.loads(public("recipes.json"))}
        base = [dict(cpv=r["cpv"], **r["flags"]) for r in json.loads(public("base-recipes.json"))]
        cases = pq.read_table(io.BytesIO(public("invocations.parquet"))).to_pylist()
        self.assertEqual(set(targets), {"app-admin/fetchlog-1.6", "app-admin/genromfs-0.5.7"})
        restored = self.root / "public"
        subprocess.run(
            [
                sys.executable,
                "-B",
                HERE.parents[2] / "fetch-case.py",
                "--base",
                part.resolve(),
                "--out",
                restored,
            ],
            check=True,
            capture_output=True,
        )
        # Replay JSON lacks output size and kind. Keep the public identities
        # and take both fields and installed ownership from the actual rows.
        for case in cases:
            cpv = case["cpv"]
            folder = self.captures / cpv.replace("/", "__")
            name = case["case_id"] + ".json"
            rec = load(restored / "cases" / name)
            rec.update(output_kind=case["output_kind"], output_size=case["output_size"])
            write(folder / "records/links-bfd" / name, rec)
            write(folder / "effective.json", targets[cpv])
            write(
                folder / "records/installed.json",
                {
                    "target": cpv,
                    "packages": base,
                    "input_owners": {
                        i["path"]: i["owner"]
                        for i in case["inputs"]
                        if i["owner"] != cpv and not i["path"].startswith("/etc/")
                    },
                },
            )
        self.scan(*targets)
        rows = []
        for case in cases:
            cpv = case["cpv"]
            row = candidate(self.draft, cpv, case["case_id"] + ".json")
            self.assertEqual(row["case_id"], case["case_id"])
            records, flags, _, hints = bind.check_target(self.captures, self.draft, cpv, [row])
            self.assertEqual(
                records[row["capture_sha256"]]["input_owners"],
                {i["path"]: i["owner"] for i in case["inputs"]},
            )
            self.assertEqual(len(hints), 2)
            self.assertTrue(all("RESTRICT" not in flags[r["cpv"]] for r in base))
            rows.append(row)
        wave.build(Path(os.environ["WAVE32PART03_CACHE"]), self.work)
        self.run_cli(rows, 2, "no wave32part03 candidates")
        # The small fixture abbreviated glibc's LICENSE. The real shared
        # CPV must have the same terms even in a mixed draft.
        self.run_cli([rows[0], self.row, rows[1]], 2, "inconsistent owner draft")
        inst = load(self.installed)
        inst["packages"] = base
        write(self.installed, inst)
        self.scan(*targets)
        self.run_cli([rows[0], self.row, rows[1]], 1)
        self.assertEqual(set(load(self.out / "evidence.json")["packages"]), {TARGET})


if __name__ == "__main__":
    unittest.main()
