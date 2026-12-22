"""Exercise the real linker driver and the runner's failure paths without downloads."""

from concurrent.futures import ThreadPoolExecutor
import contextlib
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import bench_exec
import mutations
import run as runner
import validation


class RunnerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.driver, cls.validator = runner.build_tools()

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.log = self.root / "links.jsonl"
        self.log.touch()
        self.env = {**os.environ, "UPSTREAM_MUTATIONS": "0", "UPSTREAM_LINKS": str(self.log), "UPSTREAM_LINKER": shutil.which("ld.lld")}

    def link(self, name):
        subprocess.run(["clang", f"--ld-path={self.driver}", "-x", "c", "-", "-o", name],
                       input=b"int main(void) {return 0;}", cwd=self.root, env=self.env, check=True)

    def verify(self, *names):
        runner.verify_programs(self.root, self.log, names, "test linker")

    def test_parallel_links_and_replacement(self):
        names = [f'program "{i}"' for i in range(8)]
        with ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(self.link, names))
        self.verify(*names)
        with self.assertRaisesRegex(SystemExit, "did not link"):
            self.verify("another-directory/" + names[0])
        shutil.copyfile("/bin/true", self.root / names[0])
        with self.assertRaisesRegex(SystemExit, "SHA-256 mismatch"):
            self.verify(*names)

    def test_failed_link_and_invalid_output_are_never_recorded(self):
        fake = self.root / "linker"
        self.env["UPSTREAM_LINKER"] = str(fake)
        for script, expected in (("exit 47", 47), (r'printf "\177ELF" > "$2"', 1)):
            with self.subTest(script=script):
                fake.write_text("#!/bin/sh\n" + script + "\n")
                fake.chmod(0o755)
                result = subprocess.run([self.driver, "-o", "out"], cwd=self.root,
                                        env=self.env, capture_output=True)
                self.assertEqual(result.returncode, expected, result.stderr)
                self.assertEqual(self.log.read_bytes(), b"")

    def test_validator_receives_link_arguments_and_checks_exit_status(self):
        # Use LLD to make test images without depending on a local Bald build.
        linker = self.root / "bald-elf"
        linker.write_text('#!/bin/sh\n[ "$1" = --no-incremental ] || exit 17\nshift\nexec ld.lld "$@"\n')
        linker.chmod(0o755)
        validator = self.root / "validator"
        cases = [(0, "verified", "verified"), (1, "contradiction", "contradiction"),
                 (2, "unsupported", "unsupported"), (2, "invalid_input", "error"),
                 (3, "missing_or_invalid_evidence", "error"), (2, "verified", "error")]
        names = [f"out-{i}" for i in range(len(cases))]
        self.env.update(validation.environment(validator, self.root, names), UPSTREAM_LINKER=str(linker))
        for name, (code, status, _) in zip(names, cases):
            data = json.dumps({"schema": "bald.validate.v1", "mode": "invocation", "planned_links": 1,
                               "exit_code": code, "status": status, "first_failure": "example",
                               "verified_links": int(status == "verified"), "counts": {}})
            validator.write_text('#!/bin/sh\n[ "$1 $2 $3 $4" = "--json --invocation '
                                 f'{linker} --no-incremental" ] || exit 17\n'
                                 f"echo '{data}'\nexit {code}\n")
            validator.chmod(0o755)
            self.link(name)
        self.link("probe")
        records = runner.verify_programs(self.root, self.log, names, linker)
        self.assertIsNone(records["probe"][1])
        results = validation.check_records(records, names)
        self.assertEqual([results[n]["status"] for n in names], [c[2] for c in cases])

    def test_mutations_on_real_bald_output(self):
        linker = Path(os.environ.get("UPSTREAM_TEST_BALD", "target/debug/bald-elf")).resolve()
        if "UPSTREAM_TEST_BALD" not in os.environ and not linker.is_file():
            self.skipTest("build bald-elf or set UPSTREAM_TEST_BALD to run the mutation fixture")
        self.env.update(validation.environment(self.validator, self.root, ["app"]),
                        UPSTREAM_LINKER=str(linker), UPSTREAM_MUTATIONS="1")
        source = b"""
            #include <stdio.h>
            int helper(void) { return puts("first"); }
            int main(void) { helper(); puts("second"); return fflush(stdout); }
        """
        command = ["clang", f"--ld-path={self.driver}", "-Wl,--build-id=sha1", "-pie", "-fPIE",
                   "-x", "c", "-", "-o", "app"]
        for _ in range(2):
            subprocess.run(command, input=source, cwd=self.root, env=self.env, check=True)
        # This also checks determinism on relink, the on-disk SHA and the
        # unmodified executable after Clang has removed the temporary inputs.
        records = runner.verify_programs(self.root, self.log, ["app"], linker)
        result = records["app"][1]
        self.assertEqual(result["status"], "verified", result)
        trial = result["mutations"]
        self.assertEqual(trial["control"], "verified", trial)
        self.assertEqual(set(trial["cases"]), set(mutations.FAMILIES))
        original = (self.root / "app").read_bytes()
        self.assertEqual(subprocess.check_output([self.root / "app"]), b"first\nsecond\n")
        for family, case in trial["cases"].items():
            with self.subTest(family=family):
                self.assertEqual(case["status"], "detected", case)
                self.assertNotIn("build id", case["reason"].lower())
                for edit in case["edits"]:
                    offset = edit["offset"]
                    before = bytes.fromhex(edit["before"])
                    self.assertEqual(original[offset:offset + len(before)], before)
                    self.assertNotEqual(edit["before"], edit["after"])
        self.assertEqual(len(trial["cases"]["entry_and_symbols"]["edits"]), 3)
        pointers = trial["cases"]["relative_pointers"]["edits"]
        self.assertEqual(len(pointers), 4)
        self.assertEqual([e["before"] for e in pointers], [e["after"] for e in reversed(pointers)])
        self.assertEqual(pointers[0]["before"], pointers[1]["before"])

        self.check_coordinated_edits(trial["cases"])

    def check_coordinated_edits(self, cases):
        def changes(family):
            edits = cases[family]["edits"]
            self.assertEqual(len(edits), mutations.COORDINATED[family])
            return [(int.from_bytes(bytes.fromhex(e["before"]), "little"),
                     int.from_bytes(bytes.fromhex(e["after"]), "little")) for e in edits]

        def swapped(a, b):
            self.assertEqual(a, b[::-1])

        lea, main, other = changes("startup_target")
        swapped(main, other)
        self.assertEqual(lea[1] - lea[0], (main[1] & (2**64 - 1)) - (main[0] & (2**64 - 1)))
        self.assertEqual([b - a for a, b in changes("frame_range")], [1, 1, -1])
        name_a, name_b, key_a, key_b = changes("versioned_imports")
        swapped(name_a, name_b)
        swapped(key_a, key_b)
        jump_a, push_a, got_b, jump_b, push_b, got_a = changes("lazy_binding")
        swapped(push_a, push_b)
        swapped(got_a, got_b)
        # Each x86-64 lazy resolver slot is one eight-byte word.
        for jump, push in [(jump_a, push_a), (jump_b, push_b)]:
            self.assertEqual(jump[1] - jump[0], 8 * (push[1] - push[0]))
        arrays = changes("startup_arrays")
        for first, second in zip(arrays[:3], arrays[3:]):
            swapped(first, second)

    def test_mutation_scoring_fails_closed_and_keeps_program_evidence(self):
        edit = {"offset": 24, "before": "02", "after": "03"}
        for outcome in ("detected", "survived", "unsupported", "missing", "empty",
                        "control_error", "checksum", "no_op", "partial"):
            with self.subTest(outcome=outcome), mock.patch.dict(os.environ, {
                "UPSTREAM_MUTATIONS": "1", "GITHUB_STEP_SUMMARY": str(self.root / "summary")
            }):
                report = validation.Report(self.root / "report.json")
                cases = {f: {"status": "not_applicable"} for f in mutations.FAMILIES}
                trial = {"control": "verified", "cases": cases}
                if outcome == "control_error":
                    trial = {"control": "error", "reason": "invalid baseline"}
                elif outcome == "missing":
                    cases.pop("call_target")
                elif outcome == "checksum":
                    cases["call_target"] = {"status": "detected", "edits": [edit], "reason": "build ID mismatch"}
                elif outcome == "partial":
                    cases["startup_arrays"] = {"status": "detected", "edits": [edit], "reason": "test"}
                elif outcome == "no_op":
                    cases["call_target"] = {"status": "detected", "edits": [dict(edit, after="02")], "reason": "test"}
                elif outcome != "empty":
                    cases["call_target"] = {"status": outcome, "edits": [edit], "reason": "test"}
                report.add("sample", {"app": {"status": "verified", "mutations": trial}})
                if outcome == "detected":
                    report.finish()
                else:
                    with self.assertRaisesRegex(SystemExit, "Mutation campaign"):
                        report.finish()
                saved = json.loads(report.path.read_text())
                self.assertEqual(saved["projects"]["sample"]["programs"]["app"]["mutations"], trial)
                totals = saved["mutations"]
                if outcome in {"missing", "empty", "control_error", "checksum", "no_op", "partial"}:
                    self.assertEqual(totals["errors"], 1)
                else:
                    self.assertEqual(totals["cases"][outcome], 1)
                    self.assertEqual(totals["cases"]["not_applicable"], len(mutations.FAMILIES) - 1)

    def test_unsupported_is_separate_from_failures(self):
        with mock.patch.dict(os.environ, {"UPSTREAM_MUTATIONS": "0", "GITHUB_STEP_SUMMARY": str(self.root / "summary")}):
            report = validation.Report(self.root / "report.json")
            report.add("sample", {"one": {"status": "unsupported", "reason": "feature"}})
            report.finish()
            report.add("other", {"two": {"status": "contradiction", "reason": "wrong byte"}})
            with self.assertRaisesRegex(SystemExit, "contradictions"):
                report.finish()
            self.assertEqual(json.loads(report.path.read_text())["totals"],
                             {"linked": 2, "unsupported": 1, "contradiction": 1, "error": 0, "verified": 0})

    def test_required_coverage_keeps_unsupported_evidence_without_mutations(self):
        with mock.patch.dict(os.environ, {"UPSTREAM_MUTATIONS": "0", "GITHUB_STEP_SUMMARY": str(self.root / "summary")}):
            report = validation.Report(self.root / "report.json", require_verified=True)
            report.add("first", {"ok": {"status": "verified"}})
            report.finish()
            report.add("second", {"lost": {"status": "unsupported", "reason": "new option"}})
            report.add("third", {"ok": {"status": "verified"}})
            with self.assertRaisesRegex(SystemExit, "1 required program"):
                report.finish()
            saved = json.loads(report.path.read_text())
            self.assertEqual(saved["projects"]["second"]["programs"]["lost"]["reason"], "new option")
            self.assertEqual(saved["totals"], {"linked": 3, "verified": 2, "unsupported": 1,
                                                "contradiction": 0, "error": 0})
            self.assertIn("| Total | 3 | 2 | 1 | 0 | 0 |", (self.root / "summary").read_text())

    def test_ctest_rejects_duplicates_and_skips(self):
        report = self.root / "results.xml"
        for second in ('name="one" status="run"', 'name="two" status="notrun"'):
            report.write_text('<testsuite tests="2"><testcase name="one" status="run"/>'
                              f'<testcase {second}/></testsuite>')
            with self.assertRaisesRegex(SystemExit, "distinct CTest passes"):
                runner.ctest_results(report, 2)

    def test_cache_only_publishes_verified_downloads(self):
        archive = self.root / "sample.tar.gz"
        digest = hashlib.sha256(b"ok").hexdigest()

        def download(command, check):
            Path(command[command.index("-o") + 1]).write_bytes(b"corrupt")

        with mock.patch.object(subprocess, "run", side_effect=download):
            with self.assertRaisesRegex(SystemExit, "SHA-256 mismatch"):
                runner.fetch(archive, digest)
            self.assertFalse(archive.exists())
            archive.write_bytes(b"corrupt")
            with self.assertRaisesRegex(SystemExit, "SHA-256 mismatch"):
                runner.fetch(archive, digest)

    def test_timeout(self):
        with contextlib.chdir(self.root), self.assertRaisesRegex(SystemExit, "timed out"):
            runner.run("sh", "-c", "sleep 60 & wait", timeout=0.1)

    def test_replays_links_in_parallel(self):
        # The pipes of concurrent runs pass descriptor 9, which dash cannot redirect.
        def launch(_):
            return bench_exec.run(["/bin/sh", "-c", "read -r line; echo out; echo err >&2"],
                                  cwd=self.root, environment=dict(os.environ))[1:]

        with ThreadPoolExecutor(max_workers=8) as pool:
            for result in pool.map(launch, range(64)):
                self.assertEqual(result, (0, True, "err\n"))

    def test_manifest(self):
        counts = {name: len(paths) for name, paths in runner.PROGRAMS.items()}
        self.assertEqual(sum(counts.values()), 588)
        self.assertEqual(sum(n for name, n in counts.items() if name not in runner.NIGHTLY), 429)
        self.assertEqual(len(runner.TOYS), 37)
