"""Exercise the real linker driver and the runner's failure paths without downloads."""

from concurrent.futures import ThreadPoolExecutor
import contextlib
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock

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
        self.env = {**os.environ, "UPSTREAM_LINKS": str(self.log), "UPSTREAM_LINKER": shutil.which("ld.lld")}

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

    def test_unsupported_is_separate_from_failures(self):
        with mock.patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": str(self.root / "summary")}):
            report = validation.Report(self.root / "report.json")
            report.add("sample", {"one": {"status": "unsupported", "reason": "feature"}})
            report.finish()
            report.add("other", {"two": {"status": "contradiction", "reason": "wrong byte"}})
            with self.assertRaisesRegex(SystemExit, "contradictions"):
                report.finish()
            self.assertEqual(json.loads(report.path.read_text())["totals"],
                             {"linked": 2, "unsupported": 1, "contradiction": 1, "error": 0, "verified": 0})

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

    def test_manifest(self):
        counts = {name: len(paths) for name, paths in runner.PROGRAMS.items()}
        self.assertEqual(sum(counts.values()), 588)
        self.assertEqual(sum(n for name, n in counts.items() if name not in runner.NIGHTLY), 429)
        self.assertEqual(len(runner.TOYS), 37)
