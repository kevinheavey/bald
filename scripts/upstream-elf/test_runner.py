"""Exercise the real linker driver and the runner's failure paths without downloads."""

from concurrent.futures import ThreadPoolExecutor
import contextlib
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest import mock

import run as runner


class RunnerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.driver = runner.build_driver()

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
