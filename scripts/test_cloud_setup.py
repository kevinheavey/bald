"""Exercise cloud startup dispatch without changing a snapshot or downloading tools."""
import os
import platform
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


@unittest.skipUnless(platform.system() == "Linux", "Linux snapshot")
class CloudSetup(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.scripts = Path(tmp.name) / "scripts"
        self.scripts.mkdir()
        self.setup = self.scripts / "setup-cloud-bench.sh"
        shutil.copy(Path(__file__).with_name(self.setup.name), self.setup)
        (self.scripts / "cloud-validation.sh").write_text('echo "validate $*"\nexit 17\n')
        (self.scripts / "cloud-bench-env.sh").write_text("echo bench\nexit 23\n")

    def invoke(self, *flags):
        return subprocess.run(["bash", self.setup, *flags], capture_output=True, text=True,
                              env={**os.environ, "RUSTUP_TOOLCHAIN": "unused"})

    def test_startup_survives_validation_failure(self):
        result = self.invoke()
        self.assertEqual(result.returncode, 0)
        self.assertEqual(result.stdout.strip(), "validate")
        self.assertIn("--validate", result.stderr)

    def test_timeout_does_not_abort_startup(self):
        timeout = self.scripts / "timeout"
        timeout.write_text("#!/bin/sh\nexit 124\n")
        timeout.chmod(0o755)
        env = {**os.environ, "PATH": f"{self.scripts}:{os.environ['PATH']}"}
        result = subprocess.run(["bash", self.setup], env=env, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertIn("--validate", result.stderr)

    @unittest.skipUnless(platform.machine() in ("x86_64", "aarch64"), "Linux CI pins")
    def test_damaged_download_preserves_previous_nextest(self):
        root = self.scripts.parent
        fake = self.scripts / "curl"
        fake.write_text('#!/bin/sh\nwhile [ "$1" != -o ]; do shift; done\necho bad > "$2"\n')
        fake.chmod(0o755)
        binary = root / "bin" / "cargo-nextest"
        binary.parent.mkdir()
        binary.write_text("#!/bin/sh\necho cargo-nextest 0.0.1\n")
        binary.chmod(0o755)
        env = {**os.environ, "PATH": f"{self.scripts}:{os.environ['PATH']}", "CARGO_HOME": str(root)}
        result = subprocess.run(["bash", Path(__file__).with_name("install-nextest.sh")],
                                env=env, capture_output=True, text=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("SHA-256", result.stderr)
        self.assertIn("0.0.1", binary.read_text())
        self.assertEqual(list(binary.parent.iterdir()), [binary])

    def test_explicit_checks_are_strict(self):
        for flag in ["--validate", "--extended"]:
            result = self.invoke(flag)
            self.assertEqual(result.returncode, 17)
            self.assertEqual(result.stdout.strip(), f"validate {flag}")

    def test_benchmark_modes_remain_strict(self):
        for flag in ["--bench", "--diagnostic"]:
            result = self.invoke(flag)
            self.assertEqual(result.returncode, 23)
            self.assertEqual(result.stdout.strip(), "bench")

    def test_invalid_options_do_nothing(self):
        for flags in [["--typo"], ["--bench", "--diagnostic"], [""]]:
            result = self.invoke(*flags)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(result.stdout, "")


if __name__ == "__main__":
    unittest.main()
