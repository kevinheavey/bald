"""Exercise the focused runner across the Cargo and libtest process boundaries."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("test-focused.py").resolve()


class Focused(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="focused tests ")
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.log = self.root / "calls"
        self.env = dict(os.environ, PATH=f"{self.root}{os.pathsep}{os.environ['PATH']}", LOG=str(self.log))
        self.program("cargo", """
log(sys.argv[1:])
if 'FAIL_BUILD' in os.environ:
    sys.exit("build failed")
""")

    def program(self, name, body):
        path = self.root / name
        path.write_text(f"#!{sys.executable}\n" + """
import json, os, sys
def log(args):
    with open(os.environ['LOG'], 'a') as out:
        print(json.dumps(args), file=out)
""" + body)
        path.chmod(0o755)
        return str(path)

    def run_focus(self, *args, status=0):
        result = subprocess.run([sys.executable, SCRIPT, *args], cwd=self.root, env=self.env,
                                text=True, capture_output=True)
        self.assertEqual(result.returncode, status, result.stderr)
        return result

    def calls(self):
        return [json.loads(line) for line in self.log.read_text().splitlines()]

    def test_shared_filter_uses_plain_cargo_every_time(self):
        for _ in range(2):
            self.run_focus("one=gc", "two=gc", "--", "--skip", "some name")
        self.assertEqual(self.calls(), [
            ["test", "--locked", "--profile", "ci-test", "-p", "bald", "--test", "one",
             "--test", "two", "--", "gc", "--skip", "some name"]
        ] * 2)

    def test_distinct_filters_follow_executable_and_keep_diagnostics(self):
        self.run_focus("--no-fail-fast", "one", "two=a::b = *", "--", "--exact", "--nocapture")
        [command] = self.calls()
        self.assertIn("--no-fail-fast", command)
        config = command[command.index("--config") + 1]
        runner = json.loads(config.removeprefix('target."cfg(all())".runner='))
        args = command[command.index("--") + 1:]
        self.assertEqual(args[0], "--bald-focused-filters")
        for name in ("two", "one"):
            binary = self.program(name + "-0123456789abcdef", """
log(sys.argv)
print("test output")
print("assertion failed", file=sys.stderr)
sys.exit(101)
""")
            result = subprocess.run([*runner, binary, *args], env=self.env, text=True, capture_output=True)
            self.assertEqual(result.returncode, 101)
            self.assertEqual(result.stdout, "test output\n")
            self.assertIn("assertion failed", result.stderr)
            expected = ["a::b = *"] if name == "two" else []
            self.assertEqual(self.calls()[-1], [binary, *expected, "--exact", "--nocapture"])

    def test_build_failure_is_final(self):
        self.env["FAIL_BUILD"] = "1"
        result = self.run_focus("one", "two=x", status=1)
        self.assertIn("build failed", result.stderr)
        self.assertEqual(len(self.calls()), 1)

    def test_reject_ambiguous_selections(self):
        for args in [(), ("*",), ("one", "one=x"), ("one=",), ("one=--list",), ("--release", "one")]:
            with self.subTest(args=args):
                self.run_focus(*args, status=2)
        self.assertFalse(self.log.exists())

    def test_unexpected_executable_fails_closed(self):
        for name in ("other-0123456789abcdef", "one-stale"):
            binary = self.program(name, "log(sys.argv)")
            result = self.run_focus("--dispatch", binary, "--bald-focused-filters", '{"one":[]}', status=1)
            self.assertIn("unexpected focused test", result.stderr)
        self.assertFalse(self.log.exists())


class NativeReuse(unittest.TestCase):
    """Real Cargo, including build script output and a path dependency."""

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        self.cache = self.base / "cache"
        self.external = self.base / "external"
        self.external.write_text("original")
        self.root = self.base / "first"
        for directory in ("scripts", "tests", "dep/src"):
            (self.root / directory).mkdir(parents=True)
        for script in (SCRIPT, SCRIPT.with_name("focused_reuse.py")):
            shutil.copy(script, self.root / "scripts")
        (self.root / "Cargo.toml").write_text("""
[package]
name = "bald"
version = "0.0.1"
edition = "2021"
[dependencies]
dep = { path = "dep" }
[profile.ci-test]
inherits = "dev"
""")
        (self.root / "dep/Cargo.toml").write_text('[package]\nname="dep"\nversion="0.1.0"\n')
        (self.root / "dep/src/lib.rs").write_text('pub const VALUE: &str = "one";')
        (self.root / "build.rs").write_text("""
fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    let value = std::fs::read_to_string(std::env::var("INPUT").unwrap()).unwrap();
    println!("cargo:rustc-env=EXTERNAL={value}");
}
""")
        (self.root / "tests/elf_probe.rs").write_text("""
#[test]
fn probe() {
    println!("probe {} {} {}", dep::VALUE, env!("EXTERNAL"), env!("CARGO_MANIFEST_DIR"));
}
""")
        self.env = dict(os.environ, INPUT=str(self.external), CARGO_TARGET_DIR=str(self.base / "shared"))
        subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=self.root, env=self.env,
                       capture_output=True, check=True)

    def probe(self, host="one", status=0):
        args = ["--host-id", host] if host else []
        result = subprocess.run([sys.executable, "scripts/test-focused.py", "--reuse-dir", self.cache,
                                 "--external-input", self.external, *args, "elf_probe=probe", "--", "--nocapture"],
                                cwd=self.root, env=self.env, capture_output=True, text=True)
        self.assertEqual(result.returncode, status, result.stderr)
        self.assertFalse((self.base / "shared").exists())
        if not status:
            return next(line for line in result.stdout.splitlines() if line.startswith("probe "))

    def test_cross_checkout_and_changed_inputs(self):
        cold = self.probe()
        self.assertIn("probe one original", cold)
        self.root = shutil.copytree(self.root, self.base / "second", copy_function=shutil.copy)
        self.assertEqual(self.probe(), cold)
        dep = self.root / "dep/src/lib.rs"
        timestamp = dep.stat().st_mtime_ns
        dep.write_text(dep.read_text().replace("one", "two"))
        os.utime(dep, ns=(timestamp, timestamp))
        self.assertIn("probe two original", self.probe())
        self.external.write_text("changed")
        self.assertIn("probe two changed", self.probe())
        build = self.root / "build.rs"
        build.write_text(build.read_text().replace("{value}", "new-{value}"))
        self.assertIn("probe two new-changed", self.probe())
        test = self.root / "tests/elf_probe.rs"
        test.write_text(test.read_text().replace("probe {}", "probe edited {}"))
        self.assertIn("probe edited two new-changed", self.probe())

    def test_redirected_inputs_and_outputs(self):
        original = self.external
        other = self.base / "other"
        shutil.copy(original, other)
        self.external = self.base / "link"
        self.external.symlink_to(original)
        self.env["INPUT"] = str(self.external)
        before = self.probe()
        self.external.unlink()
        self.external.symlink_to(other)
        after = self.probe()
        self.assertNotEqual(before, after)

        source = Path((self.cache / "last-success").read_text().splitlines()[1])
        target = source / "target"
        target.rename(self.base / "target-away")
        target.symlink_to(self.base / "shared")
        self.assertNotEqual(after, self.probe())

    def test_environment_failure_and_uncertainty(self):
        initial = self.probe()
        self.env["RUSTFLAGS"] = "-Copt-level=1"
        flags = self.probe()
        self.assertNotEqual(initial, flags)
        host = self.probe("two")
        self.assertNotEqual(flags, host)
        self.assertNotEqual(self.probe(None), self.probe(None))
        test = self.root / "tests/elf_probe.rs"
        test.write_text("invalid rust")
        self.probe(status=101)
        self.assertFalse((self.cache / "last-success").exists())


if __name__ == "__main__":
    unittest.main()
