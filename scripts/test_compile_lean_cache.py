"""Exercise real Lean cache reuse across independent compiler processes."""

from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parent


class Cache(unittest.TestCase):
    def test_native(self):
        root = Path(self.enterContext(tempfile.TemporaryDirectory()))
        subprocess.run([SCRIPTS / "check-lean-version.sh"], check=True)
        modules = root / "modules"
        objects = root / "objects"
        base = root / "Base.lean"
        base.write_text("def value := 1\n")
        main = root / "Main.lean"
        main.write_text("import Base\nopen Nat\n/-- A name to\nimport following the others. -/\n"
                        "def main : IO Unit := IO.println value\n")

        def build(index, expected="1"):
            out = root / str(index)
            out.mkdir()
            env = dict(os.environ, LEAN_PATH=str(out), BALD_LEAN_MODULES=str(modules),
                       BALD_LEAN_OBJECTS=str(objects))
            result = subprocess.run([sys.executable, SCRIPTS / "compile-lean.py", "--deps", "--opt", "1",
                                     "Base", "--exe", "Main"], cwd=root, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if expected is None:
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("unknown identifier", result.stdout.lower())
                self.assertFalse((out / "Main").exists())
            else:
                self.assertEqual(result.returncode, 0, result.stdout)
                self.assertEqual(subprocess.check_output([out / "Main"], text=True), expected + "\n")
            return result.stdout

        with ThreadPoolExecutor(2) as pool:
            list(pool.map(build, [1, 2]))
        self.assertIn("Compiled 0 modules, and found 2", build(3))
        for index, suffix in enumerate(("c", "olean", "o"), 4):
            victim = next((objects if suffix == "o" else modules).glob(f"*.{suffix}"))
            data = victim.read_bytes()
            victim.write_bytes(bytes([data[0] ^ 1]) + data[1:])
            kind = "object files" if suffix == "o" else "modules"
            self.assertIn(f"Compiled 1 {kind}, and found 1", build(index))
        stamp = base.stat().st_mtime_ns
        base.write_text("def value := 2\n")
        os.utime(base, ns=(stamp, stamp))
        self.assertIn("Compiled 2 modules, and found 0", build(7, "2"))
        base.write_text("def other := 2\n")
        build(8, None)


if __name__ == "__main__":
    unittest.main()
