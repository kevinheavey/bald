"""Tests for the native link inventory of a fresh Cargo build."""
import tempfile
import unittest
from pathlib import Path

from script_support import load_script

build = load_script("verify-validator-cargo-build.py")


class NativeLinks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.rows = []
        for kind in ["bin", "custom-build", "proc-macro"]:
            path = self.root / kind
            path.write_text(kind)
            self.rows.append(dict(reason="compiler-artifact", target=dict(kind=[kind]), package_id=kind,
                                  filenames=[str(path)], executable=str(path), fresh=False))

    def test_inventory_requires_one_capture_per_native_link_including_macros(self):
        programs = build.artifacts(self.rows)
        self.assertEqual({path.name: row["kind"] for path, row in programs.items()},
                         {kind: kind for kind in ("bin", "custom-build", "proc-macro")})
        with self.assertRaisesRegex(ValueError, "missing native links"):
            links = self.root / "links"
            links.mkdir()
            build.check(links, None, {self.root / "proc-macro": programs[self.root / "proc-macro"]}, {}, None)

    def test_build_with_macros_cannot_silently_lose_coverage(self):
        self.assertEqual(len(build.artifacts(self.rows[:2])), 2)
        with self.assertRaisesRegex(ValueError, "missing proc-macro"):
            build.artifacts(self.rows[:2], require_macro=True)

    def test_only_the_matching_binary_can_use_cargos_per_unit_directory(self):
        file = self.root / "test-package"
        programs = {file: dict(kind="bin")}
        generated = self.root / "build/test-package/1234/out/test_package"
        self.assertEqual(build.artifact_key(programs, generated, file.name), file)
        for path in [generated.with_name("test_other"), self.root / "build/test-other/1234/out/test_package",
                     self.root / "build/test-package/../out/test_package", self.root / "test_package"]:
            with self.assertRaises(ValueError):
                build.artifact_key(programs, path, file.name)
        with self.assertRaises(ValueError):
            build.artifact_key({file: dict(kind="custom-build")}, generated, file.name)

    def test_missing_duplicate_cached_or_mismatched_output(self):
        for rows in [self.rows[:1], self.rows[::2], self.rows + [self.rows[1]], self.rows + [self.rows[2]],
                     [dict(self.rows[0], fresh=True), *self.rows[1:]],
                     [dict(self.rows[0], executable=str(self.root / "custom-build")), *self.rows[1:]]]:
            with self.assertRaises(ValueError):
                build.artifacts(rows)


if __name__ == "__main__":
    unittest.main()
