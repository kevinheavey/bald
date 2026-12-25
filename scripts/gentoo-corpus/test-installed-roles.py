"""Regression cases for temporary filenames on real installed binaries."""
import runpy
import unittest
from pathlib import Path


link_role = runpy.run_path(str(Path(__file__).with_name("build-dataset.py")))["link_role"]


class InstalledRoleTests(unittest.TestCase):
    def classify(self, output="a.out", *, cwd="/build", build_id="ab", exit_code=0,
                 installed=("ab",), kind="dyn"):
        record = {"cwd": cwd, "output": output, "output_kind": kind,
                  "output_build_id": build_id, "exit": exit_code}
        return link_role(record, set(installed))

    def test_external_go_link_before_install(self):
        self.assertEqual(self.classify("/tmp/go-build42/b001/exe/a.out"), "shipped")

    def test_installed_in_spite_of_probe_spelling(self):
        for name in ("conftest", "cmTC_45ab", "sanitycheckc", "try_app.so"):
            with self.subTest(name=name):
                self.assertEqual(self.classify(name), "shipped")

    def test_installed_in_probe_directory(self):
        self.assertEqual(self.classify("helper", cwd="/build/meson-private/a"), "shipped")

    def test_no_build_id(self):
        for build_id in ("", None):
            self.assertEqual(self.classify(build_id=build_id, installed=(build_id,)), "configure-probe")

    def test_distinct_build_id(self):
        self.assertEqual(self.classify(installed=("cd",)), "configure-probe")
        self.assertEqual(self.classify("libfoo.so", installed=()), "build-internal")

    def test_failed_link_cannot_have_produced_a_shipped_file(self):
        self.assertEqual(self.classify(exit_code=1), "configure-probe")
        self.assertEqual(self.classify("helper", exit_code=1), "build-internal")

    def test_noninstalled_roles_are_still_distinct(self):
        self.assertEqual(self.classify("unit", cwd="/build/tests", installed=()), "test")
        self.assertEqual(self.classify("partial.o", kind="rel", installed=()), "relocatable")
        self.assertEqual(self.classify("libfoo.so"), "shipped")


if __name__ == "__main__":
    unittest.main()
