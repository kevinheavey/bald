"""Focused tests for archive selection and final GCC DWARF settings."""

import subprocess
import unittest

from render import HERE, TREE, archive_for, verify_pilot


class RenderTests(unittest.TestCase):
    def setUp(self):
        self.row = dict(cpv="x/y-1", tree_commit=TREE, use="jpeg")
        self.config = dict(cpv="x/y-1", use="jpeg", files=["distfiles/a/y.tgz"])
        self.recipe = dict(
            cpv="x/y-1",
            configurations=[self.config, dict(self.config, use="jpeg test")],
            archives=[dict(cpv="x/y-1", url="https://example.org/resolve/rev/distfiles/a/y.tgz",
                           file="y.tgz")],
        )

    def test_select_release(self):
        self.assertEqual(archive_for(self.recipe, self.row)["file"], "y.tgz")

    def test_wrong_archive(self):
        self.config["files"] = ["distfiles/b/y.tgz"]
        with self.assertRaises(ValueError):
            archive_for(self.recipe, self.row)

    def test_ambiguous_use(self):
        self.recipe["configurations"].append(self.config)
        with self.assertRaises(ValueError):
            archive_for(self.recipe, self.row)

    def test_pilot(self):
        archive = archive_for(self.recipe, self.row)
        effective = dict(A="y.tgz", USE="jpeg", CFLAGS="-O0 -g", CXXFLAGS="-O0 -g")
        verify_pilot(archive, self.row, effective, "y.tgz\n")
        for change in [dict(A="other"), dict(USE="test"), dict(CFLAGS="-O0 -g -Og"),
                       dict(CXXFLAGS="-O0 -g0")]:
            with self.assertRaises(ValueError):
                verify_pilot(archive, self.row, effective | change, "y.tgz")
        with self.assertRaises(ValueError):
            verify_pilot(archive, self.row, effective, "")

    def test_producers(self):
        good = "DW_AT_producer : GNU C17 -g -O0 -pipe\n"
        for text, ok in [
            ("", False), (good, True), (good * 2, True),
            (good + good.replace("-O0", "-O0 -O3"), False),
            (good.replace("-g", "-g -g0"), False),
            (good.replace("-g", ""), False),
            (good.replace("-O0", "-Os -O0"), True),
        ]:
            with self.subTest(text=text):
                result = subprocess.run(
                    ["awk", "-f", HERE / "flags.awk"], input=text,
                    text=True, capture_output=True,
                )
                self.assertEqual(result.returncode, 0 if ok else 1)


if __name__ == "__main__":
    unittest.main()
