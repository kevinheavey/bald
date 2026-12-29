import hashlib
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import retry
import verify


class SoundDeps(unittest.TestCase):
    def test_plan(self):
        recipes = retry.LOCK["packages"]
        self.assertEqual(len(recipes), 6)
        self.assertEqual(len(retry.LOCK["objects"]), 17)
        for cpv, recipe in recipes.items():
            self.assertEqual(cpv, recipe["archive"]["cpv"])
            self.assertEqual(recipe["files"], [recipe["archive"]["file"]])
            for name in recipe["dependencies"]:
                dep = retry.LOCK["objects"][name]
                self.assertRegex(dep["sha256"], "^[0-9a-f]{64}$")
                self.assertRegex(dep["md5"], "^[0-9a-f]{32}$")
                self.assertGreater(dep["size"], 0)
        jack = set(recipes["media-sound/jack-audio-connection-kit-0.125.0-r1"]["dependencies"])
        capture = set(recipes["media-sound/jack_capture-0.9.73-r1"]["dependencies"])
        self.assertEqual(len(jack & capture), 7)
        self.assertIn("sys-libs/db-5.3.28-r11", jack)

    def test_binary_offline(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(retry, "download") as fetch:
            cache = Path(folder)
            dep = dict(sha256=hashlib.sha256(b"test").hexdigest(), md5=hashlib.md5(b"test").hexdigest())
            path = cache / dep["sha256"]
            with self.assertRaises(FileNotFoundError):
                retry.binary(cache, dep, False)
            path.write_bytes(b"test")
            self.assertEqual(retry.binary(cache, dep, False), path)
            with self.assertRaisesRegex(ValueError, "md5"):
                retry.binary(cache, dict(dep, md5="0" * 32), False)
            path.write_bytes(b"other")
            with self.assertRaisesRegex(ValueError, "sha256"):
                retry.binary(cache, dep, False)
            fetch.assert_not_called()

    def test_effective(self):
        recipe = retry.LOCK["packages"]["media-libs/freeverb3-3.2.1-r4"]
        a = "freeverb3-3.2.1.tar.xz"
        effective = dict(A=a, CHOST="x86_64-pc-linux-gnu", USE=recipe["use"], LDFLAGS=recipe["ldflags"],
                         CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe")
        verify.settings(recipe, effective, a)
        for key in effective:
            with self.subTest(key=key), self.assertRaises(ValueError):
                verify.settings(recipe, dict(effective, **{key: "other"}), a)
        with self.assertRaises(ValueError):
            verify.settings(recipe, effective, a + " " + a)

    def test_empty_assembly_is_exact(self):
        cpv = "media-libs/smpeg2-2.0.0-r4"
        digest = "d3810d7d99d615d619ae3a56e4d023dde070df6a27f672bae6de83f5c0fdfa7a"
        name = ".libs/mmxflags_asm.o"
        self.assertTrue(verify.empty_input(cpv, name, digest))
        self.assertFalse(verify.empty_input(cpv, name, "0" * 64))
        self.assertFalse(verify.empty_input(cpv, "foo.o", digest))
        self.assertFalse(verify.empty_input("other", name, digest))

    def test_disabled_features(self):
        cpv = "media-sound/ncmpcpp-0.10.1-r1"
        for name, digest in verify.EMPTY_CPP.items():
            self.assertTrue(verify.empty_input(cpv, name, digest))
            self.assertFalse(verify.empty_input(cpv, name, "0" * 64))
            self.assertFalse(verify.empty_input("other", name, digest))

    def test_all_producers(self):
        good = "DW_AT_producer : GNU C++ -g -O0"
        self.assertTrue(verify.producers(good + " -O0"))
        for dump in ("", good + " -O2", good.replace("-g", "-g0"),
                     good + "\nDW_AT_producer : GNU C -g -O3"):
            with self.assertRaises(ValueError):
                verify.producers(dump)


if __name__ == "__main__":
    unittest.main()
