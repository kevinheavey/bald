import json
from pathlib import Path
import tempfile
import unittest

from check import check_flags, glibc_atexit, verify
from retry import LOCK


class DesktopTest(unittest.TestCase):
    def test_scope(self):
        self.assertEqual(set(LOCK["packages"]), {
            "app-editors/xvile-9.8z-r1", "games-arcade/gnujump-1.0.8-r2",
            "games-simulation/micropolis-1.0_p20250710", "x11-wm/ratpoison-1.4.9-r3",
        })
        for cpv, recipe in LOCK["packages"].items():
            self.assertEqual(recipe["archive"]["cpv"], cpv)
            self.assertIn("/resolve/d816a027f196fc4fa25e17e3fa50815deac0e394/",
                          recipe["archive"]["url"])
            self.assertRegex(recipe["archive"]["sha256"], r"^[a-f0-9]{64}$")
            self.assertTrue(set(recipe.get("variants", {}))
                            <= set(recipe["dependencies"]))
            pins = LOCK["objects"] | recipe.get("variants", {})
            for name in recipe["dependencies"]:
                self.assertRegex(pins[name]["sha256"], r"^[a-f0-9]{64}$")
                if name.startswith("media-libs/libsdl"):
                    self.assertEqual("opengl" in pins[name]["use"].split(),
                                     cpv.startswith("games-arcade/"))

    def test_last_flags(self):
        check_flags("-O2 -O0 -g -pipe -fno-strict-aliasing")
        for flags in ("-O0", "-g", "-O0 -g -Os", "-g -O0 -g0", "-Og -g"):
            with self.assertRaises(ValueError):
                check_flags(flags)

    def test_glibc_provenance(self):
        lines = [
            "DW_AT_producer : GNU C11 15.3.0 -U _FORTIFY_SOURCE -D _FORTIFY_SOURCE=3 "
            "-m64 -march=x86-64 -mtune=generic -g -g -g -O2 -O2 -std=gnu11 -fgnu89-inline "
            "-fmerge-all-constants -frounding-math -ftrapping-math -fstack-protector-strong "
            "-fno-common -fmath-errno -fcf-protection=full -fPIC -fcf-protection=full "
            "-ftls-model=initial-exec -foffload-options=-fno-stack-protector "
            "-foffload-options=-fcf-protection=none",
            "DW_AT_language : 29 (C11)",
            "DW_AT_name : atexit.c",
            "DW_AT_comp_dir : /var/tmp/portage/sys-libs/glibc-2.43-r7/work/glibc-2.43/stdlib",
        ]
        inputs = [dict(path="/usr/lib64/libc_nonshared.a",
                       sha256="c238b263af7146a7b99debbb442461e08a202d49a1698b7ac4047d10556de924")]
        self.assertTrue(glibc_atexit(lines, inputs))
        self.assertFalse(glibc_atexit(lines, []))
        self.assertFalse(glibc_atexit(lines[:3] + ["DW_AT_comp_dir : /work"], inputs))
        lines[0] += " -O3"
        self.assertFalse(glibc_atexit(lines, inputs))

    def test_capture(self):
        cpv = "app-editors/xvile-9.8z-r1"
        recipe = LOCK["packages"][cpv]
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / cpv.replace("/", "__")
            links = root / "records/links-bfd"
            links.mkdir(parents=True)
            (links / "link.json").write_text(json.dumps(
                dict(output="xvile", output_sha256="a" * 64, exit=0)))
            (root / "executable.sha256").write_text("a" * 64)
            packages = [dict(cpv=k, USE=v["use"], BINPKGMD5=v["md5"])
                        for k, v in LOCK["objects"].items() if k in recipe["dependencies"]]
            (root / "records/installed.json").write_text(json.dumps(dict(packages=packages)))
            (root / "status").write_text("0")
            (root / "archives").write_text("vile-9.8z.tgz")
            (root / "effective.json").write_text(json.dumps(dict(
                A="vile-9.8z.tgz", USE=recipe["release_use"], CFLAGS="-O0 -g -pipe", CXXFLAGS="-O0 -g -pipe")))
            (root / "producers").write_text("DW_AT_producer GNU C -g -O0\n" * 60)
            verify(root)
            for file, bad in [("archives", "vile-9.8z.tgz extra.asc"),
                              ("producers", ""), ("producers", "DW_AT_producer -g -O0"), ("producers", "DW_AT_producer -g -O0\nDW_AT_producer -g -O2"),
                              ("executable.sha256", "b" * 64), ("status", "1"), ("records/links-bfd/link.json", '{"exit":1}')]:
                path = root / file
                original = path.read_text()
                path.write_text(bad)
                with self.assertRaises(ValueError):
                    verify(root)
                path.write_text(original)
            packages[0]["BINPKGMD5"] = "0" * 32
            (root / "records/installed.json").write_text(json.dumps(dict(packages=packages)))
            with self.assertRaises(ValueError):
                verify(root)


if __name__ == "__main__":
    unittest.main()
