"""Offline fixtures and optional checks against all four completed captures."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import recipe
import verify


class QtImages(unittest.TestCase):
    def test_scope(self):
        self.assertEqual(set(recipe.TARGETS), {
            "media-gfx/converseen-0.15.2.2", "media-gfx/phototonic-3.3.0",
            "media-gfx/qimgv-1.0.2_p20250721", "media-gfx/scantailor-advanced-1.0.19",
        })
        self.assertEqual(recipe.TARGETS.keys(), recipe.PLAN_SHA256.keys())
        self.assertEqual(recipe.TARGETS.keys(), recipe.EXTRA.keys())
        self.assertEqual(recipe.TARGETS[recipe.SCANTAILOR], "scantailor")
        self.assertEqual(recipe.qt.REV, "74401795299e7be1654b8dd0f72a8b41ab0f639e")
        self.assertEqual(recipe.qt.PILOT, "gentoo-debug/recovery-20261230/w001/part-01/")
        self.assertEqual(recipe.sources.REV, "d816a027f196fc4fa25e17e3fa50815deac0e394")

    def test_offline_miss_and_corruption(self):
        with tempfile.TemporaryDirectory() as tmp, patch("subprocess.run") as command:
            path = Path(tmp)
            with self.assertRaises(FileNotFoundError):
                recipe.prepare(path, path, [recipe.QIMGV], False)
            (path / "SHA256SUMS").write_bytes(b"wrong revision")
            with self.assertRaisesRegex(ValueError, "sha256 mismatch"):
                recipe.prepare(path, path, [recipe.QIMGV], False)
            command.assert_not_called()

    def test_build_dependencies(self):
        cpv = recipe.SCANTAILOR
        qt, tools, boost = recipe.QTBASE, recipe.QTTOOLS, recipe.BOOST
        base = {"sha256": "qtbase"}
        need = dict(SLOT="6/6.11.3", USE="linguist opengl", BINPKGMD5="original")
        replacement = dict(need, sha256=recipe.OPENGL_TOOLS, BINPKGMD5="alternative")
        exact = dict(SLOT="0/1.91.0", USE="zlib", BINPKGMD5="boost")
        build = dict(dependencies=json.dumps([[tools, need], [boost, exact]]))
        roots = {cpv: {qt: base}, recipe.CREATOR: {qt: base, tools: replacement},
                 recipe.LOGSTALGIA: {boost: exact}}
        selected, changes = recipe.providers(cpv, build, roots)
        self.assertEqual(changes, {tools: need})
        self.assertEqual(selected, {qt: base, tools: replacement, boost: exact})
        for package, diff in ((replacement, dict(sha256="unapproved")),
                              (replacement, dict(USE="linguist")),
                              (exact, dict(SLOT="0/1.90.0")),
                              (exact, dict(BINPKGMD5="substitute"))):
            with self.subTest(diff=diff), patch.dict(package, diff), self.assertRaises(ValueError):
                recipe.providers(cpv, build, roots)
        roots[cpv][qt] = dict(sha256="other variant")
        with self.assertRaisesRegex(ValueError, "incompatible Qt"):
            recipe.providers(cpv, build, roots)

    def test_qimgv_system_unit_requires_pinned_archive(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "records").mkdir()
            path = root / "records/installed.json"
            bad_owner = {verify.LIBC: "sys-libs/glibc-2.43-r6"}
            path.write_text(json.dumps({"input_owners": bad_owner}))
            item = {"path": verify.LIBC, "sha256": verify.LIBC_SHA256}
            with self.assertRaisesRegex(ValueError, "wrong glibc archive"):
                verify.glibc_unit(root, {"inputs": [item]}, root)
            path.write_text(json.dumps({"input_owners": {verify.LIBC: "sys-libs/glibc-2.43-r7"}}))
            with self.assertRaisesRegex(ValueError, "wrong glibc archive"):
                verify.glibc_unit(root, {"inputs": [dict(item, sha256="bad")]}, root)

    def test_select_final_link(self):
        cpv = recipe.CONVERSEEN
        cwd = f"/var/tmp/portage/{cpv}/work/build"
        path = cwd + "/converseen"
        good = dict(cwd=cwd, output="converseen", env={"EBUILD_PHASE": "compile"},
                    exit=0, flavor="bfd", depfile=True, output_kind="dyn",
                    output_size=1234, output_sha256="a" * 64)
        excluded = [("probe", dict(good, env={"EBUILD_PHASE": "configure"})),
                    ("failure", dict(good, exit=1)),
                    ("other", dict(good, output="tools/converseen"))]
        final = ("final", good)
        name, _, skipped = verify.select([final, *excluded], cpv, path)
        self.assertEqual((name, len(skipped)), ("final", 3))
        for invalid in (excluded, [final, final], [("lld", dict(good, flavor="lld"))],
                        [("wrong", dict(good, env={"EBUILD_PHASE": "install"}))]):
            with self.assertRaises(ValueError):
                verify.select(invalid, cpv, path)
        with self.assertRaises(ValueError):
            verify.select([final], cpv, cwd + "/../converseen")

    def test_empty_moc_workaround(self):
        self.assertEqual(recipe.cxxflags(recipe.CONVERSEEN), "-O0 -g -pipe -g3")
        self.assertEqual(recipe.cxxflags(recipe.PHOTOTONIC), "-O0 -g -pipe")
        verify.check_producer("GNU C++17 -g -g3 -O0")

    def test_last_flags(self):
        verify.check_producer("GNU C++17 -O2 -g -O0")
        for bad in ("-g -O0 -O", "-g -O0 -Og", "-g -O0 -O2", "-O0 -g -g0",
                    "-O0", "-g", "-O0 -ggdb3"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                verify.check_producer("GNU C++17 " + bad)


@unittest.skipUnless(os.getenv("W33_QT_IMAGES_RUN"), "set W33_QT_IMAGES_RUN to a complete run")
class Captures(unittest.TestCase):
    def test_regenerate_evidence(self):
        out = Path(os.environ["W33_QT_IMAGES_RUN"]).resolve()
        # Provider, direct-object and final target CU counts from the recovered builds.
        expected = {
            recipe.CONVERSEEN: (34, 46, 46),
            recipe.PHOTOTONIC: (38, 45, 45),
            recipe.QIMGV: (38, 121, 121),
            recipe.SCANTAILOR: (40, 23, 339),
        }
        for cpv, target in recipe.TARGETS.items():
            with self.subTest(cpv=cpv):
                seed = cpv.replace("/", "__")
                plan = json.loads((out / seed / "retry.json").read_bytes())
                self.assertEqual(plan["recipe"]["cpv"], cpv)
                root = out / "recaptured" / seed
                actual = verify.verify(plan, root)
                self.assertEqual(actual, json.loads((root / "qt-images.json").read_bytes()))
                self.assertEqual(Path(actual["output"]).name, target)
                self.assertEqual((len(plan["providers"]), len(actual["direct_objects"]),
                                  sum(actual["producers"].values())), expected[cpv])
                replay = json.loads((root / "relink.json").read_bytes())
                self.assertEqual(replay, dict(record=actual["record"], linker=recipe.LINKER,
                                              sha256=actual["sha256"]))
                if cpv == recipe.QIMGV:
                    self.assertEqual(actual["effective"]["A"], ["qimgv-1..tar.gz"])
                    self.assertEqual([u["name"] for u in actual["external_units"]], ["atexit.c"])
                    with self.assertRaisesRegex(ValueError, "unmatched external"):
                        verify.final_units(root / "final.elf", cpv, [])
                else:
                    self.assertFalse(actual["external_units"])
                for archive in plan["recipe"]["archives"]:
                    recipe.qt.check(out / seed / "distfiles" / archive["file"], archive["sha256"])
                for dep, info in plan["providers"].items():
                    recipe.qt.check(out / seed / "binpkgs" / (dep + ".gpkg.tar"), info["sha256"])
                with patch.dict(plan["providers"], clear=True), self.assertRaisesRegex(
                        ValueError, "retry plan mismatch"):
                    verify.metadata(plan, root)
                # Test bad capture metadata without changing the live run.
                with tempfile.TemporaryDirectory() as tmp:
                    trial = Path(tmp).resolve()
                    (trial / "records").mkdir()
                    for item in ("status", "effective.json", "records/installed.json"):
                        (trial / item).write_bytes((root / item).read_bytes())
                    (trial / "archives").write_text("wrong.tar.gz\n")
                    with self.assertRaisesRegex(ValueError, "archive mismatch"):
                        verify.metadata(plan, trial)
                    (trial / "archives").write_bytes((root / "archives").read_bytes())
                    file = trial / "records/installed.json"
                    vdb = json.loads(file.read_bytes())
                    compiler = next(p for p in vdb["packages"] if p["cpv"].startswith("sys-devel/gcc-"))
                    compiler["BUILD_TIME"] = "0"
                    file.write_text(json.dumps(vdb))
                    with self.assertRaisesRegex(ValueError, "wrong installed provider"):
                        verify.metadata(plan, trial)


if __name__ == "__main__":
    unittest.main()
