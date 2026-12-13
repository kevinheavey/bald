"""Tests for the native link inventory of a fresh Cargo build."""
import tempfile
import unittest
from pathlib import Path

from script_support import load_script, save_json, sha256_file

build = load_script("verify-validator-cargo-build.py")
graph = load_script("verify-validator-cargo-graph.py")


class NativeLinks(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.rows = []
        for kind in ["bin", "custom-build", "proc-macro"]:
            path = self.root / kind
            path.write_text(kind)
            self.rows.append(dict(reason="compiler-artifact", target=dict(kind=[kind], name=kind), package_id=kind,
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

    def test_cached_outputs_need_the_original_path_identity_and_digest(self):
        first = build.native_artifacts(self.rows)
        cached = [dict(row, fresh=True) for row in self.rows]
        self.assertTrue(all(r["fresh"] for r in build.native_artifacts(cached, first).values()))
        for wrong in [cached[:-1], [*cached[:-1], dict(cached[-1], package_id="unrelated")]]:
            with self.assertRaises(ValueError):
                build.native_artifacts(wrong, first)
        (self.root / "proc-macro").write_text("other library")
        with self.assertRaisesRegex(ValueError, "cached artifact changed"):
            build.native_artifacts(cached, first)

    def test_example_path_translation_is_scoped_to_the_graph_and_owning_package(self):
        file = self.root / "examples/link_snapshot"
        programs = {file: dict(kind="example")}
        output = self.root / "build/bald-validate-capture/1234/out/link_snapshot"
        self.assertEqual(build.artifact_key(programs, output, None), file)
        with self.assertRaises(ValueError):
            build.artifact_key(programs, output, "bald-validate")
        with self.assertRaises(ValueError):
            build.artifact_key(programs, self.root / "build/other/1234/out/link_snapshot", None)

    def test_missing_duplicate_cached_or_mismatched_output(self):
        for rows in [self.rows[:1], self.rows[::2], self.rows + [self.rows[1]], self.rows + [self.rows[2]],
                     [dict(self.rows[0], fresh=True), *self.rows[1:]],
                     [dict(self.rows[0], executable=str(self.root / "custom-build")), *self.rows[1:]]]:
            with self.assertRaises(ValueError):
                build.artifacts(rows)


class CargoGraph(unittest.TestCase):
    def test_shared_edit_rebuilds_only_the_two_consumers_and_their_affected_libraries(self):
        programs = {}
        for kind, names in [("bin", graph.BINS), ("example", {graph.SNAPSHOT}),
                            ("custom-build", {"build-script"}), ("proc-macro", graph.MACROS)]:
            for name in names:
                programs[Path(name)] = dict(kind=kind, target=name, fresh=name not in graph.CONSUMERS)
        active = graph.check_stage("dependency", programs, graph.LIBRARIES)
        self.assertEqual({p.name for p in active}, graph.CONSUMERS)
        with self.assertRaises(ValueError):
            graph.check_stage("dependency", programs, {"bald_validate_capture"})
        for path, row in programs.items():
            with self.subTest(file=path), self.assertRaises(ValueError):
                graph.check_stage("dependency", {**programs, path: dict(row, fresh=not row["fresh"])},
                                  graph.LIBRARIES)
        del programs[Path("serde_derive")]
        with self.assertRaisesRegex(ValueError, "incomplete graph"):
            graph.check_stage("dependency", programs, graph.LIBRARIES)

    def test_shared_archive_path_and_digest_must_both_match_cargo(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            archive = root / "libbald_validate_capture-1234.rlib"
            manifest = root / "manifest.json"
            save_json(manifest, {"files": [{"path": str(archive), "sha256": "a" * 64}]})
            history = {"cold": (root, sha256_file(manifest))}
            lib = "bald_validate_capture"
            graph.check_archives(history, {archive: (lib, "a" * 64)}, graph.SNAPSHOT)
            for bad in [{archive: (lib, "b" * 64)}, {root / "other.rlib": (lib, "a" * 64)}]:
                with self.assertRaisesRegex(ValueError, "wrong Cargo archive"):
                    graph.check_archives(history, bad, graph.SNAPSHOT)

    def test_exact_native_input_changes_are_required(self):
        shared = "libbald_validate_capture-1234.rlib"
        app = "bald_validate.hash-cgu.0.rcgu.o"
        graph.check_delta(graph.SNAPSHOT, "dependency", [shared])
        graph.check_delta(graph.VALIDATOR, "leaf", [app])
        for name, label, changed in [(graph.SNAPSHOT, "dependency", []),
                                     (graph.SNAPSHOT, "dependency", [shared, app]),
                                     (graph.VALIDATOR, "dependency", [shared]),
                                     (graph.VALIDATOR, "leaf", [shared]),
                                     (graph.VALIDATOR, "restart", [app])]:
            with self.subTest(stage=label), self.assertRaises(ValueError):
                graph.check_delta(name, label, changed)


if __name__ == "__main__":
    unittest.main()
