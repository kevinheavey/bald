"""Tests for the native link inventory of a fresh Cargo build."""
import json
import tempfile
from types import SimpleNamespace
from unittest.mock import patch
import unittest
from pathlib import Path

from script_support import load_script, save_json, sha256_file

build = load_script("verify-validator-cargo-build.py")
graph = load_script("verify-validator-cargo-graph.py")
ripgrep = load_script("verify-validator-ripgrep.py")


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

    def test_failed_auxiliary_checker_preserves_native_link_evidence(self):
        links = self.root / "links"
        driver = self.root / "ld.bfd"
        driver.write_bytes(b"driver")
        args = SimpleNamespace(package="bald-elf", validator=driver, linker=driver, json=self.root / "report.json")
        for n, (target, artifact) in enumerate(build.artifacts(self.rows).items()):
            path = links / str(n)
            manifest = path / "image" / "manifest.json"
            save_json(manifest, dict(driver=str(driver), driver_sha256=sha256_file(driver),
                                     record=dict(argv=["-o", str(target)]), output_sha256=artifact["sha256"]))
            (path / "pin").write_text(sha256_file(manifest))
        with patch.object(build, "build", return_value=(driver, links, self.rows)), \
                patch.object(build.capture.survey, "replay", side_effect=lambda *_: dict(status="verified", blockers={})), \
                patch.object(build.capture, "rust_main_controls", autospec=True, return_value=["rejected"]), \
                patch.object(build, "proc_macro_controls", autospec=True, side_effect=ValueError("stale metadata accepted")):
            self.assertEqual(build.verify(args), 1)
        report = json.loads(args.json.read_bytes())
        self.assertEqual((report["status"], report["verified_links"], report["planned_links"]), ("blocked", 2, 3))
        self.assertEqual(len(report["links"]), 3)
        failure = report["first_failure"]
        self.assertEqual((failure["checker"], failure["target"], failure["reason"]),
                         ("proc_macro_controls", "proc-macro", "stale metadata accepted"))
        self.assertEqual(failure["pin"], (links / "2" / "pin").read_text())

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

    def test_native_search_replays_only_the_captured_archive(self):
        target = self.root / "target"
        search = target / "debug/build/native-pair/key/out"
        archive = str(search / "libanswer.a")
        absent = str(target / "raw-dylibs/libanswer.a")
        manifest = dict(record=dict(argv=["--no-incremental", "-L" + str(Path(absent).parent), "-L" + str(search),
                                          "-lanswer", "-o", "app"]),
                        files=[dict(path=absent, sha256=None), dict(path=archive, sha256=None)])
        for data, changes in [(b"first", []), (b"second", ["libanswer.a"]), (b"second", [])]:
            src = self.root / "archive"
            src.write_bytes(data)
            digest = sha256_file(src)
            src.replace(self.root / digest)
            manifest["files"][1]["sha256"] = digest
            words, paths, changed = graph.materialize(self.root, manifest, self.root, self.root / "app", target)
            self.assertEqual(changes, changed)
            self.assertEqual(paths[archive].read_bytes(), data)
            self.assertFalse(paths[absent].exists())
            self.assertEqual(words[1:3], ["-L" + str(paths[key].parent) for key in (absent, archive)])
        manifest["files"][0]["sha256"] = digest
        with self.assertRaisesRegex(ValueError, "unexpected library search"):
            graph.materialize(self.root, manifest, self.root, self.root / "app", target)

    def test_preserve_first_replacement_decision(self):
        patch = "bald: fast relink declined: proof: changed inputs are not safely patchable\n"
        specific = "bald: incremental re-place not tried: InspectionBytePolicy\n"
        later = "bald: incremental re-place declined: changed export\n"
        self.assertIsNone(graph.edits.replacement_reason(patch))
        self.assertEqual(graph.edits.replacement_reason(specific + patch + later),
                         dict(outcome="not tried", reason="InspectionBytePolicy"))
        self.assertEqual(graph.edits.replacement_reason(later), dict(outcome="declined", reason="changed export"))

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
    def test_workspace_edit_sites_are_present_and_unique(self):
        for label in ("leaf", "dependency"):
            file, original, replacement = graph.CHANGES[label]
            source = (graph.ROOT / file).read_text()
            self.assertEqual(source.count(original), 1, file)
            self.assertNotIn(replacement, source, file)

    def test_leaf_edit_preserves_format_string_byte_length(self):
        _, original, replacement = graph.CHANGES["leaf"]
        self.assertEqual(len(original.encode()), len(replacement.encode()))

    def programs(self, rebuilt):
        programs = {}
        for kind, names in [("bin", graph.BINS), ("example", {graph.SNAPSHOT}),
                            ("custom-build", {"build-script"}), ("proc-macro", graph.MACROS)]:
            for name in names:
                path = Path(f"lib{name}-1234.so" if kind == "proc-macro" else name)
                programs[path] = dict(kind=kind, target=name, fresh=name not in rebuilt)
        return programs

    def test_macro_edit_and_restore_must_rebuild_only_the_derive_and_its_consumers(self):
        wanted = {"serde_derive", "bald-bench", "bald-validate", "link_snapshot"}
        libs = graph.LIBRARIES | {"serde", "bald_bench_support"}
        programs = self.programs(wanted)
        for label in ("macro", "restore"):
            active = graph.check_stage(label, programs, libs)
            self.assertEqual({r["target"] for r in active.values()}, wanted)
            for path, row in programs.items():
                with self.subTest(stage=label, file=path), self.assertRaises(ValueError):
                    graph.check_stage(label, {**programs, path: dict(row, fresh=not row["fresh"])}, libs)
            for lib in libs:
                with self.subTest(stage=label, lib=lib), self.assertRaises(ValueError):
                    graph.check_stage(label, programs, libs - {lib})

    def test_shared_edit_rebuilds_only_the_two_consumers_and_their_affected_libraries(self):
        programs = self.programs(graph.CONSUMERS)
        active = graph.check_stage("dependency", programs, graph.LIBRARIES)
        self.assertEqual({p.name for p in active}, graph.CONSUMERS)
        with self.assertRaises(ValueError):
            graph.check_stage("dependency", programs, {"bald_validate_capture"})
        for path, row in programs.items():
            with self.subTest(file=path), self.assertRaises(ValueError):
                graph.check_stage("dependency", {**programs, path: dict(row, fresh=not row["fresh"])},
                                  graph.LIBRARIES)
        del programs[Path("libserde_derive-1234.so")]
        with self.assertRaisesRegex(ValueError, "incomplete graph"):
            graph.check_stage("dependency", programs, graph.LIBRARIES)

    def test_shared_archive_path_and_digest_must_both_match_cargo(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            archive = root / "libbald_validate_capture-1234.rlib"
            manifest = root / "manifest.json"
            serde = root / "libserde-5678.rlib"
            save_json(manifest, {"files": [{"path": str(archive), "sha256": "a" * 64},
                                           {"path": str(serde), "sha256": "c" * 64}]})
            history = {"cold": (root, sha256_file(manifest))}
            lib = "bald_validate_capture"
            libraries = {archive: (lib, "a" * 64), serde: ("serde", "c" * 64)}
            graph.check_archives(history, libraries, graph.SNAPSHOT)
            for bad in [{archive: (lib, "b" * 64)}, {root / "other.rlib": (lib, "a" * 64)}]:
                with self.assertRaisesRegex(ValueError, "wrong Cargo archive"):
                    graph.check_archives(history, {**bad, serde: libraries[serde]}, graph.SNAPSHOT)
            with self.assertRaisesRegex(ValueError, "wrong affected dependencies"):
                graph.check_archives(history, libraries, graph.BENCH)

    def test_rustc_script_moves_without_losing_the_original_observation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target = root / "target"
            dest = root / "list"
            for stage, text in enumerate(["original", "original", "other"]):
                path = str(target / f"rustc{stage}" / "list")
                blob = root / str(stage)
                blob.write_text(text)
                digest = sha256_file(blob)
                blob.replace(root / digest)
                argv = ["--version-script=" + path, "--no-incremental", "-o", "original.so"]
                capture = dict(record=dict(argv=argv), files=[dict(path=path, sha256=digest)])
                words, redirects, changed = graph.materialize(root, capture, root, root / "app.so", target)
                self.assertEqual(redirects, {path: dest})
                self.assertEqual(words[0], "--version-script=" + str(dest))
                self.assertEqual(sha256_file(dest), digest)
                self.assertEqual(changed, ["list"] if stage == 2 else [])
            with self.assertRaisesRegex(ValueError, "unexpected export script"):
                graph.materialize(root, capture, root, root / "app.so", root / "elsewhere")

    def test_macro_edits_change_only_one_codegen_unit_and_metadata(self):
        code = "serde_derive-1234.serde_derive.hash-cgu.13.rcgu.o"
        for label in graph.MACRO_EDITS:
            graph.check_delta(graph.DERIVE, label, [code, "rmeta.o"])
            for wrong in ([code], ["rmeta.o"], [code, "rmeta.o", "list"], ["rmeta.o", "other-cgu.1.rcgu.o"]):
                with self.subTest(stage=label, inputs=wrong), self.assertRaises(ValueError):
                    graph.check_delta(graph.DERIVE, label, wrong)

    def test_macro_deltas_require_direct_and_transitive_expansions(self):
        for name, libs in [(graph.SNAPSHOT, {"bald_validate_capture"}), (graph.VALIDATOR, graph.LIBRARIES),
                           (graph.BENCH, {"bald_bench_support"})]:
            inputs = [f"lib{lib}-1234.rlib" for lib in libs | {"serde"}]
            if name == graph.BENCH:
                inputs.append("bald_bench.bald_bench.hash-cgu.03.rcgu.o")
            for label in ("macro", "restore"):
                graph.check_delta(name, label, inputs)
                for item in inputs:
                    with self.subTest(stage=label, item=item), self.assertRaises(ValueError):
                        graph.check_delta(name, label, [p for p in inputs if p != item])
                with self.assertRaises(ValueError):
                    graph.check_delta(name, label, [*inputs, "unrelated.o"])

    def test_stale_object_must_be_the_unique_changed_codegen_unit_at_a_stable_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            def capture(label, files):
                directory = Path(tmp) / label
                directory.mkdir()
                manifest = directory / "manifest.json"
                save_json(manifest, {"files": [dict(path=p, sha256=d) for p, d in files.items()]})
                return directory, sha256_file(manifest)

            a, b = "derive-cgu.0.rcgu.o", "derive-cgu.1.rcgu.o"
            old = capture("old", {a: "1", b: "2", "tmp/rmeta.o": "3"})
            new = capture("new", {a: "4", b: "2", "other/rmeta.o": "5"})
            self.assertEqual(graph.changed_object(old, new), Path(a))
            for i, files in enumerate([{a: "1", b: "2"}, {a: "4", b: "5"}, {a: "4"}, {"x/" + a: "4", b: "2"}]):
                with self.subTest(files=files), self.assertRaises(ValueError):
                    graph.changed_object(old, capture(str(i), files))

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


class Ripgrep(unittest.TestCase):
    def test_incremental_codegen_is_explicit_in_ci(self):
        for release, patch_build, expected in [(False, False, "1"), (True, False, "0"), (True, True, "1")]:
            with self.subTest(release=release, patch=patch_build), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                args = SimpleNamespace(work=root, ripgrep_crate=None, release=release, release_patch=patch_build)
                cli = root / "registry" / "grep-cli"
                cli.mkdir(parents=True)
                metadata = dict(packages=[dict(name="grep-cli", manifest_path=str(cli / "Cargo.toml"))])
                env = dict(CI="true", CARGO_INCREMENTAL="0", CARGO_PROFILE_DEV_DEBUG="0")
                with patch.object(ripgrep.cargo.capture, "ripgrep_manifest", return_value=(root / "Cargo.toml", "")), \
                        patch.object(ripgrep.cargo, "setup", return_value=(None, env)), \
                        patch.object(ripgrep.subprocess, "check_output", return_value=json.dumps(metadata)):
                    _, _, actual, _ = ripgrep.prepare(args)
                self.assertEqual(actual["CARGO_INCREMENTAL"], expected)
                self.assertNotIn("CARGO_PROFILE_DEV_DEBUG", actual)

    def test_original_release_fallback_does_not_count_as_a_patch(self):
        reason = "InspectionBytePolicy { bytes: 4372200, limit: 1048576 }"
        rows = []
        for stage in ripgrep.stage_names(True)[2:-1]:
            changed = ["rg.unit.rcgu.o"]
            if stage.endswith("dependency"):
                changed += ["libgrep_cli-ab.rlib", "libgrep-cd.rlib"]
            rows.append(dict(stage=stage, changed=changed, route="startup",
                             replacement=dict(outcome="not tried", reason=reason)))
        routes = ripgrep.edit_routes(rows, True, False)
        self.assertFalse(routes["patch-link"] or routes["replace-link"])
        self.assertEqual(routes["fallback"], dict.fromkeys(ripgrep.stage_names(True)[2:-1], reason))
        with self.assertRaisesRegex(ValueError, "incomplete ripgrep"):
            ripgrep.edit_routes([rows[0], *rows], True, False)
        rows[0]["route"] = "null-link"
        with self.assertRaises(ValueError):
            ripgrep.edit_routes(rows, True, False)

    def test_ripgrep_binary_must_come_from_its_own_package(self):
        file = Path("/target/debug/rg")
        programs = {file: dict(kind="bin", target="rg")}
        actual = file.parent / "build/ripgrep/abc/out/rg"
        self.assertEqual(build.artifact_key(programs, actual, "ripgrep"), file)
        for path in ["build/rg/abc/out/rg", "build/ripgrep/abc/out/ripgrep", "build/grep/abc/out/rg"]:
            with self.subTest(path=path), self.assertRaises(ValueError):
                build.artifact_key(programs, file.parent / path, "ripgrep")

    def test_dev_cgu_names_preserve_identity_across_compiler_sessions(self):
        unit = "rg.00sah9zs2bgw8eslnzy95uyjq"
        old = unit + ".1ffrgf2.rcgu.o"
        new = unit + ".0obt0r2.rcgu.o"
        self.assertEqual(ripgrep.stable_name(old), unit + ".rcgu.o")
        self.assertEqual(ripgrep.stable_name(old), ripgrep.stable_name(new))
        for other in ["libgrep_cli-123.rlib", "rg.rg.568126494f2f040e-cgu.02.rcgu.o", "other." + old]:
            self.assertEqual(ripgrep.stable_name(other), other)
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "digest").write_bytes(b"input")
            paths = [str(root / "target" / name) for name in (old, new)]
            manifest = dict(record=dict(argv=["--no-incremental", *paths, "-o", "rg"]),
                            files=[dict(path=p, sha256="digest") for p in paths])
            with self.assertRaisesRegex(ValueError, "ambiguous object"):
                graph.materialize(root, manifest, root, root / "rg", root / "target", stable_name=ripgrep.stable_name)

    def test_restore_must_recover_each_cargo_image_in_order(self):
        labels = ["cold", "noop", "leaf", "dependency", "restore-dependency", "restore-leaf", "restart"]
        stages = [dict(stage=k, output_sha256=v) for k, v in zip(labels, "aabcbaa", strict=True)]
        ripgrep.check_restored(stages)
        for i in (4, 5):
            with self.assertRaises(ValueError):
                ripgrep.check_restored([*stages[:i], dict(stages[i], output_sha256="x"), *stages[i + 1:]])
        with self.assertRaises(ValueError):
            ripgrep.check_restored(stages[:-1])

    def test_release_revision_requires_a_change_and_exact_restore(self):
        stages = [dict(stage=k, output_sha256=v)
                  for k, v in zip(ripgrep.stage_names(True), "aaxacdcaa", strict=True)]
        ripgrep.check_restored(stages, True)
        for i, wrong in [(2, "a"), (3, "x")]:
            with self.assertRaisesRegex(ValueError, "revision reversal"):
                ripgrep.check_restored([*stages[:i], dict(stages[i], output_sha256=wrong), *stages[i + 1:]], True)

    def test_optimized_patch_requires_a_real_edit_in_both_directions(self):
        stages = [dict(stage=label, output_sha256=digest)
                  for label, digest in zip(ripgrep.stage_names(True, True), "aabaa", strict=True)]
        ripgrep.check_restored(stages, True, True)
        for i in (2, 3):
            label = stages[i]["stage"]
            with self.assertRaisesRegex(ValueError, "wrong stats reversal"):
                ripgrep.check_restored([*stages[:i], dict(stages[i], output_sha256="a" if i == 2 else "b"),
                                        *stages[i + 1:]], True, True)
            row = dict(stage=label, changed=["rg.abc.rcgu.o"], route="patch-link")
            ripgrep.check_delta(row, True)
            for bad in [dict(route="startup"), dict(changed=[]), dict(changed=["libgrep.rlib"])]:
                with self.subTest(label=label, bad=bad), self.assertRaises(ValueError):
                    ripgrep.check_delta(dict(row, **bad), True)

    def test_dependency_edits_need_both_archives_and_a_real_dev_relink(self):
        libs = ["libgrep_cli-123.rlib", "libgrep-456.rlib"]
        obj = "rg.abc.rcgu.o"
        for stage in ("dependency", "restore-dependency"):
            row = dict(stage=stage, changed=libs, route="replace-link", fallback=None)
            ripgrep.check_delta(row, False)
            for bad in [libs[:1], libs[1:], libs + [obj], [*libs, "other.o"]]:
                with self.subTest(stage=stage, changed=bad), self.assertRaises(ValueError):
                    ripgrep.check_delta(dict(row, changed=bad), False)
            full = dict(row, route="startup", fallback="changed inputs")
            with self.assertRaises(ValueError):
                ripgrep.check_delta(full, False)
            detail = dict(outcome="not tried", reason="InspectionBytePolicy { bytes: 1001, limit: 1000 }")
            ripgrep.check_delta(dict(full, changed=libs + [obj], replacement=detail), True)
            for reason in ("cache missing", "InspectionBytePolicy { bytes: 1000, limit: 1000 }"):
                with self.assertRaisesRegex(ValueError, "unexpected release fallback"):
                    ripgrep.check_delta(dict(full, replacement=dict(detail, reason=reason)), True)
        for stage in ("leaf", "restore-leaf"):
            row = dict(stage=stage, changed=[obj], route="patch-link", fallback=None)
            ripgrep.check_delta(row, False)
            with self.assertRaises(ValueError):
                ripgrep.check_delta(dict(row, changed=[]), True)
            with self.assertRaises(ValueError):
                ripgrep.check_delta(dict(row, changed=libs + [obj]), True)


if __name__ == "__main__":
    unittest.main()
