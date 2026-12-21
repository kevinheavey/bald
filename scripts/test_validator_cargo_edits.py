"""Controls for the Cargo edit driver, independent of the Rust verdicts."""
import copy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from script_support import load_script, require_linux_x86_64, sha256_file

edits = load_script("verify-validator-cargo-edits.py")


class CargoEdits(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.args = SimpleNamespace(package="bald", work=root / "edits", capture=root / "origin",
                                    share_inputs=False, grow_leaf=False, edit_function=None, expect_function_fallback=False,
                                    replay_only=None, output_dir=None, validator=root / "validator")
        self.args.validator.write_bytes(b"frozen test checker")
        self.dep = "libbald_args_gnu_defaults-a.rlib"
        names = ["symbols.o", "bald.b-cgu.0.rcgu.o", "bald.b-cgu.1.rcgu.o", "bald.shim.rcgu.o",
                 self.dep, "libstd-b.rlib", "crtn.o"]
        objects = ["/source/" + name for name in names]
        words = ["-o", "/source/bald", "--no-incremental", "--no-fork", *objects, "-lgcc_s"]
        files = [dict(path=path, sha256=str(i) * 64) for i, path in enumerate(objects)]
        files += [dict(path=path, sha256=None) for path in ["/source/libgcc_s.so", "/early/libgcc_s.so"]]
        self.origin = dict(driver="/driver/ld.bfd", driver_sha256="a" * 64, files=files,
                           record=dict(cwd="/source", argv=words))

    def test_dependency_edits_match_workspace_sources(self):
        for package, (crate, filename, old, new) in edits.EDITS.items():
            with self.subTest(package=package):
                source = (edits.ROOT / "crates" / crate / "src" / filename).read_text()
                self.assertGreater(source.count(old), 0, old)
                self.assertNotEqual(old, new)

    def test_only_the_application_codegen_units_collapse(self):
        output, words, _ = edits.arguments(self.args, self.origin, self.dep)
        first, shim, std = [str(self.args.capture / (str(i) * 64)) for i in [0, 3, 5]]
        self.assertEqual(output, "ld.bfd")
        self.assertEqual(words, ["-o", "ld.bfd", "--incremental", "--stats", "--no-fork", first,
                                 "main.o", shim, self.dep, std, "/source/crtn.o", "-lgcc_s"])
        for flag in ["--other", "-o", "--no-incremental", "@more", "unknown.o"]:
            bad = copy.deepcopy(self.origin)
            bad["record"]["argv"].append(flag)
            with self.assertRaises(ValueError):
                edits.arguments(self.args, bad, self.dep)

    def test_separate_output_directory_only_redirects_the_live_executable(self):
        args = self.args
        old, before, redirects = edits.arguments(args, self.origin, self.dep)
        args.output_dir = args.work.parent / "live"
        output, after, remapped = edits.arguments(args, self.origin, self.dep)
        self.assertEqual(output, str(args.output_dir / old))
        before[before.index("-o") + 1] = output
        self.assertEqual(after, before)
        self.assertEqual(redirects, remapped)
        args.resume = False
        args.output_dir = args.capture / "forbidden"
        with self.assertRaisesRegex(ValueError, "outside"):
            edits.history(args)
        self.assertFalse(args.work.exists())

    def test_relocated_negative_search_and_input_identity(self):
        _, _, redirects = edits.arguments(self.args, self.origin, self.dep)
        saved = copy.deepcopy(self.origin)
        saved["record"]["cwd"] = "/new"
        saved["files"][-2]["path"] = "/new/libgcc_s.so"
        saved["files"].pop(2)
        main = self.args.work / "main.o"
        for row in saved["files"]:
            if row["path"] in redirects:
                row["path"] = str(redirects[row["path"]])
        saved["files"][1]["sha256"] = "b" * 64
        expected = {main: "b" * 64}
        edits.check_observations(self.origin, saved, redirects, expected)
        for field, where in [("sha256", 1), ("sha256", 3), ("path", -1), ("path", -2)]:
            bad = copy.deepcopy(saved)
            bad["files"][where][field] = "wrong"
            with self.assertRaises(ValueError):
                edits.check_observations(self.origin, bad, redirects, expected)

    def test_two_stage_startup_can_precede_a_fast_relink(self):
        startup = "bald:  startup: 1 ms\nbald: bootstrap-pool: 0.1 ms\n"
        for name in ("null-link", "patch-link", "replace-link"):
            label = "noop" if name == "null-link" else "leaf"
            fast = f"bald: {name}: 1 ms\n"
            self.assertEqual(edits.check_route(label, startup + fast, False), (name, None))
            for extra in (fast, startup, "bald: expand: 1 ms\n", "bald: fast relink declined: changed inputs\n"):
                with self.assertRaises(ValueError):
                    edits.check_route(label, startup + extra + fast, False)

    def test_hard_link_fallback_is_distinct_from_a_restart_noop(self):
        startup = "bald:  startup: 12.3 ms"
        full = "bald: fast relink declined: changed inputs\n" + startup
        self.assertEqual(edits.check_route("restart", full, True), ("startup", "changed inputs"))
        self.assertEqual(edits.check_route("restart", "bald: null-link: done", False), ("null-link", None))
        for label, message, share in [("restart", full, False), ("restart", startup, True), ("noop", full, True)]:
            with self.assertRaises(ValueError):
                edits.check_route(label, message, share)
        for route in ["patch-link", "replace-link", "null-link"]:
            with self.assertRaises(ValueError):
                edits.check_route("restart" if route == "null-link" else "leaf", full.replace("startup", route), True)

    def test_reserved_blobs_keep_ctime_across_publishing_and_stale_controls(self):
        require_linux_x86_64(self)
        self.args.share_inputs = True
        self.args.capture.mkdir()
        original = self.args.capture / ("a" * 64)
        original.write_bytes(b"fixed input")
        paths = edits.stable_inputs(self.args, {"a": original, "b": self.args.work / "main.o", "c": None})
        self.assertEqual(paths, [original])
        identity = edits.prelink(self.args, paths)
        previous, current = [self.args.work / stage for stage in ("noop", "leaf")]
        for target in [previous, current]:
            (self.args.work / ".prelinked" / target.name).rename(target)
            self.assertTrue((target / original.name).samefile(original))
        old, mutable = "b" * 64, "c" * 64
        (previous / old).write_bytes(b"old image")
        (previous / "manifest.json").write_text(json.dumps(dict(output_sha256=old)))
        (current / mutable).write_bytes(b"new object")
        rows = [dict(sha256=original.name), dict(sha256=mutable)]
        (current / "manifest.json").write_text(json.dumps(dict(files=rows, output_sha256="d" * 64)))

        def check(name, path, pin, args, *, after):
            self.assertIsNone(after)
            self.assertEqual(sha256_file(path / "manifest.json"), pin)
            self.assertEqual(json.loads((path / "manifest.json").read_bytes())["output_sha256"], old)
            self.assertEqual(edits.input_identity(paths), identity)
            self.assertEqual((path / old).read_bytes(), b"old image")
            self.assertEqual((path / mutable).read_bytes(), b"new object")

        with patch.object(edits.survey, "replay", side_effect=check):
            edits.stale_control(self.args, previous, current)
        self.assertEqual(edits.input_identity(paths), identity)
        self.assertEqual([p.name for p in (self.args.work / ".prelinked/control").iterdir()], [original.name])

    def test_a_helper_edit_requires_the_expected_change_in_live_unwind_records(self):
        def stage(n, status="verified", route="replace-link"):
            return dict(route=route, validation=dict(status=status, diagnostic=f"{n} unwind records, 0 dynamic fields"))

        for direction, n in [("add", 11), ("remove", 9)]:
            edits.check_function_edit(direction, stage(10), stage(n))
            for wrong in [stage(10), stage(n, "unsupported"), stage(n, route="startup"), stage(20 - n)]:
                with self.assertRaises(ValueError):
                    edits.check_function_edit(direction, stage(10), wrong)
        marker = 'env!("CARGO_PKG_VERSION")'
        changed = edits.helper_edit(f"show({marker})")
        self.assertIn("show(edited_version())", changed)
        self.assertIn("#[inline(never)]", changed)
        with self.assertRaises(ValueError):
            edits.helper_edit(changed)

    def test_fallback_requires_independent_route_and_control_evidence(self):
        def stage(n, route, **kwargs):
            return dict(route=route, validation=dict(status="verified", diagnostic=f"{n} unwind records,"), **kwargs)

        before = stage(5, "null-link")
        fallback = stage(6, "startup", fallback="cannot patch", stale=dict(status="contradiction"))
        edits.check_function_edit("add", before, fallback, expect_fallback=True)
        with self.assertRaisesRegex(ValueError, "required replace-link"):
            edits.check_function_edit("add", before, fallback)
        for change in ({"route": "replace-link"}, {"fallback": None}, {"stale": {}},
                       {"stale": {"status": "unsupported"}}, {"validation": before["validation"]}):
            with self.assertRaises(ValueError):
                edits.check_function_edit("add", before, dict(fallback, **change), expect_fallback=True)

    def test_growing_leaf_uses_cold_slots_only_for_replacement(self):
        stages = [dict(stage=name, pin=name) for name in edits.STAGES]
        stages[4]["route"] = "patch-link"
        for route in ["replace-link", "patch-link", "startup"]:
            stages[3]["route"] = route
            expected = (self.args.work / "cold", "cold") if route == "replace-link" else None
            self.assertEqual(edits.baseline(self.args, stages, "leaf", growing=True), expected)
            if route == "replace-link":
                self.assertEqual(edits.baseline(self.args, stages, "dependency", growing=True), expected)

    def test_a_full_rebuild_discards_prior_structural_evidence(self):
        stages = [dict(stage=name, pin=name) for name in edits.STAGES]
        stages[3]["route"] = "replace-link"
        for dependency, restart in [("startup", "null-link"), ("replace-link", "startup")]:
            stages[4]["route"] = dependency
            stages[5]["route"] = restart
            if dependency == "startup":
                self.assertIsNone(edits.baseline(self.args, stages, "dependency", growing=True))
            self.assertIsNone(edits.baseline(self.args, stages, "restart", growing=True))

    def test_after_only_for_replaced_self_dependency_and_its_noop(self):
        stages = [dict(stage=name, pin=name) for name in edits.STAGES]
        stages[3]["route"] = "patch-link"
        for package in ["bald", "bald-lto-build"]:
            self.args.package = package
            for dep in ["replace-link", "patch-link", "startup"]:
                stages[-2]["route"] = dep
                for restart in ["null-link", "startup"]:
                    stages[-1]["route"] = restart
                    for name in edits.STAGES:
                        needed = package == "bald" and dep == "replace-link" and (
                            name == "dependency" or name == "restart" and restart == "null-link"
                        )
                        expected = (self.args.work / "cold", "cold") if needed else None
                        self.assertEqual(edits.baseline(self.args, stages, name), expected)

    def test_a_full_leaf_resets_the_baseline_for_a_replaced_dependency(self):
        stages = [dict(stage=name, pin=name) for name in edits.STAGES]
        stages[3]["route"] = "startup"
        stages[4]["route"] = "replace-link"
        stages[5]["route"] = "null-link"
        for label in ["dependency", "restart"]:
            self.assertEqual(edits.baseline(self.args, stages, label, growing=True), (self.args.work / "leaf", "leaf"))

    def publication(self, label):
        index = edits.STAGES.index(label)
        main = "c" if index >= 3 else "b"
        lib = "e" if index >= 4 else "d"
        files = [dict(path="/source/main.o", sha256=main * 64),
                 dict(path="/source/" + self.dep, sha256=lib * 64), dict(path="/missing", sha256=None)]
        image = str([0, 1, 1, 3, 4, 4][index]) * 64
        return dict(self.origin, files=files, output_sha256=image)

    def prepared(self):
        return dict(archive=self.dep, artifacts={
            "base.o": "b" * 64, "edited.o": "c" * 64,
            "libs/" + self.dep: "d" * 64, "edited/" + self.dep: "e" * 64,
        })

    def test_older_history_has_only_the_archive_name_and_no_decline_text(self):
        report = dict(origin=dict(linker_sha256=self.origin["driver_sha256"]), dependency=self.dep)
        stage = dict(stage="dependency", route="startup")
        old, new = self.publication("leaf"), self.publication("dependency")
        edits.check_publication(report, stage, new, old)
        new["files"][0]["sha256"] = "8" * 64
        with self.assertRaisesRegex(ValueError, "unexpected"):
            edits.check_publication(report, stage, new, old)

    def test_edit_boundaries_and_full_restart(self):
        origin = dict(linker_sha256=self.origin["driver_sha256"], share_inputs=True)
        report = dict(origin=origin, prepared=self.prepared())
        before = self.publication("leaf")
        after = self.publication("dependency")
        edit = dict(stage="dependency", route="replace-link")
        edits.check_publication(report, edit, after, before)
        for index in (0, 1, 2):
            bad = copy.deepcopy(after)
            bad["files"][index]["sha256"] = "9" * 64
            with self.assertRaises(ValueError):
                edits.check_publication(report, edit, bad, before)
        for bad in [dict(after, files=after["files"][::-1]),
                    dict(after, files=after["files"] + after["files"][:1]),
                    dict(after, driver_sha256="7" * 64),
                    dict(after, record=dict(after["record"], argv=["-o", "elsewhere"])),
                    dict(after, output_sha256=before["output_sha256"])]:
            with self.assertRaises(ValueError):
                edits.check_publication(report, edit, bad, before)
        full = dict(stage="restart", route="startup", fallback="inspection limit")
        fresh = dict(after, output_sha256="f" * 64)
        edits.check_publication(report, full, fresh, after)
        with self.assertRaisesRegex(ValueError, "unexpected"):
            edits.check_publication(report, dict(stage="restart", route="null-link"), fresh, after)
        with self.assertRaisesRegex(ValueError, "route"):
            edits.check_publication(report, dict(stage="restart", route="startup"), fresh, after)

    def frozen(self, leaf="replace-link", dependency="replace-link", **origin_fields):
        require_linux_x86_64(self)
        args = self.args
        args.through = "restart"
        args.stale_controls = True
        args.json = args.work.parent / "report.json"
        stages = []
        routes = [None, "startup", "null-link", leaf, dependency, "null-link"]
        for i, label in enumerate(edits.STAGES):
            root = args.capture if not i else args.work / label
            root.mkdir(parents=True)
            data = self.publication(label)
            for row in data["files"]:
                if row["sha256"]:
                    (root / row["sha256"]).write_bytes(b"fixture")
            (root / data["output_sha256"]).write_bytes(bytes([i]))
            manifest = root / "manifest.json"
            manifest.write_text(json.dumps(data))
            stages.append(dict(stage=label, pin=sha256_file(manifest), route=routes[i]))
            if i >= 3 and routes[i] == "startup":
                stages[-1]["fallback"] = "cannot patch"
        args.pin = stages[0]["pin"]
        origin = dict(package=args.package, pin=args.pin, linker_sha256=self.origin["driver_sha256"], **origin_fields)
        path = args.work / "history.json"
        report = dict(origin=origin, stages=stages, prepared=self.prepared())
        path.write_text(json.dumps(report))
        args.replay_only = sha256_file(path)
        return path, report

    def test_frozen_history_uses_trusted_initial_stage_without_relinking(self):
        args = self.args
        path, report = self.frozen()
        stages = report["stages"]
        trusted = args.replay_only
        seen = {}

        def check(name, directory, pin, args, *, after):
            seen[name] = after
            self.assertEqual(sha256_file(directory / "manifest.json"), pin)
            return dict(status="contradiction" if name.endswith("-stale") else "verified", blockers={})

        with patch.object(edits.survey, "replay", side_effect=check), patch.object(edits, "publish") as publish:
            args.replay_only = "0" * 64
            with self.assertRaisesRegex(ValueError, "history pin"):
                edits.history(args)
            args.replay_only = trusted
            cold = args.work / "cold/manifest.json"
            before = cold.read_bytes()
            cold.write_bytes(before + b" ")
            with self.assertRaisesRegex(ValueError, "cold: bad pin"):
                edits.history(args)
            self.assertFalse(seen)
            cold.write_bytes(before)
            # Even fresh, matching pins cannot justify an unrelated change on a no-op.
            restart = args.work / "restart/manifest.json"
            good = restart.read_bytes()
            changed = json.loads(good)
            changed["files"].pop()
            restart.write_text(json.dumps(changed))
            stages[-1]["pin"] = sha256_file(restart)
            path.write_text(json.dumps(report))
            args.replay_only = sha256_file(path)
            with self.assertRaisesRegex(ValueError, "restart: unexpected"):
                edits.history(args)
            self.assertFalse(seen)
            restart.write_bytes(good)
            stages[-1]["pin"] = sha256_file(restart)
            path.write_text(json.dumps(report))
            args.replay_only = trusted
            self.assertEqual(edits.history(args), 0)
            publish.assert_not_called()
        self.assertEqual(sha256_file(path), trusted)
        self.assertEqual(json.loads(args.json.read_text())["history_sha256"], trusted)
        self.assertEqual(json.loads(args.json.read_text())["validator_sha256"], sha256_file(args.validator))
        needed = {name: pair for name, pair in seen.items() if pair is not None}
        after = (args.work / "cold", stages[1]["pin"])
        self.assertEqual(needed, dict.fromkeys(["dependency", "dependency-stale", "restart"], after))

    def test_structural_fallback_rechecks_the_new_baseline_and_both_controls(self):
        args = self.args
        _, report = self.frozen(leaf="startup", share_inputs=True, edit_function="add")
        args.expect_function_fallback = True
        args.stale_controls = False
        leaf = (args.work / "leaf", report["stages"][3]["pin"])

        def validate(label, directory, pin, args, *, after):
            self.assertEqual(after, leaf if label in ("dependency", "restart") else None)
            frames = 11 if label in ("leaf", "dependency", "restart") else 10
            return dict(status="verified", blockers={}, diagnostic=f"{frames} unwind records,")

        with patch.object(edits.survey, "replay", side_effect=validate), patch.object(
                edits, "stale_control", return_value=dict(status="contradiction")) as stale:
            self.assertEqual(edits.history(args), 0)
            self.assertEqual(stale.call_count, 2)
            self.assertIsNone(stale.call_args_list[0].kwargs["after"])
            stale.assert_called_with(args, args.work / "leaf", args.work / "dependency", after=leaf)
            stale.side_effect = [dict(status="contradiction"), dict(status="verified")]
            self.assertEqual(edits.history(args), 1)
            stale.side_effect = lambda *a, **kw: args.validator.write_bytes(b"different checker")
            with self.assertRaisesRegex(ValueError, "validator changed"):
                edits.history(args)

    def test_dependency_fallback_resets_layout_only_for_the_current_publication(self):
        args = self.args
        _, report = self.frozen(dependency="startup", share_inputs=True, edit_function="add")
        cold = (args.work / "cold", report["stages"][1]["pin"])
        seen = {}

        def validate(label, directory, pin, args, *, after):
            seen[label] = after
            status = "contradiction" if label.endswith("-stale") else "verified"
            frames = 11 if label in ("leaf", "dependency", "restart") else 10
            return dict(status=status, blockers={}, diagnostic=f"{frames} unwind records,")

        with patch.object(edits.survey, "replay", side_effect=validate):
            self.assertEqual(edits.history(args), 0)
        self.assertIsNone(seen["dependency"])
        self.assertIsNone(seen["restart"])
        self.assertEqual(seen["dependency-stale"], cold)

    def test_wrong_origin_rejected_before_any_subprocess(self):
        require_linux_x86_64(self)
        self.args.capture.mkdir()
        manifest = self.args.capture / "manifest.json"
        manifest.write_text(json.dumps(self.origin))
        self.args.linker = manifest
        self.args.pin = "0" * 64
        self.args.resume = False
        with patch.object(edits.subprocess, "run") as run:
            with self.assertRaisesRegex(ValueError, "original pin"):
                edits.history(self.args)
            self.args.work = self.args.work.with_name("other")
            self.args.pin = sha256_file(manifest)
            with self.assertRaisesRegex(ValueError, "original Bald"):
                edits.history(self.args)
            run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
