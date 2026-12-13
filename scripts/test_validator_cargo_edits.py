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
                                    share_inputs=False, replay_only=None)
        self.dep = "libbald_args_gnu_defaults-a.rlib"
        names = ["symbols.o", "bald.b-cgu.0.rcgu.o", "bald.b-cgu.1.rcgu.o", "bald.shim.rcgu.o",
                 self.dep, "libstd-b.rlib", "crtn.o"]
        objects = ["/source/" + name for name in names]
        words = ["-o", "/source/bald", "--no-incremental", "--no-fork", *objects, "-lgcc_s"]
        files = [dict(path=path, sha256=str(i) * 64) for i, path in enumerate(objects)]
        files += [dict(path=path, sha256=None) for path in ["/source/libgcc_s.so", "/early/libgcc_s.so"]]
        self.origin = dict(driver="/driver/ld.bfd", driver_sha256="a" * 64, files=files,
                           record=dict(cwd="/source", argv=words))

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

    def test_hard_link_fallback_is_distinct_from_a_restart_noop(self):
        startup = "bald:  startup: 12.3 ms"
        full = "bald: fast relink declined: changed inputs\n" + startup
        self.assertEqual(edits.check_route("restart", full, True), ("startup", "changed inputs"))
        self.assertEqual(edits.check_route("restart", "bald: null-link: done", False), ("null-link", None))
        for label, message, share in [("restart", full, False), ("restart", startup, True), ("noop", full, True)]:
            with self.assertRaises(ValueError):
                edits.check_route(label, message, share)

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

    def test_after_only_for_replaced_self_dependency_and_its_noop(self):
        stages = [dict(stage=name, pin=name) for name in edits.STAGES]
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

    def test_frozen_history_uses_trusted_initial_stage_without_relinking(self):
        require_linux_x86_64(self)
        args = self.args
        args.through = "restart"
        args.stale_controls = True
        args.json = args.work.parent / "report.json"
        stages = []
        routes = [None, "startup", "null-link", "replace-link", "replace-link", "null-link"]
        for i, label in enumerate(edits.STAGES):
            root = args.capture if not i else args.work / label
            root.mkdir(parents=True)
            data = dict(self.origin, files=[], output_sha256=str(i) * 64)
            (root / data["output_sha256"]).write_bytes(bytes([i]))
            manifest = root / "manifest.json"
            manifest.write_text(json.dumps(data))
            stages.append(dict(stage=label, pin=sha256_file(manifest), route=routes[i]))
        args.pin = stages[0]["pin"]
        origin = dict(package=args.package, pin=args.pin, linker_sha256=self.origin["driver_sha256"])
        path = args.work / "history.json"
        path.write_text(json.dumps(dict(origin=origin, stages=stages)))
        trusted = sha256_file(path)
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
            self.assertEqual(edits.history(args), 0)
            publish.assert_not_called()
        self.assertEqual(sha256_file(path), trusted)
        self.assertEqual(json.loads(args.json.read_text())["history_sha256"], trusted)
        needed = {name: pair for name, pair in seen.items() if pair is not None}
        after = (args.work / "cold", stages[1]["pin"])
        self.assertEqual(needed, dict.fromkeys(["dependency", "dependency-stale", "restart"], after))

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
