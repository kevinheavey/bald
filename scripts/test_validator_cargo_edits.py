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
        self.args = SimpleNamespace(package="bald", work=root / "edits", capture=root / "origin", share_inputs=False)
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
