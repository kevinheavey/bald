"""Offline tests with temporary private inputs and the checked-in LegacyC evidence."""

import contextlib
import io
import json
import os
from pathlib import Path
import tempfile
import unittest

import retry_triage as triage


class RetryTriage(unittest.TestCase):
    def check(self, text, category, code=None):
        result = triage.classify(text.splitlines(), code)
        self.assertEqual(result["category"], category, result)
        return result

    def test_legacy_c_evidence(self):
        path = Path(__file__).parent / "retries/LegacyC/results.json"
        rows = json.loads(path.read_text())
        self.assertTrue(rows)
        for cpv, row in rows.items():
            with self.subTest(cpv=cpv):
                self.check(row["error"] + "\nmake: *** [all] Error 2", "possible_c23")

    def test_other_diagnostics(self):
        self.check("main.cpp:8: error: too many arguments to function f", "build_failure")
        self.check("x.c:5: error: invalid use of incomplete typedef ‘WINDOW’", "build_failure")
        self.check("cc -std=c23 test.c\nld: undefined reference to main", "build_failure")
        self.check("", "unknown", 1)

    def test_providers(self):
        for line, hint in [
            ("x.c:2: fatal error: X11/Xlib.h: No such file or directory", "x11-libs/libX11"),
            ("ld.bfd: cannot find -lgmp: No such file or directory", "dev-libs/gmp"),
            ("./configure: line 99: msgfmt: command not found", "sys-devel/gettext"),
            ("configure: error: Package requirements (zlib >= 1.0) were not met:", "sys-libs/zlib"),
            ("CMake Error: Could NOT find ZLIB (missing: ZLIB_LIBRARY)", "sys-libs/zlib"),
            ("meson.build:4:2: ERROR: Dependency \"x11\" not found", "x11-libs/libX11"),
            ("ModuleNotFoundError: No module named 'internal'", None),
        ]:
            with self.subTest(line=line):
                result = self.check(line, "missing_dependency")
                self.assertEqual(result["provider_hint"], hint)

    def test_probes(self):
        log = ("checking for optional... no\n"
               "configure:392: gcc conftest.c\nld: cannot find -loptional\n"
               "conftest.c:4: error: conflicting types for f\n"
               "CMakeFiles/CMakeTmp/a.c: fatal error: zlib.h: No such file\n")
        self.check(log, "probe_only")
        self.check(log, "unknown", 1)
        self.check(log + "configure:404: error: C compiler cannot create executables", "configure_failure")
        result = self.check(log + ">>> Compiling source\na.c:2: error: too many arguments to function f",
                            "possible_c23")
        self.assertEqual(result["line"], 7)

    def test_probe_boundary(self):
        log = "gcc conftest.c\nld: cannot find -lz\ncollect2: error: ld returned 1 exit status"
        self.check(log, "probe_only")
        self.check("collect2: error: ld returned 1 exit status", "build_failure")
        prefix = "checking for optional... no\n"
        self.check(prefix + "foo.c:2: fatal error: zlib.h: No such file", "missing_dependency")
        self.check(prefix + "foo.c:1: error: conflicting types for f", "possible_c23")

    def test_optional_module(self):
        log = "checking for optional...\nNo package 'zlib' found\n"
        self.check(log + ">>> Source configured.\n", "probe_only")
        self.check(log + "configure: error: libraries unavailable", "missing_dependency")
        self.check(log + ">>> Compiling source\nx.c: error: syntax", "build_failure")

    def test_stages(self):
        self.check(" * ERROR: cat/pkg-1 failed (configure phase):", "configure_failure")
        self.check("configure: error: broken compiler\ncapture.sh failed", "configure_failure")
        self.check(">>> Source compiled.\ncollect.py: failed to read records", "capture_failure")
        self.check('  File "/seed/collect.py", line 3\nValueError: bad record', "capture_failure")
        self.check("PermissionError: /corpus/records/links", "capture_failure")
        self.check("capture failed", "capture_failure")
        self.check("configure.sh failed", "configure_failure")
        self.check("capture.sh exited with status 1", "capture_failure")

    def test_timeouts(self):
        self.check(">>> Configuring source\nsubprocess.TimeoutExpired: command", "timeout")
        self.check("timeout: sending signal TERM to command", "timeout")
        self.check("build timed out", "timeout")
        self.check("checking for timeout... no", "probe_only")
        self.check("configure: error: interrupted", "timeout", 124)
        self.check("killed", "unknown", 137)
        self.check("exit code 124", "success", 0)

    def test_private_cli(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            marker = root / "executed"
            log = root / "private; echo bad"
            log.write_bytes(f"$(touch {marker})\n".encode() +
                            b"\xff\x1b[31mfatal error:\x1b[0m secret.h: No such file\n")
            output = io.StringIO()
            with contextlib.redirect_stdout(output):
                triage.main([str(log), str(log)])
            self.assertFalse(marker.exists())
            for word in ("private", tmp, "secret", "touch"):
                self.assertNotIn(word, output.getvalue())
            rows = json.loads(output.getvalue())["results"]
            self.assertEqual([row["input"] for row in rows], [1, 2])
            self.assertEqual(rows[0]["line"], 2)
            self.assertEqual(triage.read_log(log, None, True)["dependency"], "secret.h")

    def test_reject_invalid_input(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "private"
            os.mkfifo(path)
            link = path.with_suffix(".link")
            link.symlink_to(__file__)
            for args in [[path], [link], [path.parent], [path.with_suffix(".missing")],
                         ["--exit-code", "1", path, path]]:
                err = io.StringIO()
                with contextlib.redirect_stderr(err), self.assertRaises(SystemExit):
                    triage.main(list(map(str, args)))
                self.assertNotIn(tmp, err.getvalue())


if __name__ == "__main__":
    unittest.main()
