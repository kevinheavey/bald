#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Offline checks for source integrity, driver routing and runtime comparisons."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from script_support import load_script, require_linux_x86_64

corpus = load_script("difftest-compiler-corpus.py")


class CompilerCorpus(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="compiler corpus ")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)

    def test_pinned_programs(self):
        programs = corpus.cases()
        self.assertEqual(len(programs), 28)
        for name, sources in programs.items():
            suite = name.split("/")[0]
            self.assertGreaterEqual(len(sources), 2)
            self.assertLessEqual(set(sources), corpus.manifest(suite).keys())
            if suite == "gcc":
                self.assertEqual(len(sources), 3)
        self.assertIn("-O0", corpus.flags("gcc/eh/new1", Path("new1_x.C")))
        self.assertIn("-mavx", corpus.flags("gcc/abi/pr38736", Path("pr38736_y.C")))
        self.assertNotIn("-mavx", corpus.flags("gcc/abi/pr38736", Path("pr38736_x.C")))

    def test_cache_only_stages_verified_inputs(self):
        cache, src = self.root / "cache", self.root / "src"
        data = b"int main() {}"
        entries = {"a.cpp": hashlib.sha256(data).hexdigest()}
        with patch.object(corpus, "manifest", return_value=entries), \
             patch.object(corpus.subprocess, "check_output", return_value=data) as fetch:
            with self.assertRaisesRegex(SystemExit, "missing offline"):
                corpus.prepare("llvm", cache, src, True)
            fetch.assert_not_called()
            corpus.prepare("llvm", cache, src, False)
            cached = cache / "llvm" / corpus.PINS["llvm"][1] / "a.cpp"
            (cached.parent / "extra.h").touch()
            corpus.prepare("llvm", cache, src, True)
            self.assertFalse((src / "llvm/extra.h").exists())
            cached.write_bytes(b"changed")
            with self.assertRaisesRegex(SystemExit, "SHA-256 mismatch"):
                corpus.prepare("llvm", cache, src, True)
            fetch.assert_called_once()
            self.assertEqual((src / "llvm/a.cpp").read_bytes(), data)

    def executable(self, name, body):
        path = self.root / name
        path.write_text("#!/bin/sh\n" + body + "\n")
        path.chmod(0o755)
        return path

    def test_partial_and_final_links_pin_lld(self):
        require_linux_x86_64(self)
        driver = self.executable("driver", 'exec "${1#-B}ld" "$@"')
        linker = self.executable("fake-ld", "printf '#!/bin/sh\\nexit 0\\n' > app && chmod +x app")
        for bald in (True, False):
            directory = self.root / str(bald)
            with patch.object(corpus, "linker_shim", wraps=corpus.linker_shim) as shim:
                result = corpus.check(directory, driver, linker, [], "partial-gc", b"", None, bald)
                self.assertEqual(shim.call_args.kwargs["driver"], "ld.lld")
            self.assertEqual(result["status"], "PASS")
            partial, final = (json.loads(line)["args"] for line in (directory / "links.jsonl").read_text().splitlines())
            self.assertIn("-r", partial)
            self.assertIn("combined.o", final)

    def test_routing_output_exit_and_stale_relink(self):
        require_linux_x86_64(self)
        driver = self.executable("driver", 'exec "${1#-B}ld" "$@"')
        for tag in ("A", "B"):
            (self.root / f"{tag}.o").write_text(tag)

        def check(name, body, mode="plain", tool=driver):
            linker = self.executable("fake-ld", body)
            return corpus.check(self.root / name, tool, linker, [self.root / "x.o"],
                                mode, b"", None, True)

        with self.assertRaisesRegex(SystemExit, "did not invoke"):
            check("bypass", "exit 0", tool="/bin/true")
        self.assertEqual(check("error", "exit 3")["status"], "LINK_FAIL")
        self.assertEqual(check("partial", "exit 3", "partial-gc")["status"], "PARTIAL_FAIL")
        write = "printf '#!/bin/sh\\n%s\\n' "
        end = " >app && chmod +x app"
        self.assertEqual(check("crash", write + "'exit 1'" + end)["status"], "RUN_FAIL")
        self.assertEqual(check("wrong", write + "'echo wrong'" + end)["status"], "OUTPUT_MISMATCH")
        stale = check("stale", write + "'printf A'" + end, "incremental")
        self.assertEqual(stale, {"status": "OUTPUT_MISMATCH", "step": "B"})
        good = check("fresh", write + '"printf $(cat marker.o)"' + end, "incremental")
        self.assertEqual(good["status"], "PASS")


if __name__ == "__main__":
    unittest.main()
