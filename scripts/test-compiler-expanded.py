#!/usr/bin/env -S uv run --managed-python --python 3.13 --script
"""Offline regression tests for the expanded compiler differential runner."""

import json
from pathlib import Path
from types import SimpleNamespace
import tempfile
import unittest
from unittest.mock import patch

import compiler_gcc as gcc
import compiler_llvm as llvm
import compiler_sources as sources
from script_support import load_script, require_linux_x86_64

corpus = load_script("compiler-corpus.py")


class ExpandedTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="compiler suite ")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.args = SimpleNamespace(timeout=5, jobs=2, mode="plain", keep_passes=True)

    def write(self, name, text=""):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def test_discovery_groups_translation_units_and_ignores_helpers(self):
        for name in ("f.c", "f-lib.c", "lib/main.c", "lib/helper.c"):
            self.write("gcc.c-torture/execute/builtins/" + name)
        self.write("gcc.dg/t.c", '/* { dg-do run } { dg-additional-sources "part.c" } */')
        self.write("gcc.dg/part.c")
        self.write("gcc.dg/none.c", "/* { dg-do compile } */")
        self.write("g++.dg/link.C", "// { dg-do link { target c++20 } }")
        for part in ("main", "x", "y"):
            self.write(f"g++.dg/compat/abi/f_{part}.C")
        for i in (0, 1, 10, 2):
            self.write(f"gcc.dg/lto/foo_{i}.c",
                       "/* { dg-lto-do assemble } { dg-lto-options {{-O1 -flto} {-O2}} } */")
        cases = {p.files[0].name: p for p in gcc.discover(self.root, gcc.SUITES)}
        self.assertEqual(set(cases), {"f.c", "t.c", "link.C", "f_main.C", "foo_0.c"})
        self.assertEqual(len(cases["f.c"].files), 3)
        self.assertEqual(len(cases["f_main.C"].files), 3)
        self.assertEqual(cases["t.c"].files[1].name, "part.c")
        self.assertFalse(cases["link.C"].execute)
        self.assertIn("-std=gnu++20", cases["link.C"].flags)
        lto = cases["foo_0.c"]
        self.assertEqual(lto.files[-1].name, "foo_10.c")
        self.assertIn("-r", lto.flags)
        self.assertIn("-O1", lto.flags)
        self.assertNotIn("-O2", lto.flags)

    def test_checked_in_catalog(self):
        header, *cases = map(json.loads, corpus.CATALOG.read_text().splitlines())
        self.assertEqual(header["sources"], json.loads(corpus.MANIFEST.read_text())["key"])
        self.assertEqual(header["c"], gcc.defaults(Path("main.c")))
        self.assertEqual(header["other"], gcc.defaults(Path("main.C")))
        names = [case["name"] for case in cases]
        self.assertEqual(names, sorted(set(names)))
        self.assertEqual(len(cases), 10325)
        self.assertEqual(sum("ignore" not in case for case in cases), 9622)
        for case in cases:
            self.assertEqual(case["action"] == "lit", case["suite"] == "llvm")
            if "args" in case:
                self.assertEqual(len(case["args"]), 1 + len(case.get("extra", [])), case["name"])

    def test_pinned_gcc_variants(self):
        _, *cases = map(json.loads, corpus.CATALOG.read_text().splitlines())
        cases = {row["name"]: row for row in cases}
        overrides = json.loads((corpus.FIXTURES / "gcc-options.json").read_text())
        for flag, names in overrides.items():
            self.assertEqual(names, sorted(set(names)))
            for name in names:
                with self.subTest(name=name):
                    case = cases[name]
                    if flag.startswith("-Wl,"):
                        self.assertIn(flag, case["link"])
                    else:
                        for unit in case["args"]:
                            self.assertIn(flag, unit)

    def test_gcc_driver_options(self):
        self.write("g++.dg/coroutines/test.C", "// { dg-do run }")
        self.write("g++.dg/coroutines/new.C", '// { dg-do run } { dg-options "-std=c++23" }')
        self.write("g++.dg/old.C", "// { dg-do run { target { c++11 && c++14_down } } }")
        self.write("g++.dg/fp.C", "// { dg-do run { target { c++23 && float16_runtime } } }")
        self.write("g++.dg/abi/both.C", '// { dg-do run } { dg-options "-x c" } { dg-additional-sources "part.c" }')
        self.write("g++.dg/abi/part.c")
        self.write("gcc.dg/atomic/test.c", "/* { dg-do link } */")
        self.write("gcc.dg/plain.c", '/* { dg-do run } { dg-options "-fdump-tree-crc-details -O3" } */')
        rows = {r["name"]: r for r in corpus.catalog(self.root, [], {})[1:]}
        self.assertEqual(rows["g++.dg/coroutines/test.C"]["args"], [["-std=gnu++20"]])
        self.assertEqual(rows["g++.dg/coroutines/new.C"]["args"], [["-std=c++23"]])
        self.assertEqual(rows["g++.dg/old.C"]["args"], [["-std=gnu++14"]])
        self.assertEqual(rows["g++.dg/fp.C"]["args"], [["-std=gnu++23"]])
        self.assertEqual(rows["g++.dg/abi/both.C"]["args"], [[], ["-x", "c"]])
        self.assertEqual(rows["gcc.dg/atomic/test.c"]["link"], ["-latomic"])
        self.assertEqual(rows["gcc.dg/plain.c"]["args"], [["-O3"]])
        self.assertNotIn("link", rows["gcc.dg/plain.c"])

    def test_generated_recipes_and_exclusions(self):
        self.write("gcc.dg/lto/foo_0.c", "/* { dg-lto-do assemble } */")
        self.write("gcc.dg/lto/foo_1.c", '/* { dg-options "-O1" } */')
        self.write("gcc.dg/link.c", '/* { dg-do link } { dg-additional-sources "extra.c" } */')
        self.write("gcc.dg/extra.c")
        rows = corpus.catalog(self.root, ["SingleSource/test"], {"gcc.dg/link.c": "reference LINK_FAIL"})
        cases = {row["name"]: row for row in rows[1:]}
        lto = cases["gcc.dg/lto/foo_0.c"]
        self.assertTrue(lto["gnu"])
        self.assertIn("-O1", lto["args"][1])
        self.assertNotIn("-O1", lto["args"][0])
        self.assertEqual(lto["link"], ["-no-pie"])
        self.assertEqual(cases["gcc.dg/link.c"]["extra"], ["gcc.dg/extra.c"])
        self.assertEqual(cases["gcc.dg/link.c"]["ignore"], "reference LINK_FAIL")
        self.assertEqual(cases["SingleSource/test"]["action"], "lit")

    def test_mixed_language_lto(self):
        self.write("g++.dg/lto/example_0.C", "// { dg-lto-do run }")
        self.write("g++.dg/lto/example_1.c", "/* { dg-options {-fcommon} } */")
        self.write("g++.dg/lto/example_2.C")
        self.write("g++.dg/lto/example_0.h")
        _, row = corpus.catalog(self.root, [], {})
        self.assertEqual(row["extra"], ["g++.dg/lto/example_1.c", "g++.dg/lto/example_2.C"])
        self.assertEqual(row["args"], [["-flto"], ["-flto", "-fcommon", "-x", "c"], ["-flto"]])
        self.assertTrue(row["gnu"])

    def test_corrupt_bundle_never_reaches_extraction(self):
        part, = json.loads(corpus.MANIFEST.read_text())["parts"]
        self.write(part["asset"], "corrupt")
        with patch.object(corpus.subprocess, "run") as run:
            with self.assertRaisesRegex(SystemExit, "checksum mismatch"):
                corpus.bundle(self.root, True)
            run.assert_not_called()

    def test_unconditional_options_only(self):
        text = '/* { dg-options "-O1 -g" } { dg-options "-m32" { target ia32 } } */'
        self.assertEqual(gcc.options(text, "options"), ["-O1", "-g"])
        extra = "/* { dg-extra-ld-options { -r -nostdlib } } */"
        self.assertEqual(gcc.options(extra, "extra-ld-options"), ["-r", "-nostdlib"])

    def test_reject_missing_or_changed_archive_before_extraction(self):
        with patch.object(sources.subprocess, "run") as run:
            with self.assertRaisesRegex(SystemExit, "missing offline"):
                sources.prepare(self.root / "work", "gcc", True)
            self.write(f"cache/gcc-{sources.PINS['gcc'][1]}.tar.gz", "corrupt")
            with self.assertRaisesRegex(SystemExit, "bad checksum"):
                sources.prepare(self.root / "work", "gcc", True)
            run.assert_not_called()

    def test_link_route_and_runtime_oracle(self):
        require_linux_x86_64(self)
        driver = self.write("driver", '#!/bin/sh\nexec "${1#-B}ld" "$@"\n')
        driver.chmod(0o755)
        linker = self.write("test linker", "#!/bin/sh\nprintf '#!/bin/sh\\necho output\\n' > app\nchmod +x app\n")
        linker.chmod(0o755)
        prefix = gcc.linker_prefix(self.root / "bin", linker)
        for name, tool, expected, status in (
                ("good", driver, b"output\n", "PASS"),
                ("bad", driver, b"other", "OUTPUT_MISMATCH"),
                ("wrong-driver", "/bin/true", b"", "DRIVER_FAIL")):
            result = gcc.link(self.root / name, prefix, tool, ["-x", "c++", "-latomic"], ["a.o"], True, expected, 2)
            self.assertEqual(result["status"], status)
        self.assertIn(b"-x\0none\0a.o\0-latomic\0-lm\0", (self.root / "good/link.argv").read_bytes())

    @staticmethod
    def compile_one(directory, step, argv, timeout):
        Path(argv[-1]).touch()
        return 0

    def test_gcc_reference_failure_never_becomes_a_candidate_pass(self):
        case = gcc.Program("lto", [self.write("x.c")], True, ["-flto"])
        tools = {"bfd": "gnu", "lld": "llvm", "bald": "candidate"}

        with patch.object(gcc, "invoke", self.compile_one), patch.object(gcc, "link") as link:
            link.return_value = {"status": "LINK_FAIL"}
            baseline, candidate = gcc.exercise(self.root, "case", case, tools, self.args)
            self.assertEqual(link.call_args.args[1], "gnu")
            self.assertEqual(baseline["status"], "LINK_FAIL")
            self.assertIsNone(candidate)
            link.assert_called_once()

    def test_bald_personality_matches_the_reference_even_for_dg_lto(self):
        tools = {"bfd": "bfd", "lld": "lld", "bald-lld": "ld.lld", "bald-bfd": "ld.bfd"}
        for name, flags, ref, driver in (
                ("plain", [], "lld", "ld.lld"),
                ("partition", ["-flto-partition=1to1"], "lld", "ld.lld"),
                ("disabled", ["-flto", "-fno-lto"], "lld", "ld.lld"),
                ("plugin", ["-flto=auto"], "bfd", "ld.bfd")):
            case = gcc.Program("dg", [self.write("x.c")], False, flags)
            with self.subTest(name=name), patch.object(gcc, "invoke", self.compile_one), patch.object(gcc, "link") as link:
                link.side_effect = [{"status": "PASS"}, {"status": "PASS"}]
                gcc.exercise(self.root, name, case, tools, self.args)
                reference, candidate = link.call_args_list
                self.assertEqual(reference.args[1], ref)
                self.assertEqual(candidate.args[1], driver)

    def test_only_repeatable_output_differences_are_findings(self):
        require_linux_x86_64(self)
        driver = self.write("gcc", """#!/bin/sh
if [ "$1" = "-O2" ]; then
    for name in "$@"; do :; done
    touch "$name"
else
    exec "${1#-B}ld" "$@"
fi
""")
        driver.chmod(0o755)
        case = gcc.Program("dg", [self.write("x.c")], True, [])
        for name, outcome, expected in (("changing", "$$", "UNSTABLE_OUTPUT"),
                                        ("stable", "reference", "PASS")):
            tools = {}
            for key, value in (("lld", outcome), ("bald-lld", "different")):
                tools[key] = self.write(key, f"#!/bin/sh\necho '#!/bin/sh' > app\necho 'echo {value}' >> app\nchmod +x app\n")
                tools[key].chmod(0o755)
                tools[key] = gcc.linker_prefix(self.root / "bins" / name / key, tools[key])
            with patch.dict("os.environ", PATH=f"{self.root}:/usr/bin:/bin"):
                ref, bald = gcc.exercise(self.root, name, case, tools, self.args)
            self.assertEqual(ref["status"], expected)
            if name == "stable":
                self.assertEqual(bald["status"], "OUTPUT_MISMATCH")
            else:
                self.assertIsNone(bald)

    def test_lit_excludes_micro_results_and_rejects_missing_rows(self):
        def fake_lit(argv, *args, **kwargs):
            rows = [{"name": f"test-suite :: {key}", "code": "PASS"}
                    for key in ("foo.test", "foo.test:run0-12345678")]
            argv[argv.index("-o") + 1].write_text(json.dumps({"tests": rows}))
            return 0
        with patch.object(llvm, "run", fake_lit):
            build = self.root / "build"
            self.assertEqual(list(llvm.lit(build, ["foo"], "reference", self.args)), ["foo"])
            with self.assertRaisesRegex(SystemExit, "selection mismatch"):
                llvm.lit(build, ["foo", "bar"], "reference", self.args)

    def test_no_stale_llvm_pass_when_candidate_does_not_write_output(self):
        app = self.write("foo", "old executable")
        self.write("foo.link.json", json.dumps({"driver": "/bin/true", "args": ["-o", "foo"],
                                               "cwd": str(self.root)}))
        with patch.object(llvm, "run", return_value=0) as run:
            self.assertEqual(llvm.replay(self.root, "foo", "bald")["status"], "LINK_FAIL")
            self.assertIn("--ld-path=bald", run.call_args.args[0])
        self.assertFalse(app.exists())
        self.assertEqual((self.root / "foo.reference").read_text(), "old executable")


if __name__ == "__main__":
    unittest.main()
