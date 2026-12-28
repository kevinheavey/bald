"""Exercise compile-lean's scheduler and caches without a Lean installation."""

from concurrent.futures import ThreadPoolExecutor
from contextlib import chdir, redirect_stdout
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
from threading import Barrier, Event, Lock
import unittest
from unittest.mock import Mock, patch


spec = importlib.util.spec_from_file_location("compile_lean", Path(__file__).with_name("compile-lean.py"))
lean = importlib.util.module_from_spec(spec)
spec.loader.exec_module(lean)


class CompileLean(unittest.TestCase):
    def setUp(self):
        root = self.enterContext(tempfile.TemporaryDirectory())
        self.enterContext(chdir(root))
        self.enterContext(redirect_stdout(None))
        self.enterContext(patch.dict(os.environ, BALD_LEAN_MODULES="modules", BALD_LEAN_OBJECTS="objects"))
        self.enterContext(patch.object(lean.subprocess, "check_output", self.output))
        self.enterContext(patch.object(lean.subprocess, "run", self.run_command))
        self.version = b"lean"
        self.symbols = "0000 T main"
        self.calls = []
        self.builds = 0
        Path("Base.lean").write_text("def n := 1")
        Path("Left.lean").write_text("import Base")
        Path("Right.lean").write_text("import Base")
        Path("Main.lean").write_text("import Left\nimport Right")

    def output(self, args, **kwargs):
        if args[0] == "nm":
            return self.symbols
        return self.version if args[0] == "lean" else b"arch"

    def run_command(self, args, check):
        self.assertTrue(check)
        if args[0] == lean.NICE:
            self.assertEqual(args[1], "lean")
            args = args[1:]
        target = args[args.index("-o") + 1]
        if args[0] == "lean":
            self.assertIn("-DwarningAsError=true", args)
            _, imports = lean.read_source(target.stem)
            for dep in imports:
                self.assertTrue((target.parent / f"{dep}.olean").is_file())
            if "-c" in args:
                args[args.index("-c") + 1].write_text(target.stem)
        elif "-c" in args:
            self.assertEqual(args[args.index("-c") + 1].read_text(), target.stem)
        else:
            self.assertEqual([p.stem for p in args[3:]], ["Base", "Left", "Main", "Right"])
            self.assertTrue(all(p.is_file() for p in args[3:]))
        self.calls.append(target.name)
        target.write_text(target.stem)

    def build(self, native=True, level=0, expected=4):
        self.calls.clear()
        self.builds += 1
        out = Path(str(self.builds))
        out.mkdir()
        os.environ["LEAN_PATH"] = str(out)
        lean.build(["Main", "Base"], ["Main", "Main"] if native else [], True, level)
        self.assertEqual(len(list(out.glob("*.olean"))), expected)
        return sorted(self.calls)

    def test_native_pair_and_partial_eviction(self):
        proofs = ["Base.olean", "Left.olean", "Main.olean", "Right.olean"]
        self.assertEqual(self.build(False), proofs)
        self.assertEqual(self.build(), sorted(proofs + [p.replace(".olean", ".o") for p in proofs] + ["Main"]))
        self.assertEqual(self.build(), ["Main"])
        self.assertEqual(self.build(False), [])
        for suffix in ("c", "olean"):
            victim = next(Path("modules").glob(f"native-*.{suffix}"))
            name = victim.read_text()
            victim.unlink()
            self.assertEqual(self.build(), sorted(["Main", name + ".olean"]))
        self.assertEqual(self.build(level=2), ["Base.o", "Left.o", "Main", "Main.o", "Right.o"])
        self.symbols = "0000 T other"
        with self.assertRaisesRegex(ValueError, "main function"):
            self.build()

    def test_restore_survives_concurrent_eviction(self):
        cache = lean.Modules()
        targets = [Path("Base.olean"), Path("Base.c")]
        files = [Path("modules") / f"key{p.suffix}" for p in targets]
        for path in files:
            path.write_bytes(path.suffix.encode())
            os.utime(path, (1, 1))
        Path("modules/key.sha256").write_bytes(cache.digest("key", files))
        copy = lean.shutil.copyfile

        def evict_after_copy(source, output):
            copy(source, output)
            if output == targets[-1]:
                lean.Modules().finish()
                self.assertFalse(any(p.exists() for p in files))

        with patch.object(lean.shutil, "copyfile", evict_after_copy):
            cache.make(targets, "key", lambda: self.fail("already copied both files"))
        self.assertEqual([p.read_bytes() for p in targets], [b".olean", b".c"])
        self.assertEqual(cache.found, 1)

    def test_incomplete_pair_leaves_no_output_on_failure(self):
        cache = lean.Modules()
        targets = [Path("Base.olean"), Path("Base.c")]
        Path("modules/key.olean").write_bytes(b"orphan")
        other = Path("modules/key.c")
        other.write_bytes(b"evicted")
        copy = lean.shutil.copyfile

        def evict_between_copies(source, output):
            if source == other.resolve():
                other.unlink()
            copy(source, output)

        with patch.object(lean.shutil, "copyfile", evict_between_copies):
            with self.assertRaisesRegex(RuntimeError, "failed"):
                cache.make(targets, "key", Mock(side_effect=RuntimeError("failed")))
        self.assertFalse(any(p.exists() for p in targets))
        self.assertEqual((cache.found, cache.added), (0, 0))

    def test_missing_output_directory_is_not_a_miss(self):
        cache = lean.Modules()
        Path("modules/key.olean").write_bytes(b"cached")
        with self.assertRaises(FileNotFoundError):
            cache.make([Path("missing/Base.olean")], "key", lambda: self.fail("cache hit"))

    def test_concurrent_cleanup(self):
        caches = [lean.Modules(), lean.Modules()]
        old = Path("modules/old.olean")
        old.touch()
        os.utime(old, (1, 1))
        recent = Path("modules/recent.c")
        recent.touch()
        ready = Barrier(2, timeout=5)
        unlink = os.unlink

        def remove(path):
            ready.wait()
            unlink(path)

        with patch.object(os, "unlink", remove), ThreadPoolExecutor(2) as pool:
            list(pool.map(lean.Modules.finish, caches))
        self.assertEqual(list(Path("modules").iterdir()), [recent])

    def test_restored_outputs_are_independent(self):
        self.build()
        expected = {p.name: p.read_bytes() for p in Path("1").iterdir()}
        for directory in ("modules", "objects"):
            for path in Path(directory).iterdir():
                os.utime(path, (1, 1))
        self.assertEqual(self.build(), ["Main"])
        for path in Path("2").iterdir():
            path.write_bytes(b"changed")
        self.assertEqual(self.build(), ["Main"])
        self.assertEqual({p.name: p.read_bytes() for p in Path("3").iterdir()}, expected)
        for directory in ("modules", "objects"):
            self.assertEqual(Path(directory + ".added").read_text(), "4\n")

    def test_only_restores_bypass_memory_probes(self):
        self.build(False)
        with patch.object(lean, "memory_budget", return_value=1) as budget:
            self.assertEqual(self.build(False), [])
            budget.assert_not_called()
            for path in Path("modules").glob("*.olean"):
                path.write_bytes(b"broken")
            active = Lock()

            def compile_one(*args):
                self.assertTrue(budget.called)
                self.assertTrue(active.acquire(blocking=False))
                try:
                    compile_module(*args)
                finally:
                    active.release()

            compile_module = lean.compile_module
            with patch.object(lean, "compile_module", compile_one):
                self.assertEqual(len(self.build(False)), 4)

    def test_same_size_corruption_and_missing_manifest(self):
        self.build()
        for suffix in ("olean", "c", "o", "sha256"):
            with self.subTest(suffix=suffix):
                directory = Path("objects" if suffix == "o" else "modules")
                victim = next(directory.glob(f"*.{suffix}"))
                original = victim.read_bytes()
                if suffix == "sha256":
                    victim.unlink()
                else:
                    stamp = victim.stat().st_mtime_ns
                    victim.write_bytes(bytes(len(original)))
                    os.utime(victim, ns=(stamp, stamp))
                calls = self.build()
                self.assertEqual(len(calls), 2)
                self.assertIn("Main", calls)
                self.assertEqual(victim.read_bytes(), original)
                self.assertEqual(self.build(), ["Main"])

    def test_import_prose_after_plain_header(self):
        prose = b"/-- A name to\nimport following the TLS names. -/"
        header = b"import Base\nimport Right\nopen Nat\n"
        self.assertFalse(lean.unknown(header + prose))
        for tail in (b"run_cmd do pure ()", b"include_str \"file\"", b"#eval 1"):
            self.assertTrue(lean.unknown(header + prose + b"\n" + tail))
        for prefix in (b"import all Base", b"private import Base", b"import Base Right",
                       b"/-\nimport Base\nopen Nat\n-/\nimport Left Right"):
            self.assertTrue(lean.unknown(prefix + b"\nopen Nat\n" + prose))

    def test_overlap_waits_for_transitive_objects(self):
        # One worker stays inside Base.o until the independent link finishes.
        # The other can compile Main.o, but must not link it yet.
        Path("Other.lean").write_text("def main := 0")
        out = Path("out")
        out.mkdir()
        os.environ["LEAN_PATH"] = str(out)
        linked = Event()
        finished = Event()

        def run(args, check):
            target = args[args.index("-o") + 1]
            if target == out / "Base.o":
                self.assertTrue(linked.wait(10))
                self.run_command(args, check)
                finished.set()
            elif target == out / "Other":
                self.assertTrue(check)
                self.assertEqual(args, ["leanc", "-o", target, out / "Other.o"])
                self.assertTrue((out / "Other.o").is_file())
                self.calls.append("Other")
                linked.set()
            else:
                if target == out / "Main":
                    self.assertTrue(finished.is_set())
                self.run_command(args, check)

        self.symbols = "0000 T _main"
        with (patch.object(lean, "WORKERS", 2), patch.object(lean, "memory_budget", return_value=8192),
              patch.object(lean.subprocess, "run", run)):
            lean.build([], ["Main", "Other", "Main", "Other"], True)
        self.assertEqual(self.calls.count("Other"), 1)
        self.assertEqual(self.calls.count("Main"), 1)

    def test_native_failures_propagate(self):
        def run(args, check):
            if args[args.index("-o") + 1].name == failure:
                raise subprocess.CalledProcessError(1, args)
            self.run_command(args, check)

        with patch.object(lean.subprocess, "run", run):
            for failure in ("Base.o", "Main"):
                with self.subTest(failure=failure), self.assertRaises(subprocess.CalledProcessError):
                    self.build()
                self.assertNotIn("Main", self.calls)

    def test_invalidation(self):
        cold = self.build()
        Path("Left.lean").write_text("import Base\n-- edit")
        self.assertEqual(self.build(), ["Left.olean", "Main", "Main.olean"])
        self.version = b"new compiler"
        self.assertEqual(self.build(), cold)
        Path("Base.lean").write_text("run_cmd do pure ()")
        for _ in range(2):
            self.assertEqual(self.build(), ["Base.olean", "Left.olean", "Main", "Main.olean", "Right.olean"])

    def test_discovery_is_shared_only_within_a_build(self):
        self.build(False)
        with patch.object(lean, "read_source", wraps=lean.read_source) as read:
            self.assertEqual(self.build(False), [])
            self.assertCountEqual([call.args[0] for call in read.call_args_list],
                                  ["Base", "Left", "Right", "Main"])
        # Same size and timestamp, different dependency.
        path = Path("Right.lean")
        stamp = path.stat().st_mtime_ns
        path.write_text("import Left")
        os.utime(path, ns=(stamp, stamp))
        self.assertEqual(self.build(False), ["Main.olean", "Right.olean"])
        Path("Left.lean").write_text("import Base\n-- changed")
        self.assertEqual(self.build(False), ["Left.olean", "Main.olean", "Right.olean"])

    def test_key_includes_unscheduled_imports(self):
        # Only Main is requested. Simulate prerequisites supplied on LEAN_PATH.
        out = Path("out")
        out.mkdir()
        os.environ["LEAN_PATH"] = str(out)
        for name in ("Left", "Right"):
            (out / f"{name}.olean").touch()
        Path("Right.lean").write_text("def n := 0")
        Path("Left.lean").write_bytes(b"-- comment\rimport Base")
        lean.build(["Main"], [])
        self.assertEqual(self.calls, ["Main.olean"])
        self.calls.clear()
        lean.build(["Main"], [])
        self.assertEqual(self.calls, [])
        Path("Base.lean").write_text("def n := 2")
        lean.build(["Main"], [])
        self.assertEqual(self.calls, ["Main.olean"])
        self.calls.clear()
        Path("Left.lean").write_bytes(b"-- comment\nimport Base")
        lean.build(["Main"], [])
        self.assertEqual(self.calls, ["Main.olean"])

    def test_uncached_and_priority(self):
        os.environ["BALD_LEAN_MODULES"] = ""
        self.build()
        Path("Leaf.lean").write_text("def leaf := 1")
        Path("out").mkdir()
        os.environ["LEAN_PATH"] = "out"
        with patch.object(lean, "WORKERS", 1):
            # Leaf arrives before Base, but the diamond has a longer path.
            lean.build(["Main", "Base", "Leaf"], [], True)
        self.assertEqual(self.calls[-5], "Base.olean")
        self.assertCountEqual(self.calls[-4:-2], ["Left.olean", "Right.olean"])
        self.assertEqual(self.calls[-2:], ["Leaf.olean", "Main.olean"])
        self.assertFalse(Path("modules").exists())

    def test_memory_budget(self):
        info = Path("meminfo")
        group = Path("cgroup")
        group.mkdir()

        def budget(limit=8192):
            return lean.memory_budget(limit, info, group)

        self.assertEqual(budget(), 8192)
        info.write_text("MemAvailable: 4194304 kB\n")
        self.assertEqual(budget(), 4096)
        (group / "memory.max").write_text(str(4096 << 20))
        (group / "memory.high").write_text(str(3072 << 20))
        (group / "memory.current").write_text(str(2048 << 20))
        (group / "memory.stat").write_text(f"anon 0\ninactive_file {512 << 20}\n")
        self.assertEqual(budget(), 1536)
        self.assertEqual(budget(1024), 1024)
        (group / "memory.high").write_text("max")
        self.assertEqual(budget(), 2560)
        (group / "memory.max").write_text("max")
        self.assertEqual(budget(), 4096)

    def test_pressure_backfill_and_progress(self):
        Path("Base.lean").write_text("import Lean")
        Path("Other.lean").write_text("import Left")
        Path("Light.lean").write_text("")
        Path("out").mkdir()
        os.environ["LEAN_PATH"] = "out"
        pair = Barrier(2, timeout=5)
        exclusive = Lock()
        started = []

        def record(name, *args):
            started.append(name)
            if name == "Light":
                pair.wait()
            elif name in ("Heavy", "Other"):
                self.assertTrue(exclusive.acquire(blocking=False))
                if name == "Heavy":
                    pair.wait()
                exclusive.release()

        # First allow only one job, then either large branch with Light.
        # The final branch must run even if headroom vanishes again.
        Path("Heavy.lean").write_text("import Left\n--" + "x" * 8192)
        # Heavy and Other inherit the Lean library through Left.
        budgets = iter([0, 0, 2 * lean.LEAN_BASE_MIB + lean.LEAN_LIBRARY_MIB + 2])
        with (patch.object(lean, "WORKERS", 3),
              patch.object(lean, "memory_budget", lambda limit: next(budgets, 0)),
              patch.object(lean, "compile_module", record),
              patch.dict(os.environ, BALD_LEAN_MODULES="")):
            lean.build(["Light", "Other", "Heavy"], [], True)
        self.assertEqual(started[:2], ["Base", "Left"])
        self.assertCountEqual(started[2:4], ["Heavy", "Light"])
        self.assertEqual(started[4:], ["Other"])

    def test_room_for_full_pool(self):
        jobs = ["Base", "A", "B", "C"]
        for name in jobs:
            Path(f"{name}.lean").write_text("")
        os.environ["LEAN_PATH"] = "out"
        pool = Barrier(4, timeout=5)
        with (patch.object(lean, "WORKERS", 4),
              patch.object(lean, "memory_budget", return_value=16384),
              patch.object(lean, "compile_module", lambda *args: pool.wait()),
              patch.dict(os.environ, BALD_LEAN_MODULES="")):
            lean.build(jobs, [])

    def test_pressure_failure_stops_dispatch(self):
        Path("Leaf.lean").write_text("")
        with (patch.dict(os.environ, BALD_LEAN_MEMORY_MIB="1", LEAN_PATH="out", BALD_LEAN_MODULES=""),
              patch.object(lean, "WORKERS", 2),
              patch.object(lean, "compile_module", side_effect=RuntimeError("failed")) as command):
            with self.assertRaisesRegex(RuntimeError, "failed"):
                lean.build(["Main", "Leaf"], [], True)
        command.assert_called_once()
        self.assertEqual(command.call_args.args[0], "Base")

    def test_large_descendant_gets_a_head_start(self):
        Path("Start.lean").write_text("def a := 1")
        Path("Large.lean").write_text("import Start\n--" + "x" * 32000)
        Path("out").mkdir()
        os.environ["LEAN_PATH"] = "out"
        with patch.object(lean, "WORKERS", 1):
            lean.build(["Large", "Main"], [], True)
        self.assertEqual(self.calls[:2], ["Start.olean", "Large.olean"])
        self.assertEqual(self.calls[-1], "Main.olean")

    def test_background_failure_and_retry_without_nice(self):
        Path("Main.lean").write_text("import Left\nimport Right\nimport Leaf")
        Path("Leaf.lean").write_text("def leaf := 1")
        Path("out").mkdir()
        os.environ["LEAN_PATH"] = "out"

        def fail_background(args, check):
            if args[0] == "nice":
                self.assertTrue(check)
                self.assertEqual(args[1:3], ["lean", "-DwarningAsError=true"])
                self.assertEqual(args[-1], "Leaf.lean")
                raise subprocess.CalledProcessError(1, args)
            self.run_command(args, check)

        with patch.object(lean, "WORKERS", 2), patch.object(lean, "memory_budget", return_value=8192):
            with patch.object(lean, "NICE", "nice"), patch.object(lean.subprocess, "run", fail_background):
                with self.assertRaises(subprocess.CalledProcessError):
                    lean.build(["Main", "Leaf"], [], True)
            self.assertIn("Base.olean", self.calls)
            self.assertNotIn("Main.olean", self.calls)
            self.assertNotIn("Leaf.olean", self.calls)
            # A sibling may finish before the failure is observed. The retry
            # must reuse every successful module and build the missing ones.
            with patch.object(lean, "NICE", None):
                lean.build(["Main", "Leaf"], [], True)
            self.assertCountEqual(self.calls, ["Base.olean", "Leaf.olean", "Left.olean", "Right.olean", "Main.olean"])

    def test_failed_lean_is_not_cached(self):
        with patch.object(lean, "compile_module", side_effect=RuntimeError("failed")):
            with self.assertRaisesRegex(RuntimeError, "failed"):
                self.build()
        self.assertEqual(list(Path("modules").iterdir()), [])
        self.assertIn("Base.olean", self.build())

    def test_late_import_cannot_hide_failed_dependency(self):
        self.build(False)
        Path("Right.lean").write_bytes(b"import Base\r\n-- later\rimport \t\r\n\n Missing\ndef n := 1")
        Path("Missing.lean").write_text("def n := 1")
        with patch.object(lean, "compile_module", side_effect=RuntimeError("failed")) as command:
            with self.assertRaisesRegex(RuntimeError, "failed"):
                self.build(False)
            self.assertEqual(command.call_args.args[0], "Missing")
        self.assertEqual(self.build(False, expected=5), ["Main.olean", "Missing.olean", "Right.olean"])

    def test_uncacheable_after_import(self):
        for tail in (b"import X Y", b"import \t\r\n\n all X", b"private\nmeta import X",
                     b"run_cmd do pure ()", b"#eval 1"):
            with self.subTest(tail=tail):
                self.assertTrue(lean.unknown(b"import Base\n-- later\n" + tail + b"\ndef n := 1"))

    def test_untracked_inputs(self):
        for code in (b"elab", b"elab_rules", b"term_elab", b"include_str", b"include_bin",
                     b"run_cmd", b"run_elab", b"run_meta", b"#eval", b"public import X",
                     b"private meta import X", b"import all X", b"import X Y"):
            with self.subTest(code=code):
                self.assertTrue(lean.unknown(b"\n  " + code))
        self.assertFalse(lean.unknown(b"import X -- comment\ndef elaborate := 1"))


if __name__ == "__main__":
    unittest.main()
