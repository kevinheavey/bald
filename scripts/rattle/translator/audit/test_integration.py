"""Exercise the evidence used for linker coverage without requiring a build."""
from pathlib import Path
import tempfile
import unittest

import exports
from integration import executions
from integration_report import counts, validate_calls


class CallTests(unittest.TestCase):
    def test_count_test_cases_not_processes(self):
        row = dict(direct=3, calls=["first 213", "first 214", "second 214"], ok=True, skips=[])
        self.assertEqual(validate_calls("trace", row, {"first", "second"}), {"first", "second"})
        totals = counts([row, dict(row, ok=False), dict(row, calls=[])])
        self.assertEqual(totals["producer"], 2)
        self.assertEqual(totals["producer_pass"], 1)
        self.assertEqual(totals["exports"], {"first": 2, "second": 2})
        with self.assertRaises(ValueError):
            exports.events(row["calls"], {"first", "second"}, single_process=True)

    def test_only_witnessed_calls_from_expected_operations(self):
        for image, direct, lines in [
                ("native", 1, ["first 2"]), ("trace", 0, ["first 2"]),
                ("trace", 1, ["third 2"]), ("trace", 1, ["first 0"]),
                ("trace", 1, ["first 2", "first 2"]), ("trace", 1, ["first 2 trailing"])]:
            with self.subTest(image=image, direct=direct, lines=lines), self.assertRaises(ValueError):
                validate_calls(image, dict(direct=direct, calls=lines), {"first", "second"})
        with self.assertRaises(ValueError):
            exports.events([], {"first"}, single_process=True)

    def test_other_producer_uses_distinct_evidence(self):
        row = dict(direct=1, calls=["encode 213 7f0f97e04e50 1 1 8"], ok=True, skips=[])
        self.assertEqual(validate_calls("trace", row, None), set())
        totals = counts([row])
        self.assertEqual(totals["encoder"], 1)
        self.assertNotIn("exports", totals)
        with self.assertRaises(ValueError):
            validate_calls("trace", row, {"encode"})


class TraceTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.bald = Path(temp.name).resolve() / "bald"
        self.bald.touch()
        self.readback = f'readlink("/proc/self/exe", "{self.bald}", 4096) = {len(bytes(self.bald))}'

    def test_failed_and_unfinished(self):
        text = f"""10 execve("{self.bald}", [], []) = -1 ENOENT
11 execve("{self.bald}", [], [] <unfinished ...>
12 <... execve resumed>) = 0
11 <... readlink resumed>) = 0
"""
        self.assertEqual(executions(text, self.bald), (0, 0))

    def test_disappearing_symlink_and_real_executable(self):
        alias = self.bald.with_name("ld")
        text = f"""2 symlinkat("{self.bald}", AT_FDCWD, "{alias}") = 0
3 execve("{alias}", [], []) = 0
3 {self.readback}
4 execve("{self.bald}", [], []) = 0
5 symlink("/bin/false", "{alias}") = 0
6 execve("{alias}", [], []) = 0
"""
        self.assertEqual(executions(text, self.bald), (3, 2))

    def test_relative_uses_thread_group(self):
        text = f"""31 execve("bin/ld.bfd", [], [] <unfinished ...>
31 <... execve resumed>) = 0
31 clone3({{flags=CLONE_VM|CLONE_THREAD}}, 88 <unfinished ...>
38 {self.readback}
31 <... clone3 resumed>) = 38
38 {self.readback}
38 clone(child_stack=NULL, flags=CLONE_VM|CLONE_THREAD) = 39
39 {self.readback}
31 execve("bin/ld", [], []) = 0
31 {self.readback}
"""
        self.assertEqual(executions(text, self.bald), (2, 2))

    def test_other_process_cannot_identify_relative_exec(self):
        text = f"""10 execve("bin/ld.bfd", [], []) = 0
10 clone3({{flags=CLONE_VM|CLONE_VFORK, exit_signal=SIGCHLD}}, 88) = 11
11 {self.readback}
10 clone3({{flags=CLONE_THREAD}}, 88) = 12
12 execve("/bin/true", [], []) = 0
12 {self.readback}
10 readlink("/proc/self/exe", "{self.bald}", {len(bytes(self.bald))}) = {len(bytes(self.bald))}
10 readlink("/proc/self/exe", "{self.bald}", 4096) = 1
"""
        self.assertEqual(executions(text, self.bald), (2, 0))


if __name__ == "__main__":
    unittest.main()
