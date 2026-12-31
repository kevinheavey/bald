"""The two runtimes reject embedded NULs differently."""
import signal
import subprocess
import tempfile
import unittest
from pathlib import Path

from rustix import NUMERIC, PANIC, check_result, process_products


def result(code=0, out=b"", error=b""):
    return subprocess.CompletedProcess(["api"], code, out, error)


class PublicApiTests(unittest.TestCase):
    def test_helper_without_tests_still_needs_library_checks(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder) / "rt_process"
            for suffix in [".theorem", ".typing"]:
                root.with_suffix(suffix).write_bytes(b"library")
            with self.assertRaises(ValueError):
                process_products(root)
            root.with_suffix(".tests.theorem").touch()
            process_products(root)
            for suffix in [".theorem", ".typing"]:
                root.with_suffix(suffix).write_bytes(b"")
                with self.assertRaises(ValueError):
                    process_products(root)
                root.with_suffix(suffix).write_bytes(b"library")

    def test_exact_numbers_and_pinned_processor(self):
        data = NUMERIC + b"cpu 3\n"
        check_result(result(out=data), 3, invalid=False, translated=True)
        for changed in [result(out=data[:-1]), result(out=data.replace(b"e0", b"E0")),
                        result(out=NUMERIC + b"cpu 4\n"), result(101, data), result(0, data, b"error")]:
            with self.assertRaises(RuntimeError):
                check_result(changed, 3, invalid=False, translated=True)

    def test_expected_signal_and_diagnostic(self):
        message = b"panicked at main.rs:2:3:\n" + PANIC + b"\n"
        for translated, code in [(False, 101), (True, -signal.SIGILL)]:
            check_result(result(code, error=message), 0, invalid=True, translated=translated)
            for changed in [result(0, error=message), result(code, error=b"aborted"), result(code, error=message * 2),
                            result(code, b"continued", message), result(-signal.SIGSEGV, error=message),
                            result(101 if translated else -signal.SIGILL, error=message)]:
                with self.assertRaises(RuntimeError):
                    check_result(changed, 0, invalid=True, translated=translated)


if __name__ == "__main__":
    unittest.main()
