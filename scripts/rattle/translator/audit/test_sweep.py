"""Negative controls for the sweep audit."""
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import sweep


class Sweep(unittest.TestCase):
    def test_wrong_worker_or_changed_operations(self):
        report = b'[pid 4321] kill(7, 0)  = 0\n[pid 4321] unlink("work") = 0\n'
        self.assertEqual(sweep.trace(report, True), ["kill(7, 0) = 0", 'unlink("work") = 0'])
        for bad in (report.replace(b"4321", b"1234", 1), report.replace(b"[pid 4321] ", b""), b""):
            with self.assertRaises(ValueError):
                sweep.trace(bad, True)
        with self.assertRaises(ValueError):
            sweep.trace(report, False)
        self.assertEqual(sweep.quote(b"\xff/\n"), r'"\xff\x2f\x0a"')

    def test_path_pair(self):
        data = b".out.bald-2147483647\0.out.bald-old-2147483647\0"
        with patch("sweep.subprocess.run") as run:
            run.return_value = subprocess.CompletedProcess([], 0, data, b"")
            self.assertEqual(sweep.names(Path("test"), b"out")[0], data.split(b"\0")[0])
            for text in [data.replace(b"old", b"tmp"), data.replace(b"47", b"48"), data + b"other"]:
                run.return_value = subprocess.CompletedProcess([], 0, text, b"")
                with self.assertRaises(ValueError):
                    sweep.names(Path("test"), b"out")

    def test_bounded_scan_requires_both_trace_and_state(self):
        def observed(_binary, d, mode, base, faults):
            self.assertEqual((mode, base, faults), ("device", b"out", []))
            rows = []
            for i, f in enumerate(list(d.iterdir())[:128]):
                rows += [sweep.alive(sweep.DEAD), sweep.unlink(f.name.encode(), False)]
                if i != 127 or mutation != "state":
                    f.unlink()
            return rows[:-1] if mutation == "trace" else rows
        with patch("sweep.run", observed):
            mutation = None
            sweep.bounded(Path("unused"), False)
            for mutation in ("state", "trace"):
                with self.assertRaises(ValueError):
                    sweep.bounded(Path("unused"), False)


if __name__ == "__main__":
    unittest.main()
