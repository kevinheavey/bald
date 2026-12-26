"""Regression examples for the GNU archive survey."""
from pathlib import Path
from runpy import run_path
import unittest

scanner = run_path(str(Path(__file__).with_name("scan-assumptions.py")))
Scan, failures, replay = (scanner[name] for name in ("Scan", "failures", "replay"))


def example(shared=3, kind="U"):
    # Named definition x, a lazy definition of x, and an unselected member
    # with a hidden reference to x. The regular byte masks the shared one.
    visits = ", ".join(f"Visit {{ rank: {i}, pass: 0, archive: {i} }}" for i in range(3))
    return Scan(f"""file\t0
row\t0\tT\t78\tSome(1)\tSome(1)\tfalse
order\t[0, 1, 2]\t[0, 1, 2]\t0\t0\t1
table\t0\t0\t0
chosen\t
visits\tSome([{visits}])
tracker\tInactive
live\t1\t0
member\t1\t1\t1
row\t1\tT\t78\tSome(1)\tSome(1)\tfalse\tfalse
live\t2\t0
member\t2\t1\t1
row\t2\t{kind}\t78\tSome(1)\tSome(1)\tfalse\ttrue
entry\t1\t0\t0\t[3, {shared}]\t1\tSome(1)\tNone
after\t1\t0\t0\t[3, {shared}]\t1\tSome(1)\tNone
size\t0
""", set())


class Assumptions(unittest.TestCase):
    def test_hidden_unloaded(self):
        self.assertEqual(failures(example()), ["hidden reference"])
        self.assertEqual(failures(example(shared=0)), [])
        self.assertEqual(failures(example(kind="w")), [])

    def test_gnu_shared_byte(self):
        scan = example(kind="w")
        scan.libraries.append(0)
        for shared in (0, 1, 3):
            for table in (scan.entries, scan.after):
                table[1][2][:] = [0, shared]
            self.assertEqual(failures(scan), [] if shared == 1 else ["bytes at the start", "bytes at the end"])

    def test_final_flags(self):
        scan = example(shared=0)
        scan.selected.add(1)
        self.assertEqual(failures(scan), ["selected members"])

    def test_sweep_and_group(self):
        # 2 needs both 1 and 3. Finish the sweep at 3, then wrap to 1.
        # Only a second group pass can reach the earlier archive at 0.
        scan = example()
        scan.rank = [0] * 5
        scan.start = [0, 1, 1, 1, 4]
        scan.members = dict.fromkeys(range(4))
        for i, rows in enumerate(["Ta", "Tb Ua", "Tc Ub Ud", "Td", "Uc"]):
            scan.rows[i] = [tuple(row) for row in rows.split()]
        self.assertEqual(replay(scan, [4]), [2, 3, 1, 0])
        scan.rank[0] = -1
        self.assertEqual(replay(scan, [4]), [2, 3, 1])


if __name__ == "__main__":
    unittest.main()
