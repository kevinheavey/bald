"""Controls for paired startup and linking experiments."""
import unittest

from latency_report import paired, validate, validate_samples
from link_latency import differences, schedule
import owner_latency_report as owners


class TimingTests(unittest.TestCase):
    def setUp(self):
        order = [[list(names), list(modes)] for names, modes in schedule()]
        rows = [{mode: {n: dict(cpu_ns=100, wall_ns=55, peak_kib=25, minor_faults=1, major_faults=0)
                        for n in names} for mode in modes} for names, modes in order]
        self.record = dict(
            samples=rows, cpus=[3], order=order, differences=differences(rows),
            outputs={"plain": dict(trace={}, sha256="a"), "packed": dict(trace={"settled": 1}, sha256="b")})
        self.rows = rows

    def test_missing_and_unbalanced(self):
        validate(self.record, 1)
        self.record["outputs"]["plain"]["trace"] = {"encode": 1}
        with self.assertRaises(ValueError):
            validate(self.record, 1)
        self.record["outputs"]["plain"]["trace"] = {}
        self.rows[0]["packed"] = dict(reversed(list(self.rows[0]["packed"].items())))
        with self.assertRaises(ValueError):
            validate(self.record, 1)
        self.rows.pop()
        with self.assertRaises(ValueError):
            validate(self.record, 1)

    def test_difference_is_paired(self):
        rows = self.rows[:3]
        for row, plain, packed in zip(rows, [0, 1, 100], [100, 3, 102], strict=True):
            row["plain"]["joined"]["cpu_ns"] += plain
            row["packed"]["joined"]["cpu_ns"] += packed
        rows[0]["version"]["rust"]["cpu_ns"] = 0
        summary = paired(rows, "joined", "native", "cpu_ns")
        self.assertEqual(summary["packed_minus_plain"]["median"], 2)
        self.assertEqual(summary["version"]["count"], 2)
        self.assertEqual(summary["packed"]["count"], 3)
        rows[0]["plain"]["joined"]["cpu_ns"] = 0
        self.record["differences"] = differences(self.rows)
        with self.assertRaises(ValueError):
            validate(self.record, 1)

    def test_size_and_startup_are_matched_within_the_same_row(self):
        rows = self.rows[:5]
        for i, row in enumerate(rows):
            row["small"] = row.pop("plain")
            row["large"] = row.pop("packed")
            row["version"]["joined"]["cpu_ns"] += 3 * i
            row["small"]["joined"]["cpu_ns"] += 20 + 3 * i
            row["large"]["joined"]["cpu_ns"] += 24 + 3 * i
        # Lose the CPU reading in an unrelated startup control. Keep
        # every large-vs-small pair and all of the wall measurements.
        rows[2]["version"]["rust"]["cpu_ns"] = 0
        rows[2]["small"]["joined"]["cpu_ns"] += 500
        times = paired(rows, "joined", "native", "cpu_ns", owners.MODES, owners.CONTRASTS)
        self.assertEqual(times["small_minus_version"]["count"], 4)
        self.assertEqual(times["small_minus_version"]["q3"], 20)
        self.assertEqual(times["large_minus_small"]["higher"], 4)
        self.assertEqual(times["large_minus_small"]["count"], 5)
        wall = paired(rows, "joined", "native", "wall_ns", owners.MODES, owners.CONTRASTS)
        self.assertEqual(wall["large_minus_version"]["count"], 5)

    def test_missing_size_and_control(self):
        order = [[list(names), list(modes)] for names, modes in schedule(owners.MODES)]
        times = self.rows[0]["version"]
        self.record.update(order=order, banner="version\n",
                           samples=[{m: {n: times[n] for n in images} for m in modes} for images, modes in order])
        validate_samples(self.record, 1, owners.MODES)
        with self.assertRaises(ValueError):
            owners.links([self.record], 1, set())
        with self.assertRaises(ValueError):
            schedule(["version", "small", "small"])
        self.record["samples"][3].pop("large")
        with self.assertRaises(ValueError):
            validate_samples(self.record, 1, owners.MODES)
