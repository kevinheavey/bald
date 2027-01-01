"""Boundaries where a speculative read and a suspended Inflate call differ."""
from collections import Counter
from struct import Struct
import unittest
import zlib

import inflate_payload_cases as cases
import inflate_payload_inputs as inputs
import inflate_sweep_inputs as series
from deflate_wire import DIST, FIXED

STATUS = Struct("<BBB6IBQI")


def decode(wire, jobs):
    _, expected, stats = cases.group(*wire, jobs)
    fields = []
    for job in jobs:
        row = STATUS.unpack_from(expected)
        fields.append((row, expected[STATUS.size:STATUS.size + job.room]))
        expected = expected[STATUS.size + job.room:]
    if expected:
        raise ValueError("unexpected response suffix")
    return fields, stats


DEEP = (inputs.DEEP_LIT, inputs.DEEP_DIST)


class Payload(unittest.TestCase):
    def test_all_aligned_payloads_in_complete_members(self):
        members = list(inputs.members())
        self.assertEqual({item.state.bits for item in members}, set(range(8)))
        for item in members:
            d = zlib.decompressobj()
            plain = d.decompress(item.wire)
            self.assertEqual(plain, item.seed + item.data)
            self.assertIn(len(item.data), (260, 265, 520))
            length = 3 if len(item.data) == 265 else 258
            suffix = b"" if len(item.data) == 260 else b"BA" + item.seed[2 + length:260 + length]
            self.assertEqual(item.data, b"AB" + item.seed[:length] + suffix)
            self.assertTrue(d.eof)
            self.assertEqual(d.unused_data, zlib.compress(b"second member"))

    def test_68_bit_read_history_limit_and_full_output(self):
        wire = inputs.token(*DEEP, (65, 66), 284, 31, 29, 8191)
        self.assertEqual(wire.n, 68)
        for n in range(8):
            jobs = [wire.case(n, history=i) for i in (32765, 32766)]
            ((bad, spare), (good, out)), stats = decode(DEEP, jobs)
            self.assertEqual(stats["max_bits"], 2)
            self.assertEqual(stats["refill"], 2)
            self.assertEqual((bad[:3], bad[-1]), ((cases.BAD, cases.CONTINUE, cases.TOO_FAR), 2))
            self.assertEqual(spare, b"AB" + bytes([0x9d]) * 258)
            self.assertEqual(bad[3:-1], good[3:-1])
            self.assertEqual((good[:3], good[-1]), ((cases.LEN, cases.CONTINUE, 0), 260))
            self.assertEqual(good[8:10], ((68 - n + 7) // 8, (n - 68) % 8))
            self.assertEqual(good[10], cases.HISTORY[0] % (1 << good[9]))
            self.assertEqual(out, b"AB" + cases.HISTORY[:258])

    def test_short_root_subtable_and_extra_reads(self):
        wire = inputs.token(*DEEP, (), 284, 31, 29, 8191)
        jobs = list(wire.cuts(0))
        fields, _ = decode(DEEP, jobs)
        rows = [row for row, _ in fields]
        self.assertEqual([r[0] for r in rows],
                         [cases.LEN, cases.LEN, cases.LEN_EXT, cases.DISTANCE, cases.DISTANCE,
                          cases.DIST_EXT, cases.MATCH])
        self.assertEqual([r[8] for r in rows], list(range(7)))
        self.assertEqual([r[7] for r in rows], [0, 0, 15, 20, 20, 35, 48])
        self.assertEqual(rows[2][3:7], (227, 0, 0, 5))
        self.assertEqual(rows[4][3:7], (258, 0, 258, 5))
        self.assertEqual(rows[5][3:7], (258, 24577, 258, 13))
        self.assertEqual(rows[6][3:7], (258, 32768, 258, 13))
        for i, row in enumerate(rows):
            back, _, bits, hold, count = row[7:]
            self.assertEqual((bits, hold, count), (8 * i - back, (wire.x >> back) % (1 << bits), 0))

    def test_reserved_codes_and_end_marker(self):
        for symbol in (256, 286, 287):
            bits = inputs.Wire().symbol(FIXED, symbol)
            raw = bits.case(4)
            stalled = bits.case(4, 1, room=0)
            ((fast, _), (slow, _)), _ = decode(((), ()), [raw, stalled])
            self.assertEqual(fast[8:-1], slow[8:-1])
            if symbol == 256:
                self.assertEqual(fast[:3], (cases.TYPE, 0, 0))
                self.assertEqual(slow[7], 0xffffffff)
            else:
                self.assertEqual(fast[:3], (cases.BAD, 0, cases.LITERAL_CODE))
                self.assertEqual(slow[:3], (cases.BAD, cases.ERROR, cases.LITERAL_CODE))
                self.assertEqual(slow[7], bits.n)
        for slot in (30, 31):
            bits = inputs.token(FIXED, DIST, (), 284, 9, slot, 0)
            ((fast, _), (slow, _)), _ = decode(((), ()), [bits.case(2), bits.case(2, 2, room=0)])
            self.assertEqual(fast[:3], (cases.BAD, 0, cases.DISTANCE_CODE))
            self.assertEqual(slow[:3], (cases.BAD, cases.ERROR, cases.DISTANCE_CODE))
            self.assertEqual(slow[3:8], (236, 0, 236, 5, bits.n))

    def test_unrolled_literals_and_subtable_literal(self):
        # One 15-bit literal terminates the unroll even if its symbol
        # also fits in a byte. The reader keeps the next code in reserve.
        for n in range(3):
            w = inputs.Wire()
            for c in [65] * n + [72, 256]:
                w.symbol(inputs.DEEP_LIT, c)
            ((row, out),), stats = decode(DEEP, [w.case(3)])
            self.assertEqual(stats[f"prefix_{n}"], 1)
            self.assertEqual((row[0], row[-1]), (cases.LEN, n + 1))
            self.assertEqual(out[:row[-1]], b"A" * n + b"H")
            self.assertEqual(3 + row[8] * 8 - row[9], 10 * n + 15)

    def test_wide_copy_touching_spare(self):
        w = inputs.token(FIXED, DIST, (), 257, 0, 7, 2)
        ((row, out),), stats = decode(((), ()), [w.case(0, history=15)])
        self.assertEqual((row[-1], stats["overcopy"], stats["reads_spare"]), (3, 1, 1))
        self.assertEqual(out, cases.HISTORY[:15] + bytes([0x9d]) * 245)

    def test_job_admission_and_disjoint_modes(self):
        for bits, size, room in ((8, 15, 260), (0, 14, 260), (0, 15, 259), (0, 15, -1)):
            with self.assertRaisesRegex(ValueError, "unsafe payload"):
                cases.Case(bits, 0, bytes(size), room).request()
        stats = Counter()
        for _, l, d, jobs in inputs.groups():
            stats.update(cases.group(l, d, jobs)[2])
        self.assertEqual(sum(stats[f"slow_{k}"] for k in cases.MODES), stats["slow"])
        self.assertEqual(sum(stats[f"fast_{k}"] for k in cases.MODES[:3]), stats["fast"])
        for key in ["remaining_16", "remaining_27", "remaining_28", "short_length_subtable",
                    "short_distance_subtable", "max_distance", "full", "reads_previous_chunk"]:
            self.assertGreater(stats[key], 0)

    def test_one_byte_either_side_of_both_continuation_conditions(self):
        jobs = list(series.thresholds())
        rows, stats = decode(DEEP, jobs)
        self.assertEqual([stats[k] for k in ("fast", "rounds", "refill", "uncached_root", "exhausted")],
                         [64, 96, 32, 24, 2])
        for i, (job, (row, out)) in enumerate(zip(jobs, rows, strict=True)):
            k, cost = (5, 56) if i < 32 else (260, 50)
            twice = i % 4 >= 2
            bits = cost + (68 if twice else 0)
            self.assertEqual(row[0], cases.LEN)
            self.assertEqual(row[-1], k + (260 if twice else 0))
            self.assertEqual(8 * row[8] + job.initial - row[9], bits)
            self.assertEqual(out[:k], b"AB" + cases.HISTORY[:k - 2])
            if twice:
                self.assertEqual(out[k:k + 260], b"BA" + cases.HISTORY[k:k + 258])

    def test_window_splits_and_error_after_progress(self):
        jobs = list(series.circle())
        rows, counts = decode(((), ()), jobs)
        self.assertEqual(counts["wrapped"], 183)
        self.assertEqual(counts["continued"], 360)
        self.assertTrue(all(row[0] == cases.TYPE and out[row[-1] - 1] == 65 for row, out in rows))
        rows, counts = decode(((), ()), list(series.errors()))
        self.assertEqual(counts["multi_bad"], 64)
        self.assertEqual({r[2] for r, _ in rows}, {0, 1, 2, 3})
        self.assertTrue(all(r[-1] >= 5 for r, _ in rows))

    def test_exact_piece_and_slow_remainder(self):
        totals = Counter()
        for lit, dist, job in series.pieces():
            if job.room != 256 * 1024:
                continue
            wire = ((), ()) if lit == FIXED else (lit, dist)
            ((row, out),), stats = decode(wire, [job])
            n = row[-1]
            totals[n] += 1
            self.assertEqual(out[:n], (b"a" if job.history else b"\0") * n)
            self.assertEqual(out[n:], bytes([0x9d]) * (job.room - n))
            self.assertEqual(stats["rounds"], 1016 if job.history else 1020)
        self.assertEqual(totals, {262128: 6, 262144: 3})
