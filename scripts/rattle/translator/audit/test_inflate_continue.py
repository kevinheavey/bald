"""Keep pending symbols, fast call boundaries and partial copies observable."""
from struct import Struct
import unittest

from deflate_wire import DIST, FIXED
import inflate_continue_cases as cases
import inflate_payload_cases as raw
from inflate_payload_inputs import token
import inflate_sweep_inputs as sweeps

STATUS = Struct("<BBB6IBQI")


def inspect(job, l=(), d=()):
    _, data, stats = cases.group(l, d, [job])
    if len(data) != STATUS.size + job.room:
        raise ValueError("record boundary")
    return STATUS.unpack_from(data), data[STATUS.size:], stats


class Continue(unittest.TestCase):
    def test_dispatch_retains_only_slow_match_fields(self):
        # The prefix and distance two consume exactly 260 bytes of output.
        # The next literal is pending even when all the output is full.
        for i, job in enumerate(cases.probes()):
            status, data, counts = inspect(job)
            fast = i % 4 == 3
            self.assertEqual(counts["fast_to_slow"], int(fast))
            self.assertEqual(data, (bytes([0, 1]) * 130)[:job.room])
            if job.room == 259:
                self.assertEqual(status[:8], (raw.MATCH, raw.PAUSE, 0, 1, 2, 258, 0, 13))
            else:
                fields = (0, 0) if fast else (2, 258)
                self.assertEqual(status[:8], (raw.LIT, raw.PAUSE, 0, 67, *fields, 0, 8))
            consumed, bits, hold, written = status[8:]
            used = 29 if job.room == 259 else 37
            self.assertEqual(consumed * 8 + job.initial - bits, used)
            self.assertEqual(written, job.room)
            self.assertLess(hold, 1 << bits)

    def test_pause_precedes_too_far_check(self):
        wire = token(FIXED, DIST, (), 285, 0, 0, 0)
        for room, head in ((0, (raw.MATCH, raw.PAUSE, 0)), (1, (raw.BAD, raw.ERROR, raw.TOO_FAR)),
                           (259, (raw.BAD, raw.ERROR, raw.TOO_FAR)), (260, (raw.BAD, raw.CONTINUE, raw.TOO_FAR))):
            status, data, _ = inspect(wire.case(0, 15, room=room))
            self.assertEqual(status[:3], head)
            self.assertEqual(status[8:10], (2, 3))
            self.assertEqual(status[-1], 0)
            self.assertEqual(data, bytes([0x9d]) * room)

    def test_previous_fields_across_partial_inputs(self):
        wire = token(FIXED, DIST, (19,), 281, 0, 0, 0)
        wire.symbol(FIXED, 61).symbol(FIXED, 286)
        rows = [inspect(wire.case(0, n, room=259))[0] for n in range(7)]
        self.assertEqual([row[0] for row in rows],
                         [raw.LEN, raw.LEN, raw.LEN_EXT, raw.DISTANCE, raw.LEN, raw.LEN, raw.BAD])
        self.assertEqual([row[-1] for row in rows], [0, 1, 1, 1, 132, 133, 133])
        self.assertEqual(rows[3][3:8], (131, 0, 131, 5, 13))
        self.assertEqual(rows[5][3:8], (61, 1, 131, 0, 0))
        self.assertEqual(rows[6][1:8], (raw.ERROR, raw.LITERAL_CODE, 0, 1, 131, 0, 8))

    def test_no_distance_needs_a_bit_before_failure(self):
        lengths = (0,) * 256 + (1, 1)
        for bits in (1, 2):
            job = raw.Case(bits, 1, b"", 3)
            status, data, _ = inspect(job, lengths, (0,))
            head = (raw.DISTANCE, raw.PAUSE, 0) if bits == 1 else (raw.BAD, raw.ERROR, raw.DISTANCE_CODE)
            self.assertEqual(status[:3], head)
            self.assertEqual(status[7:10], (bits, 0, 0))
            self.assertEqual(data, bytes([0x9d]) * 3)

    def test_piece_boundary_ends_mid_match_or_on_end(self):
        for _, _, job in list(sweeps.pieces())[:3]:
            status, data, counts = inspect(job)
            self.assertEqual(status[-1], 256 * 1024)
            self.assertEqual(counts["fast_to_slow"], 1)
            if job.history:
                self.assertEqual(counts["rounds"], 1016)
                self.assertEqual(status[:8], (raw.MATCH, raw.PAUSE, 0, 242, 1, 258, 0, 13))
                self.assertEqual(data, b"a" * (256 * 1024))
            else:
                self.assertEqual(status[:3], (raw.TYPE, raw.CONTINUE, 0))
                self.assertEqual(status[7], 0xffffffff)
                self.assertEqual(data, bytes(256 * 1024))


if __name__ == "__main__":
    unittest.main()
