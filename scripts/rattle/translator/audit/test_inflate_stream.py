"""Predict window bytes and checksums independently of the generated stream driver."""
from dataclasses import replace
from struct import unpack_from
import unittest

import adler_assembly
from deflate_wire import DIST, FIXED
from inflate_payload_cases import BAD, ERROR, LIT, PAUSE, TYPE
from inflate_payload_inputs import Wire, token
from inflate_resume_sessions import Session
from inflate_stream import CHUNKS, Corpus, stripes


def checksum(data):
    lo, hi = 1, 0
    for byte in data:
        lo = (lo + byte) % 65521
        hi = (hi + lo) % 65521
    return lo + (hi << 16)


def replies(session):
    _, data, stats = Corpus.group((), (), [session])
    end = 48 + session.window + 64
    rows = []
    for _, room in session.calls:
        digest, pos, have = unpack_from("<III", data, 36)
        written, = unpack_from("<I", data, end)
        rows.append((tuple(data[:3]), digest, pos, have, data[48:end], data[end+4:end+4+written]))
        data = data[end+4+room:]
    if data:
        raise ValueError("trailing stream response")
    return rows, stats


class LiveWindow(unittest.TestCase):
    def test_wrapped_prefix_and_zero_room(self):
        wire = Wire().symbol(FIXED, 65).symbol(FIXED, 256)
        job = replace(wire.case(0, 16), history=bytes(range(255)), prefix=b"xy")
        rows, stats = replies(Session(job, ((16, 0), (16, 0), (16, 1))))
        old = b"y" + bytes(range(1, 255)) + b"x" + b"s" * 64
        self.assertEqual(rows[0], ((LIT, PAUSE, 0), checksum(b"xy"), 1, 256, old, b""))
        self.assertEqual(rows[1], rows[0])
        self.assertEqual(rows[2], ((TYPE, PAUSE, 0), checksum(b"xyA"), 2, 256, b"yA" + old[2:], b"A"))
        self.assertEqual(stats["wrap_window"], 1)
        self.assertEqual(stats["adler_bytes"], 3)

    def test_error_after_match_still_records_output(self):
        wire = token(FIXED, DIST, (4,), 285, 0, 0, 0).symbol(FIXED, 286)
        rows, stats = replies(Session(wire.case(0, 32), ((32, 1), (32, 600))))
        status, digest, pos, have, area, body = rows[1]
        self.assertEqual(status[:2], (BAD, ERROR))
        self.assertEqual(body, b"\4" * 258)
        self.assertEqual((digest, pos, have), (checksum(b"\4" * 259), 0, 256))
        self.assertEqual(area, b"\4" * 256 + b"s" * 64)
        self.assertEqual((stats["reset_window"], stats["adler_bytes"]), (1, 259))

    def test_packed_calls_do_not_depend_on_alignment(self):
        rows, stats = replies(next(stripes()))
        output = b""
        for n, (_, digest, pos, have, area, body) in zip(CHUNKS, rows, strict=True):
            self.assertEqual(len(body), n)
            output += body
            self.assertEqual((digest, pos, have), (checksum(output), len(output), len(output)))
            self.assertEqual(area, output + b"s" * (32768 + 64 - len(output)))
            for offset in range(32):
                self.assertEqual(adler_assembly.groups(n, offset), adler_assembly.groups(n, 0))
        self.assertEqual(stats["stop_end"], 1)
        self.assertEqual(stats["adler_bytes"], sum(CHUNKS))


if __name__ == "__main__":
    unittest.main()
