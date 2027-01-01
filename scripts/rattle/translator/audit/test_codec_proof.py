"""Independently check the structure and coverage of the parser proof fixtures."""
from collections import Counter
import unittest

import codec_proof as proof
import codec_samples as cases
from shard_cases import MAGIC, SHARD


def boundaries(size, wire):
    """Scan all frame headers first, then compare their count with the output size."""
    widths = []
    pos = 0
    while pos < len(wire):
        start = pos
        if not wire.startswith(MAGIC, pos):
            return cases.NONE
        pos += len(MAGIC)
        while pos + 3 <= len(wire):
            flags, mid, high = wire[pos:pos + 3]
            tag = flags & 6
            if tag == 6:
                return cases.NONE
            pos += 3
            pos += 1 if tag == 2 else (flags >> 3) + (mid << 5) + (high << 13)
            if flags & 1:
                pos += 4
                break
        else:
            return cases.NONE
        if pos > len(wire):
            return cases.NONE
        widths.append(pos - start)
    return widths if size <= len(widths) * SHARD < size + SHARD else cases.NONE


class FramingChecks(unittest.TestCase):
    def test_partitions(self):
        accepted, rejected = Counter(), 0
        for size, wire, want in cases.partitions():
            self.assertEqual(boundaries(size, wire), want)
            if want == cases.NONE:
                rejected += 1
            else:
                accepted[len(want)] += 1
                self.assertEqual(sum(want), len(wire))
        self.assertEqual(set(accepted), {0, 1, 2, 3, 15, 16, 17, 65, 256, 16384})
        self.assertGreater(rejected, sum(accepted.values()))

    def test_scanner(self):
        first = MAGIC + cases.block(1, (1 << 21) - 1, True) + b"?xxxx"
        self.assertEqual(boundaries(1, first), [14])
        for i in range(len(first)):
            self.assertEqual(boundaries(1, first[:i]), cases.NONE)
        for n in (0, 1, 2, 3, 4):
            self.assertEqual(boundaries(1, first + bytes(n)), cases.NONE if n else [14])
        second = MAGIC + cases.block(0, 0, True) + b"tail"
        self.assertEqual(boundaries(SHARD + 1, first + second), [14, 13])
        self.assertEqual(boundaries(SHARD, first + second), cases.NONE)
        self.assertEqual(boundaries(2 * SHARD + 1, first + second), cases.NONE)

    def test_source(self):
        text = (proof.REPO / "crates/bald-input-decompress/src/lib.rs").read_text()
        check = proof.partition(text)
        body = check[check.index("    let count"):check.index("    Some(frames)")]
        self.assertEqual(body.count("zstd_frame_len(stream)?"), 1)
        self.assertEqual(body.count("frames.push(frame)"), 1)
        self.assertEqual(text.count(body), 1)
        self.assertIn("if !stream.is_empty()", body)
        strict = proof.annotate(check)
        self.assertIn("ensures accepted", strict)
        self.assertIn("ensures rejected", strict)
        self.assertIn(body, strict)


if __name__ == "__main__":
    unittest.main()
