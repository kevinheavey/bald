"""Finite State Entropy fixtures, normalization and conditional contract placement."""
from collections import Counter
from pathlib import Path
import random
import struct
from tempfile import TemporaryDirectory
import unittest

import ruzstd_fse_cases as fse
import ruzstd_fse_frames as frames
import ruzstd_fse_source as source
from ruzstd_fse_mutations import MUTATIONS


class FSE(unittest.TestCase):
    def test_short_and_long_codes(self):
        for log in range(5, 10):
            n = 1 << log
            for weight in range(1, n + 1):
                probs = [n] if weight == n else [weight, n - weight]
                wire, at = fse.encode(log, probs)
                self.assertEqual(fse.parse(wire, log, 1, Counter()), (log, probs, (at + 7) // 8, ""))
        for bad in ([], [-2, 30], [0, 31], [33], [32, 0]):
            with self.assertRaises(ValueError):
                fse.encode(5, bad)
        for bad in ([], [-2, 30], [0, 31], [33], [0] * 256 + [32]):
            with self.assertRaises(ValueError):
                list(fse.spread(5, bad))

    def test_zero_runs_and_truncation(self):
        stats = Counter()
        probs = [0] * 17 + [-1, 2, 29]
        raw, at = fse.encode(5, probs)
        n = (at + 7) // 8
        self.assertEqual(fse.parse(raw, 5, 19, stats), (5, probs, n, ""))
        self.assertEqual(stats["run3"], 5)
        self.assertEqual(stats["run1"], 1)
        for i in range(n):
            log, prefix, used, error = fse.parse(raw[:i], 5, 19, stats)
            self.assertEqual(log, 5 if i else 0)
            self.assertEqual(probs[:len(prefix)], prefix)
            self.assertEqual(used, 0)
            self.assertIn("NotEnoughRemainingBits", error)
        self.assertEqual(fse.parse(raw, 5, 18, stats), (5, probs, 0, fse.too_many(20)))

    def test_lookahead_at_byte_boundary(self):
        # A one-bit return can mean the declared bytes consumed are
        # insufficient to read the same table in isolation.
        probs = [1, 30, -1]
        raw, at = fse.encode(5, probs)
        self.assertEqual(at % 8, 0)
        size = at // 8
        self.assertEqual(fse.parse(raw, 5, 255, Counter()), (5, probs, size, ""))
        self.assertEqual(fse.parse(raw[:size], 5, 255, Counter()),
                         (5, [1, 30], 0, "NotEnoughRemainingBits { requested: 2, remaining: 1 }"))

    def test_entry_ranges_partition_next_states(self):
        rng = random.Random(71)
        for log in range(5, 10):
            n = 1 << log
            for probs in fse.samples(rng, log):
                if len(probs) > 256:
                    continue
                counts, states = Counter(), set()
                for sym, bits, first in fse.spread(log, probs):
                    counts[sym] += 1
                    self.assertLessEqual(bits, log)
                    for index in range(first, first + (1 << bits)):
                        self.assertLess(index, n)
                        self.assertNotIn((sym, index), states)
                        states.add((sym, index))
                self.assertEqual([counts[i] for i in range(len(probs))], list(map(abs, probs)))
                self.assertEqual(len(states), n * sum(p != 0 for p in probs))

    def test_reserved_and_signed_positions(self):
        entries = list(fse.spread(5, [30, -1, -1]))
        self.assertEqual(entries[-2:], [(2, 5, 0), (1, 5, 0)])
        trace = fse.stream(b"\xff", 5, entries, 1, Counter())
        self.assertEqual(trace[10:17], b"\x01" + fse.entry(entries[31]))
        self.assertEqual(struct.unpack_from("<q", trace, 17), (3,))
        self.assertEqual(trace[25:32], bytes([entries[28][0]]) + fse.entry(entries[28]))
        self.assertEqual(struct.unpack_from("<q", trace, 32), (-2,))

    def test_nested_headers(self):
        def item(body):
            raw = frames.SHARD + frames.block(len(body) << 3 | 5) + body + bytes(4)
            return 0, 4, raw, 1, b"copy"

        def literals(inputs):
            return (10 | 4 << 4 | len(inputs) << 18).to_bytes(4, "little") + inputs

        raw, _ = fse.encode(5, [1, 30, -1])
        weights = item(literals(b"\x03" + raw[:3]) + b"\x00")
        sequences = item(literals(b"\x80\x23") + b"\x80\x01\xa8" + raw[:2] * 3 + b"\x80")
        tables = list(frames.descriptions([weights, sequences]))
        self.assertEqual([t.used for t in tables], [2] * 4)
        self.assertEqual([t.limit for t in tables], [255, 35, 31, 52])
        for desc in tables:
            for n in range(2):
                wire = desc.truncate(n)
                self.assertEqual(wire[6:9], frames.block((len(wire) - 13) << 3 | 5))
                if desc.name == "weights":
                    self.assertEqual(wire[13], n)
                    self.assertEqual(int.from_bytes(wire[9:13], "little") >> 18, n + 1)
                    self.assertEqual(wire[-5], 0)
                else:
                    self.assertEqual(wire[9:-4], desc.item[2][9:desc.begin + n])
            with self.assertRaises(ValueError):
                desc.truncate(2)
        damaged = list(frames.invalid(tables, 8))
        self.assertEqual(sum("NotEnoughRemainingBits" in note for _, note in damaged), 8)
        self.assertEqual(sum("AccLogTooBig" in note for _, note in damaged), 48)
        self.assertIn("HuffmanTableError", damaged[0][1])
        self.assertIn("DecodeSequenceError", damaged[-1][1])

    def test_error_conversion_is_scoped(self):
        shared = "    fn from(val: GetBitsError) -> Self {\n        Self::GetBitsError(val)\n    }\n}\n"
        original = ("impl From<GetBitsError> for AnotherError {\n" + shared
                    + "impl From<GetBitsError> for FSETableError {\n" + shared)
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "errors.rs"
            for guards in (2, 21):
                path.write_text(original + source.forward.STD * guards)
                source.propagation(path)
                annotated = path.with_suffix(".rt").read_text()
                self.assertEqual(annotated.count(shared), 2)
                self.assertIn(original.split("impl From<GetBitsError> for FSETableError")[0], annotated)
                self.assertIn("for FSETableError {\n    ghost from_gives =", annotated)
                self.assertEqual(annotated.count("#[total]"), 1)
                self.assertNotIn(source.forward.STD, annotated)
            for invalid in (original, original + source.forward.STD * 3,
                            original.replace("FSETableError", "NewError") + source.forward.STD * 2,
                            original * 2 + source.forward.STD * 2):
                path.write_text(invalid)
                with self.assertRaises(ValueError):
                    source.propagation(path)
                self.assertEqual(path.read_text(), invalid)

    def test_spread_order_and_countdown(self):
        for n, inverse in zip((32, 64, 128, 256, 512), (7, 3, 91, 11, 363), strict=True):
            step = n // 2 + n // 8 + 3
            positions = [i * step % n for i in range(n)]
            self.assertEqual([p * inverse % n for p in positions], list(range(n)))
            measure = [n - 1 - (p * inverse + n - 1) % n for p in positions]
            self.assertEqual(measure, [0, *range(n - 1, 0, -1)])
            for b in (0, 1, n // 2 - 1, n - 1, n):
                # b ordinary slots, one symbol per reserved slot up to u8::MAX.
                if n - b > 255:
                    continue
                probs = ([b] if b else []) + [-1] * (n - b)
                rows = list(fse.spread(n.bit_length() - 1, probs))
                self.assertEqual([s for s, _, _ in rows[b:]], list(range(len(probs) - 1, int(bool(b)) - 1, -1)))
                self.assertTrue(all(width == n.bit_length() - 1 and base == 0 for _, width, base in rows[b:]))
        self.assertEqual(len(MUTATIONS), 71)
        self.assertEqual(len({(a, b) for a, b, _ in MUTATIONS}), len(MUTATIONS))

    def test_signatures_and_contracts(self):
        code = ""
        for section in (source.MODULE / "Contracts.rt.in").read_text().strip().split("\n\n"):
            name, _, param = section.splitlines()[0][3:].partition(":")
            code += f"    pub fn {name}({param}) {{\n        work();\n    }}\n"
        direct = "    pub fn build_from_probabilities() {"
        multiline = ("    pub fn build_from_probabilities(\n        &mut self,\n"
                     "        acc_log: u8,\n        probs: &[i32],\n    ) -> Result<(), FSETableError> {")
        self.assertIn(direct, code)
        code = code.replace(direct, multiline)
        annotated = source.annotate(code)
        self.assertEqual(annotated.count("total_if {"), 14)
        self.assertIn(multiline[:-2] + "\n        total_if", annotated)
        self.assertEqual(annotated.count("work();"), code.count("work();"))
        self.assertEqual(annotated.count("fn new("), 2)
        missing = code.replace("new(table", "new(aside")
        duplicate = code.replace(multiline, multiline + "\n" + direct)
        for bad in (missing, code + code, duplicate):
            with self.assertRaises(ValueError):
                source.annotate(bad)


if __name__ == "__main__":
    unittest.main()
