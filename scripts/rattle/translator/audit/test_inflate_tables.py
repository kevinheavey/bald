from collections import Counter
from pathlib import Path
import tempfile
import unittest

import deflate_wire as wire
import inflate_builder_source as builder
import inflate_table_cases as tables


def table(kind, seq, width=None):
    if width is None:
        width = tables.ROOT[kind]
    return tables.oracle(tables.Case(kind, seq, width), Counter())


class Builder(unittest.TestCase):
    def test_concrete_receiver_preserves_both_operands(self):
        source = "min = Ord::min(min, x); max = Ord::max(max, y);"
        self.assertEqual(builder.explicit(source), "min = usize::min(min, x); max = usize::max(max, y);")
        for updated in (source * 2, source.replace("max, y", "y, max"), source.replace("min, x", "x, min")):
            with self.assertRaises(ValueError):
                builder.explicit(updated)

    def test_strict_copy_uses_the_payload_contract(self):
        with tempfile.TemporaryDirectory() as path:
            root = Path(path)
            source = root / "src/inflate/inftrees.rs"
            source.parent.mkdir(parents=True)
            source.write_text("fn f() -> InflateTable { Ord::min(min, x); Ord::max(max, y) }")
            builder.install(root)
            self.assertFalse(source.exists())
            projected = source.with_suffix(".rt").read_text()
            self.assertEqual(projected.count("ensures built"), 1)
            self.assertIn("usize::min(min, x); usize::max(max, y)", projected)
            spec = (root / "specs/Lib.antt").read_text()
            self.assertEqual(spec.count(builder.lookup_contract()), 1)
            self.assertEqual(spec.count("abbrev pub Usable :"), 1)
            self.assertNotIn("abbrev pub Clean :", spec)


class Tables(unittest.TestCase):
    def test_every_metadata_histogram(self):
        items = list(tables.metadata())
        shapes = {tuple(sorted(x.lengths)) for x in items}
        self.assertEqual((len(items), len(shapes)), (1525, 1525))
        for lengths in shapes:
            self.assertEqual(len(lengths), 19)
            self.assertEqual(sum(1 << (7 - bits) for bits in lengths if bits), 128)

    def test_metadata_subtables_keep_the_same_rank_order(self):
        items = iter(tables.smaller_roots())
        for original in tables.metadata():
            expected = table(tables.META, original.lengths)
            lo = min(n for n in original.lengths if n)
            for bits in range(7):
                case = next(items)
                self.assertEqual((case.lengths, case.bits), (original.lengths, bits))
                result = tables.oracle(case, Counter())
                self.assertEqual((result.status, result.root), (tables.OK, max(lo, min(bits, max(case.lengths)))))
                self.assertEqual(result.work, expected.work)
                self.assertLessEqual(result.used, 128 + 64 * 19)
        self.assertIsNone(next(items, None))

    def test_tight_table_and_stable_symbol_order(self):
        for kind, seq, root, size in [(tables.META, tables.TIGHT_META, 5, 32),
                                      (tables.LIT, tables.TIGHT_LIT, 10, 1332),
                                      (tables.DIST, tables.TIGHT_DIST, 9, 592)]:
            case = table(kind, seq)
            self.assertEqual((case.status, case.root, case.used), (tables.OK, root, size))
            self.assertEqual(case.work[:len(seq)], list(range(len(seq))))
            self.assertEqual(case.work[len(seq):], [tables.PAD] * (288 - len(seq)))
            self.assertNotIn(tables.CANARY, case.cells[:size])
            self.assertEqual(case.cells[size:], [tables.CANARY] * (case.capacity - size))
        self.assertEqual(table(tables.LIT, (0, 2, 1, 0, 2)).work[:3], [2, 1, 4])

    def test_all_suffixes_of_15_bit_alphabets(self):
        for kind, seq in [(tables.LIT, tables.TIGHT_LIT), (tables.DIST, tables.TIGHT_DIST)]:
            case = table(kind, seq)
            alphabet = wire.Alphabet(seq)
            indexes = set()
            for word in range(1 << 15):
                reader = wire.Bits(word.to_bytes(2, "little"))
                symbol = alphabet.symbol(reader)
                a = word % (1 << case.root)
                indexes.add(a)
                op, n, val = case.cells[a]
                if 0 < op < 16:
                    self.assertEqual(n, case.root)
                    b = val + ((word >> n) % (1 << op))
                    indexes.add(b)
                    op, tail, val = case.cells[b]
                    n += tail
                self.assertEqual((op, n, val), tables.entry(kind, symbol, reader.pos))
            self.assertEqual(indexes, set(range(case.used)))

    def test_invalid_empty_and_single_bit(self):
        for kind in (tables.META, tables.LIT, tables.DIST):
            for seq in ((1, 1, 1), (2, 2, 2)):
                case = table(kind, seq)
                self.assertEqual(case.status, tables.INVALID)
                self.assertEqual(set(case.cells), {tables.CANARY})
                self.assertEqual(set(case.work), {tables.PAD})
            blank = table(kind, (0,) * 3)
            self.assertEqual((blank.root, blank.used, blank.cells[:2]), (1, 2, [tables.BAD, tables.BAD]))
            self.assertEqual(set(blank.work), {tables.PAD})
            single = table(kind, (0, 1))
            if kind == tables.META:
                self.assertEqual(single.status, tables.INVALID)
            else:
                self.assertEqual((single.root, single.used, single.cells[1]), (1, 2, tables.BAD))

    def test_space_is_checked_separately(self):
        seq = tuple(range(1, 16)) + (15,)
        for kind in (tables.LIT, tables.DIST):
            root = table(kind, seq, 15)
            child = table(kind, seq, 1)
            self.assertEqual((root.status, child.status), (tables.SHORT, tables.SHORT))
            self.assertEqual(set(root.cells), {tables.CANARY})
            self.assertNotEqual(child.cells[0], tables.CANARY)
            self.assertEqual(set(child.cells[1:]), {tables.CANARY})
            self.assertEqual(root.work, child.work)
            self.assertEqual(root.work[15], 15)

    def test_reserved_operations(self):
        a = table(tables.LIT, wire.FIXED, 9)
        b = table(tables.LENFIX, ())
        changed = {i for i, (x, y) in enumerate(zip(a.cells, b.cells)) if x != y}
        self.assertEqual(changed, {99, 227, 355, 483})
        self.assertEqual({a.cells[i][0] for i in changed}, {77, 202})
        self.assertEqual({b.cells[i][0] for i in changed}, {64})
        self.assertEqual(table(tables.DIST, wire.DIST, 5).cells[:32], table(tables.DISTFIX, ()).cells[:32])

    def test_bad_client_inputs(self):
        for case in [tables.Case(tables.LIT, (16,), 10), tables.Case(tables.META, (8,), 7),
                     tables.Case(tables.DIST, (1,) * 33, 9), tables.Case(tables.LIT, (1,), 256)]:
            with self.assertRaises(ValueError):
                case.request()


if __name__ == "__main__":
    unittest.main()
