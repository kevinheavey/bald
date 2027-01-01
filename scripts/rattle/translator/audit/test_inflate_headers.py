"""Independent witnesses for the dynamic DEFLATE header comparisons."""
from collections import Counter
from struct import pack
import unittest

import codec_verdict
import deflate_wire as wire
import inflate_header_cases as cases
import inflate_header_members as members
import inflate_table_cases as tables


def peek(data, n):
    return cases.parse(data[:n], Counter())


class Headers(unittest.TestCase):
    def test_same_maxima_from_explicit_and_run_length_coded_headers(self):
        a = members.maximum(False)
        b = members.maximum(True)
        self.assertEqual(a.data, b.data)
        self.assertEqual(a.seed, b.seed)
        self.assertEqual(len(a.seed), 32768)
        self.assertEqual(len(a.data), 3958)
        self.assertEqual(a.state.built, b.state.built)
        for item, end in ((a, (170, 6, 26)), (b, (66, 1, 0))):
            h = item.state
            self.assertEqual((h.nlen, h.ndist, h.ncode, h.have), (286, 30, 19, 316))
            self.assertEqual((h.used, h.bits, h.word), end)
            self.assertEqual(h.roots, (10, 9, 2, 3))
            self.assertEqual([t.used for t in h.built], [32, 1332, 592])
            self.assertEqual(h.lens, [*tables.TIGHT_LIT, *tables.TIGHT_DIST] + [0] * 4)
            self.assertEqual(peek(item.raw + b"extra", h.used), h)
            self.assertEqual(peek(item.raw + b"extra", 4096), h)
            self.assertEqual(len(h.tables), 4 * (1332 * 2 + 592))
            self.assertEqual(peek(item.raw, h.used - 1).phase, cases.CODELENS)

    def test_metadata_permutation_padding_and_separate_count_errors(self):
        items = [x.state for x in members.alphabets()]
        self.assertEqual({h.ncode for h in items}, set(range(5, 20)))
        self.assertEqual({h.built[0].root for h in items}, set(range(1, 8)))
        for n, h in zip(range(5, 20), items):
            self.assertEqual(h.ncode, n)
            self.assertEqual(h.lens[:257], [0] + [8] * 256)
            self.assertEqual(h.built[0].used, 2 if n == 5 else 4)
        states = [item.state for item in members.invalid() if item.message == cases.COUNTS]
        self.assertEqual([(h.nlen, h.ndist) for h in states], [(287, 1), (288, 32), (257, 31), (286, 32)])
        for h in states:
            self.assertEqual((h.ncode, h.have, h.used, h.bits), (4, 0, 3, 7))
            self.assertFalse(h.built)

    def test_all_repeat_extras_and_nonzero_crossing(self):
        ops = Counter()
        for item in members.runs():
            h = item.state
            if item.name.startswith("across"):
                self.assertEqual(h.lens[253:261], [2] * 8)
                self.assertEqual((h.nlen, h.ndist), (257, 4))
            else:
                b = wire.Bits(item.raw)
                b.pos = 17 + 3 * h.ncode
                alpha = wire.Alphabet(tables.TIGHT_META, meta=True)
                self.assertEqual(alpha.symbol(b), 0)
                symbol = alpha.symbol(b)
                n = b.read({16: 2, 17: 3, 18: 7}[symbol])
                ops[symbol, n] += 1
                self.assertEqual(h.lens[:258], [0] * 256 + [1, 0])
        self.assertEqual(ops, Counter((k, n) for k, width in ((16, 2), (17, 3), (18, 7)) for n in range(1 << width)))

    def test_no_partial_repeat_or_lost_input(self):
        item = next(members.simple())
        pending = peek(item.raw, 12)
        self.assertEqual((pending.phase, pending.waits, pending.have), (cases.CODELENS, 18, 138))
        self.assertEqual((pending.bits, pending.word), (10, 383))
        first = pack("<II", len(item.wire) - 2, 12) + item.wire[2:]
        stats = Counter()
        _, _, strict, expected = cases.one(item, 12, stats)
        self.assertEqual(strict, first)
        self.assertEqual(expected, pending.checked * 2 + item.state.checked)
        self.assertEqual((stats["calls"], stats["checked_calls"], stats["rc.-5"]), (6, 3, 1))

    def test_malformed_states_are_distinct(self):
        states = {item.name: item.state for item in members.invalid()}
        self.assertEqual({h.message for h in states.values()},
                         {cases.REPEAT, cases.LENS, cases.DISTS, cases.EOB, cases.ALPHABET, cases.COUNTS})
        for h in states.values():
            self.assertEqual(h.phase, cases.BAD)
            self.assertTrue(h.checked.endswith(h.message + b"\0"))
        # At position zero the parser reads two extra bits, but the
        # invalid repeat drops only its Huffman symbol.
        h = states["repeat-first"]
        self.assertEqual((h.used, h.have, h.bits, h.word), (11, 0, 9, 3))
        self.assertEqual(states["repeat-16-3"].have, 256)
        self.assertEqual(states["empty-metadata"].built[0].cells[:2], [tables.BAD] * 2)
        self.assertEqual(states["empty-metadata"].message, cases.EOB)
        self.assertEqual(len(states["over"].built), 0)
        self.assertEqual(len(states["many-lens"].built), 1)
        self.assertEqual(len(states["many-dist"].built), 2)

    def test_mutation_must_fail_in_both_proofs(self):
        def failure(target, a, b):
            return (f"ERROR: checking: Checking the theorem of {target} failed: (Exit 1): "
                    f"executing RattleTheorem command\nerror: {a}\nerror: {b}\nfound 2 errors\n")

        expected = {"//a:a", "//a:a.tests"}
        valid = failure("//a:a", "symptom", "symptom") + failure("//a:a.tests", "symptom", "symptom")
        self.assertTrue(codec_verdict.rejected(valid, expected, ("symptom", "symptom")))
        self.assertFalse(codec_verdict.rejected(valid, expected, "symptom"))
        skew = failure("//a:a", "symptom", "symptom") + failure("//a:a.tests", "other", "other")
        self.assertFalse(codec_verdict.rejected(skew, expected, ("symptom", "other")))
        self.assertFalse(codec_verdict.rejected("", expected, "symptom"))


if __name__ == "__main__":
    unittest.main()
