"""Adversarial checks for the read-only GNU property MIR review."""
from pathlib import Path
import unittest
from unittest.mock import patch

import review_pc_metadata_properties as review


BODY = """
    bb0: {
        _1 = copy (_6.12: bool);
        _2 = const 17_usize;
        Diagnostics::warn("lib.rs:754:23: 754:30", "dir:7:8");
        switchInt(copy _1) -> [0: bb3, otherwise: bb4];
    }
}"""


def sample(line):
    return {
        name: f"fn <impl at crates/bald-args-elf/src/lib.rs:{line}:23: {line}:30>::{signature}" + BODY
        for name, signature in review.SIGNATURES.items()
    }, {"EM_X86_64": "62", "EM_RISCV": "243"}


class ReviewTests(unittest.TestCase):
    def test_headers_only(self):
        base = sample(754)
        self.assertEqual(review.compare(base, base), [])
        moves = review.compare(base, sample(753))
        self.assertEqual(len(moves), 3)
        self.assertIn("754:23: 754:30 -> 753:23: 753:30", moves[0])

    def test_mutations_with_real_header_movement(self):
        functions, constants = sample(753)
        for old, new in [
            ("src/lib.rs", "src/alt.rs"),
            ("753:23: 753:30", "753:23: 754:30"),
            ("753:23", "0:23"),
            ("753:30", "753:31"),
            ("753:30", "753:22"),
            ("753:23", "753:23:4"),
            ("impl at", "closure at"),
            ("default()", "default(_1: bool)"),
            ("_6.12", "_6.14"),
            ("copy", "move"),
            ("17_usize", "18_usize"),
            ("warn", "error"),
            ("lib.rs:754", "lib.rs:753"),
            ("dir:7:8", "dir:8:9"),
            ("0: bb3", "1: bb3"),
            ("bb3", "bb4"),
            ("_1 = copy (_6.12: bool);\n        _2 = const 17_usize;",
             "_2 = const 17_usize;\n        _1 = copy (_6.12: bool);"),
        ]:
            with self.subTest(old=old, new=new):
                self.assertIn(old, functions["cet"])
                changed = functions | {"cet": functions["cet"].replace(old, new)}
                with self.assertRaises(ValueError):
                    review.compare(sample(754), (changed, constants))

    def test_selection(self):
        old, constants = sample(754)
        new, _ = sample(753)
        for changed in [
            (dict(reversed(new.items())), constants),
            (new, constants | {"EM_RISCV": "62"}),
            (new | {"merge": old["cet"]}, constants),
        ]:
            with self.assertRaises(ValueError):
                review.compare((old, constants), changed)
        with self.assertRaises(ValueError):
            review.compare(({"merge": old["cet"]}, constants), ({"merge": new["cet"]}, constants))

    def test_both_pins_required(self):
        base, changed = sample(754), sample(753)
        pin = review.digest(base[0])
        with patch.object(review, "PINS", dict(checked=pin, unchecked=pin)):
            with patch.object(review, "read", side_effect=[base, changed, changed, changed]):
                with self.assertRaisesRegex(ValueError, "unchecked: baseline"):
                    review.review(Path("old"), Path("new"))
            with patch.object(review, "read", side_effect=[base, changed] * 2):
                report = review.review(Path("old"), Path("new"))
                self.assertEqual(report.count(review.digest(changed[0])), 2)


if __name__ == "__main__":
    unittest.main()
