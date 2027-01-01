"""Reject drift in the mapped, deferred and grouped section comparisons."""
from dataclasses import replace
from pathlib import Path
from struct import pack
import unittest

import section_cases as cases
import section_source
from shard_cases import HEADER, SHARD
from shard_release import CASE, REPO


class SectionChecks(unittest.TestCase):
    def test_deferred_error_is_cached(self):
        ready = cases.Section(b".stab", b"abc", expect=b"abc", logical=3, alignment=4)
        pending = cases.modern(b".debug_info", b"de", pending=True)
        fault = replace(pending, expect="incorrect")
        s = [ready, fault, pending]
        case = cases.object_case("lazy", s, flags=cases.REWRITE | cases.DEFER)
        reply = HEADER.pack(0, 3, 3)
        expected = (pack("<BQQ", 1, 3, 4) + b"abc"
                    + pack("<BQQQ", 3, 2, 8, 9) + b"incorrect"
                    + pack("<BQQ", 2, 2, 8) + b"de"
                    + pack("<5I", 2, 1, 2, 1, 1))
        case.validate(reply, expected)
        for pos in (0, 1, 9, 20, 37, 46, len(expected) - 1):
            with self.assertRaises(ValueError):
                case.validate(reply, expected[:pos] + bytes([expected[pos] ^ 1]) + expected[pos+1:])
        self.assertEqual(case.trace(b"0 0 0 0 0 2\n0 0 0 0 0\n"), 0)
        for count in (0, 1, 3, 4):
            with self.assertRaises(ValueError):
                case.trace(f"0 0 0 0 0 {count}\n0 0 0 0 0\n")
        disabled = cases.object_case("disabled", s, flags=cases.DEFER)
        disabled.validate(HEADER.pack(0, 0, 0), b"")
        with self.assertRaises(ValueError):
            disabled.validate(reply, expected)

    def test_section_groups_order_and_nested_counts(self):
        plain = cases.Section(b".text")
        large = cases.Section(b".debug_info", flags=cases.COMPRESSED, span=SHARD, expect=b"")
        small = replace(large, span=SHARD - 1)
        n = 2 * SHARD + 5
        case = cases.object_case("groups", [plain, large, small, large, large, plain],
                                 length=2 << 20, inner=(n, n))
        bounds = "0 3\n3 4\n4 6\n"
        log = f"{bounds}15 3 6 15 4 0\n15 4 6 {2*n} 6\n"
        self.assertEqual(case.trace(log), 3)
        self.assertEqual(case.trace(log.replace("15 3", "3 3")), 2)
        for wrong in (log.replace("0 3", "0 2"), log.replace(bounds, ""), log.replace("4 6\n", "4 5\n"),
                      log.replace("15 4 0", "15 5 0"), log.replace("6 15", "5 15"),
                      log.replace("6 15", "6 16"), log.replace(str(2*n), str(2*n-1)),
                      log.replace("15 4 6", "16 4 6"), log[:-2] + "5\n"):
            with self.assertRaises(ValueError):
                case.trace(wrong)

    def test_complete_error_chain(self):
        message = cases.context(".debug_str", "invalid or truncated zlib stream")
        case = cases.object_case("failure", [], error=message)
        parts = message.encode().splitlines()
        header = HEADER.pack(6, 2, 0)
        case.validate(header + message.encode(), b"")
        for wrong in (header + b"\n".join(reversed(parts)), header + parts[0],
                      HEADER.pack(6, 1, 0) + message.encode(), header + parts[1]):
            with self.assertRaises(ValueError):
                case.validate(wrong, b"")

    def test_projection_boundaries(self):
        elf = (REPO / "crates/bald-elf-types/src/lib.rs").read_text()
        source = section_source.parser(REPO, elf)
        self.assertIn("stream.decode_eager(par)?", source)
        self.assertIn(".filter_map_par(|par, index| rewrite(par, index).transpose())", source)
        self.assertIn("decoded: bald_par::Once<Result<Vec<u8>, String>>", source)
        self.assertIn("if overlap && result.is_err()", source)
        adapter = section_source.adapter((CASE / "main.rt").read_text(), REPO)
        self.assertIn("let _section = rayon::BlockingSection::enter();", adapter)
        with self.assertRaises(ValueError):
            section_source.checked(Path(__file__), section_source.PAR)
        with self.assertRaises(ValueError):
            section_source.adapter("mod bald_par {" * 2, REPO)
        with self.assertRaises(ValueError):
            section_source.parser(REPO, elf.replace("SHF_ALLOC", "ALLOC"))


if __name__ == "__main__":
    unittest.main()
