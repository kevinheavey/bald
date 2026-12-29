"""Focused layout controls for the production GNU parser projections."""
import unittest

from driver_pe_projection import ROOT, SLOTS, TYPES, slots


class PeProjection(unittest.TestCase):
    source = (ROOT / "crates/bald-args-pe/src/lib.rs").read_text()

    def test_unrelated_insertions(self):
        for before in ("msvc_bc26", "machine", "no_default_libraries", "lld_link"):
            with self.subTest(before=before):
                field = f"pub {before}:"
                shifted = self.source.replace(field, f"pub unrelated: bool,\n    {field}")
                self.assertEqual(slots(shifted), {
                    name: index + (index >= SLOTS[before]) for name, index in SLOTS.items()
                })

    def test_wrong_types(self):
        for name, ty in TYPES.items():
            with self.subTest(name=name), self.assertRaises(ValueError):
                slots(self.source.replace(f"pub {name}: {ty},", f"pub {name}: u8,"))

    def test_unaccounted_fields(self):
        for extra in ("#[cfg(windows)]\n    pub extra: bool,", "pub extra: bool, hidden: bool,"):
            with self.subTest(extra=extra), self.assertRaises(ValueError):
                slots(self.source.replace("pub lld_link:", extra + "\n    pub lld_link:"))


if __name__ == "__main__":
    unittest.main()
