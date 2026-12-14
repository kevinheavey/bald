"""Keep the shared-library soak sensitive to broken forwarding entries."""
import struct
from types import SimpleNamespace
import unittest

from incremental_elf_oracle import Mismatch, _export_size


class ForwardedExport(unittest.TestCase):
    def size(self, code, *, size=None, target=0x800):
        elf = SimpleNamespace(machine=62, data=code, sections=[
            {}, dict(type=1, offset=0, addr=0x1000, size=len(code))])
        symbol = dict(name="g1", type=2, shndx=1, value=0x1000,
                      size=len(code) if size is None else size)
        return _export_size(elf, symbol, {"g1": dict(value=target, size=33)})

    def test_jump_must_cover_the_whole_entry_and_reach_the_body(self):
        for prefix in (b"", b"\xf3\x0f\x1e\xfa"):
            code = prefix + b"\xe9" + struct.pack("<i", 0x800 - (0x1000 + len(prefix) + 5))
            self.assertEqual(self.size(code), 33)
            with self.assertRaises(Mismatch):
                self.size(code, target=0x801)
            with self.assertRaises(Mismatch):
                self.size(code, size=len(code) + 1)
            with self.assertRaises(Mismatch):
                self.size(b"\x90" + code[1:])

    def test_direct_export_keeps_its_dynamic_size(self):
        self.assertEqual(self.size(b"\x90" * 9, target=0x1000), 9)


if __name__ == "__main__":
    unittest.main()
