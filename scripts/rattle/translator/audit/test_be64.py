"""Independent BE64 fixture, source and in-place checks."""
from dataclasses import replace
from struct import pack
import unittest
import zlib

import be64_cases as cases
from be64_files import File, Header, full, make, partial, payload
import be64_source as source
from section_cases import COMPRESSED
from shard_cases import HEADER


class BigEndian(unittest.TestCase):
    def test_header_alias_and_remainder(self):
        wire = zlib.compress(b"test")
        h = cases.modern(b"test", raw=wire, reserved=0x12345678)
        other = replace(h, name=b".debug_line", flags=COMPRESSED | 4)
        for extended in (False, True):
            f = File(make([h, other], alias={2}, extended=extended, phdrs=(cases.LOAD,)))
            result = File(full(f))
            self.assertEqual((result.name_index, result.machine, result.big, result.narrow), (3, 22, False, False))
            self.assertEqual(result.data[14], 2)
            self.assertEqual(result.data[64:120], pack("<IIQQQQQQ", *cases.LOAD))
            self.assertEqual(result.headers[1].offset, result.headers[2].offset)
            for row in result.headers[1:3]:
                self.assertEqual(row.data, pack("<IIQQ", 1, 0x12345678, 4, 8) + wire)
                self.assertEqual(result.payload(row), (1, 4, 8, wire))
            with self.assertRaises(ValueError):
                full(result)
        for n in range(24):
            self.assertEqual(payload(h.data[:n], h), h.data[:n])
        # A signed RELA addend and incomplete tail still follow the table policy.
        fields = 8, (2 << 32) + 1, -9
        record = pack(">QQq", *fields) + b"ab"
        self.assertEqual(payload(record, replace(h, kind=4)), pack("<QQq", *fields) + b"ab")

    def test_partial(self):
        h = cases.modern(b"body", name=b".gnu.warning.x")
        untouched = Header(b".text", 1, 6, b"code")
        f = File(make([h, h, untouched], alias={2}, kind=3, extended=True))
        separate = File(partial(f, {1, 2}))
        shared = File(partial(f, {1, 2}, {2: 1}))
        self.assertNotEqual(separate.headers[1].offset, separate.headers[2].offset)
        self.assertEqual(shared.headers[1].offset, shared.headers[2].offset)
        for result in (separate, shared):
            self.assertEqual(result.headers[1].data[24:], h.data[24:])
            self.assertEqual((result.headers[3].offset, result.headers[3].size), (0, 0))
            self.assertEqual(result.names, f.names)
        for wrong in ({1: 2}, {3: 1}):
            with self.assertRaises(ValueError):
                partial(f, {1, 2, 3}, wrong)
        with self.assertRaises(ValueError):
            full(f)

    def test_in_place(self):
        records = list(cases.with_in_place(cases.invalid()))
        changed = [c for c in records if c.op == 24 and c.first]
        untouched = [c for c in records if c.op == 24 and not c.first]
        self.assertEqual((len(records), len(changed), len(untouched)), (124, 24, 20))
        self.assertEqual(len({c.name for c in records}), len(records))
        for c in changed + untouched:
            header = HEADER.pack(0, c.first, 0)
            c.validate(header, c.plain)
            self.assertEqual(c.wire == c.plain, not c.first)
            with self.assertRaises(ValueError):
                c.validate(header, c.plain + b"X")
            with self.assertRaises(ValueError):
                c.validate(HEADER.pack(0, int(not c.first), 0), c.plain)

    def test_projection(self):
        cargo, control, guest = source.sources()
        for marker in ("bald_input_be64::transcode", "bald_input_be64::InPlace", "bald_input_be64::summary"):
            self.assertIn(marker, cargo)
        for src in (control, guest):
            for marker in ("fn swap_image(", "fn swaps(", "pub struct InPlace", "buf.get_mut(..len)",
                           "fn partial<const DEDUP: bool>", "plan.phdrs.is_some()", "plan.machine != EM_PPC64"):
                self.assertIn(marker, src)
            self.assertEqual(src.count("partial::<true>(par, plan, data, keep)"), 2)
            self.assertNotIn("LinkStorage::", src)
        raw, remainder = source.project(False).split("pub fn transcode(")
        self.assertNotIn("__bald_load_integer", raw)
        self.assertIn(source.project(True), guest)
        self.assertEqual(source.packed(raw) + "pub fn transcode(" + remainder, source.project(True))
        for wrong in [raw + "h.sh_size;", raw.replace("sh_offset = offset;", "sh_offset = 0;"),
                      raw.replace("sh_size = 0;", "sh_size = 1;"), raw.replace("sh_size = 0;", "sh_name = 0;")]:
            with self.assertRaises(ValueError):
                source.packed(wrong)


if __name__ == "__main__":
    unittest.main()
