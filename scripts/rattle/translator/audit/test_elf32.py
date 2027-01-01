"""Independent controls for fixture shape, policy, relocation and image checks."""
from dataclasses import replace
from struct import pack, unpack_from
import unittest
import zlib

import elf32_cases as cases
from elf32_files import File, Header, COMPRESSED, PROGBITS, REL, RELA, make32, require
import elf32_source as source
from shard_cases import HEADER
from shard_release import REPO


class ElfChecks(unittest.TestCase):
    def test_byte_order_and_header_limits(self):
        for big in (False, True):
            order = ">" if big else "<"
            wire = zlib.compress(b"abc")
            target = Header(b".debug_info", PROGBITS, COMPRESSED, pack(order + "III", 1, 3, 32) + wire)
            tail = Header(b".zdebug_line", PROGBITS, 0, b"ZLIB" + (3).to_bytes(8, "big") + wire, 16)
            for extended in (False, True):
                image = make32(40, [target, tail], big=big, extended=extended)
                obj = File(image)
                self.assertEqual((obj.big, obj.name_index, obj.narrow), (big, 3, True))
                self.assertEqual(obj.payload(obj.headers[1]), (1, 3, 32, wire))
                self.assertEqual(obj.payload(obj.headers[2]), (1, 3, 16, wire))
                for trimmed in (image[:-1], image[:54], image[:4], image[:1] + image[2:]):
                    with self.assertRaises(ValueError):
                        File(trimmed)
                with self.assertRaises(ValueError):
                    File(make32(40, [replace(target, offset=0xfffffff0)], big=big))
        for offset, n in ((-1, 1), (0, -1), (1, 1 << 64), (3, 0)):
            with self.assertRaises(ValueError):
                require(b"ab", offset, n)

    def test_minimal_widened_image(self):
        wire = zlib.compress(b"abc")
        target = Header(b".debug_info", PROGBITS, COMPRESSED, pack(">III", 1, 3, 4) + wire)
        src = make32(40, [target], big=True)
        obj = File(src)
        names = obj.names
        # Independently lay out a legal copy and mutate the stream, ELF
        # identification, alignment, section link, name and size in turn.
        ident = b"\x7fELF\x02\x01\x01\x03" + bytes(6) + b"\x02\x01"
        data = pack("<III", 1, 3, 4) + wire
        data = data.ljust(32, b"\0") + names
        data += bytes(-len(data) % 8)
        shoff = 64 + len(data)
        ehdr = pack("<16sHHIQQQIHHHHHH", ident, 1, 40, 1, 0, 0, shoff, 0, 64, 56, 0, 64, 3, 2)
        info = pack("<IIQQQQIIQQ", 1, 1, COMPRESSED, 0, 64, len(target.data), 0, 0, 1, 0)
        names = pack("<IIQQQQIIQQ", 13, 3, 0, 0, 96, len(names), 0, 0, 1, 0)
        output = ehdr + data + bytes(64) + info + names
        request = cases.image("widen", src)
        reply = HEADER.pack(0, 0, 0)
        request.validate(reply, output)
        for pos in (14, 15, 18, 64, 72, 77, 97, shoff + 64, shoff + 88, shoff + 96, shoff + 104, shoff + 112):
            with self.assertRaises(ValueError):
                request.validate(reply, output[:pos] + bytes([output[pos] ^ 1]) + output[pos+1:])
        with self.assertRaises(ValueError):
            replace(request, aliases=2).validate(reply, output)

    def test_relocation_records(self):
        target = Header(b".debug_info", PROGBITS, COMPRESSED, bytes(12))
        for big in (False, True):
            for explicit in (False, True):
                entry = (8, 2, -9) if explicit else (8, 2)
                src = File(cases.section_file(40, big, target, [entry], explicit=explicit))
                a = src.headers[2]
                self.assertEqual(a.kind, RELA if explicit else REL)
                self.assertEqual(unpack_from(src.endian + "II", a.data), (8, 258))
                expected = (8, (1 << 32) | 2, -9)
                b = replace(a, kind=RELA, stride=24, data=pack("<QQq", *expected))
                sample = cases.image("rel", src.data)
                sample.relocations(a, b, src)
                for pos in ([0, 8, 12, 16] if explicit else [0, 8, 12]):
                    data = bytearray(b.data)
                    data[pos] ^= 1
                    with self.assertRaises(ValueError):
                        sample.relocations(a, replace(b, data=data), src)
                for wrong in (replace(b, stride=12), replace(b, data=b""), replace(b, kind=REL)):
                    with self.assertRaises(ValueError):
                        sample.relocations(a, wrong, src)

    def test_word_traces(self):
        n = (1 << 20) + 8
        case = cases.image("words", b"", swapped=n)
        self.assertEqual(case.trace(f"15 4 17 {n} 17"), 4)
        for invalid in (f"15 5 17 {n} 17", f"16 1 17 {n} 17", f"15 4 16 {n} 16", f"15 4 17 {n} 16",
                        f"15 4 17 {n-1} 17", f"0 0 17 {n} 17"):
            with self.assertRaises(ValueError):
                case.trace(invalid)

    def test_source_boundaries(self):
        raw = source.projection(REPO)
        generated = source.packed(raw, REPO)
        self.assertIn("assert!(!spliced.contains(&true))", raw)
        self.assertIn("inflate::<BE>(target).unwrap_or_default()", raw)
        self.assertIn("bald_reloc_wire::widen32::<BE>", raw)
        self.assertIn("bald_elf_abi::__BaldWireI64::__bald_store_integer(addend)", generated)
        self.assertEqual(generated.count("__bald_store_integer"), 30)
        with self.assertRaises(ValueError):
            source.packed(raw.replace("r_addend: addend", "r_addend: 0"), REPO)
        with self.assertRaises(ValueError):
            source.region(raw + raw, "mod widening {", "mod bald_input_splice")
        with self.assertRaises(ValueError):
            source.add("fn main() {}", raw)


if __name__ == "__main__":
    unittest.main()
