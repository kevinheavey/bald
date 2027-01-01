"""Negative controls for shard geometry, extraction and the Rust oracle."""
from dataclasses import replace
import struct
import unittest
import zlib

import shard_cases as cases
import shard_encoding as encoding
import shard_release


class Comparisons(unittest.TestCase):
    def test_full_and_cancelled_iterations(self):
        n = 2 * cases.SHARD + 7
        case = cases.Case("test", 0, 1, n, b"", jobs="complete")
        self.assertEqual(case.trace(f"7 2 3 {n} 3"), 2)
        self.assertEqual(case.trace(f"8 1 3 {n} 3"), 1)
        rejected = replace(case, jobs="reject")
        # Failed jobs can include or exclude the short last chunk.
        self.assertEqual(rejected.trace(f"3 2 2 {cases.SHARD + 7} 1"), 2)
        self.assertEqual(rejected.trace(f"3 2 2 {2 * cases.SHARD} 0"), 2)
        self.assertEqual(rejected.trace("4 1 1 7 0"), 1)
        for record in (f"0 0 3 {n} 3", f"19 2 3 {n} 3", f"3 3 3 {n} 3", f"7 2 3 {n} 2",
                       f"7 2 3 {n-1} 3", f"7 2 2 {n} 2", f"7 2 3 {n} 4", "4 1 1 7 1"):
            with self.assertRaises(ValueError):
                case.trace(record)
        for record in ("4 1 1 7 1", "4 1 1 8 0", "1 1 1 7 -1", f"3 2 2 {n} 1"):
            with self.assertRaises(ValueError):
                rejected.trace(record)
        gated = replace(case, jobs="none")
        self.assertEqual(gated.trace("0 0 0 0 0"), 0)
        with self.assertRaisesRegex(ValueError, "unexpected scheduling"):
            gated.trace(f"7 2 3 {n} 3")

    def test_diagnostics_include_storage_kind(self):
        case = cases.Case("test", 8, 1, 7, b"", code=cases.MISSING, message="short header")
        good = cases.HEADER.pack(cases.MISSING, 0, 0) + b"short header"
        case.validate(good, b"")
        for header in (bytes([cases.LITERAL]) + good[1:], good[:-1], good + b"x", cases.flip(good, 1)):
            with self.assertRaisesRegex(ValueError, "reply"):
                case.validate(header, b"")
        with self.assertRaisesRegex(ValueError, "output"):
            case.validate(good, b"x")
        with self.assertRaisesRegex(ValueError, "reply"):
            replace(case, message="*").validate(good[:cases.HEADER.size], b"")

    def test_concatenated_member_cursors(self):
        wire = zlib.compress(b"abc")
        case = cases.Case("test", 5, 1, 4, wire * 2, b"abc", first=len(wire), second=3)
        reply = cases.HEADER.pack(0, len(wire), 3)
        case.validate(reply, b"abc\xa7")
        for count in (len(wire) - 1, len(wire) * 2):
            with self.assertRaisesRegex(ValueError, "reply"):
                case.validate(cases.HEADER.pack(0, count, 3), b"abc\xa7")
        for out in (b"abc", b"abcde", b"xbc\xa7"):
            with self.assertRaisesRegex(ValueError, "member"):
                case.validate(reply, out)

    def test_false_boundary_and_cross_piece_history(self):
        plain = cases.sample(2 * cases.SHARD + 1)
        stored = zlib.compress(plain, 0)
        wire, altered = cases.false_marker(stored, plain)
        self.assertEqual(zlib.decompress(wire), altered)
        self.assertEqual(altered[313:317], cases.MARKER)
        self.assertNotEqual(stored[-4:], wire[-4:])
        joined, expected = cases.linked(plain)
        self.assertEqual(zlib.decompress(joined), expected)
        second = joined[2:-4].split(cases.MARKER, 1)[1]
        with self.assertRaises(zlib.error):
            zlib.decompressobj(-15).decompress(second)

    def test_level_zero_exact_boundary(self):
        raw = cases.sample(encoding.BLOCK)
        full = struct.pack("<BHH", 0, len(raw), 65535 - len(raw)) + raw
        empty = b"\x01" + cases.MARKER
        final = full + empty
        encoding.stored_blocks(final, True, raw)
        encoding.stored_blocks(full + b"\x00" + cases.MARKER, False, raw)
        trailer = zlib.adler32(raw).to_bytes(4, "big")
        wire = b"\x78\x01" + final + trailer
        encoding.member(wire, raw, 0)
        for wrong in (cases.flip(final, 0), cases.flip(final, 1), cases.flip(final, 4),
                      cases.flip(final, 9), cases.flip(final, -5), final + empty, full):
            with self.assertRaises((ValueError, struct.error)):
                encoding.stored_blocks(wrong, True, raw)
        for wrong in (cases.flip(wire), cases.flip(wire, 1), wire + wire):
            with self.assertRaises((ValueError, zlib.error)):
                encoding.member(wrong, raw, 0)

    def test_independent_debug_encoder_boundaries(self):
        # A literal marker at the end of a stored shard, immediately
        # before the empty sync-flush block.
        block = encoding.BLOCK
        text = cases.sample(cases.SHARD - 4) + cases.MARKER
        chunks = [text[i:i+block] for i in range(0, len(text), block)] + [b"", b"tail"]
        body = b"".join(struct.pack("<BHH", i + 1 == len(chunks), len(x), 65535 - len(x)) + x
                        for i, x in enumerate(chunks))
        raw = text + b"tail"
        wire = b"\x78\x01" + body + zlib.adler32(raw).to_bytes(4, "big")
        encoding.member(wire, raw, 0)
        raw = cases.MARKER * 21 + cases.sample(cases.SHARD + 731)
        parts = []
        for i in range(0, len(raw), cases.SHARD):
            encoder = zlib.compressobj(1, wbits=-15)
            flush = zlib.Z_FINISH if i + cases.SHARD >= len(raw) else zlib.Z_SYNC_FLUSH
            parts.append(encoder.compress(raw[i:i+cases.SHARD]) + encoder.flush(flush))
        wire = b"\x78\x01" + b"".join(parts) + zlib.adler32(raw).to_bytes(4, "big")
        encoding.member(wire, raw, 1)
        self.assertEqual(zlib.decompress(wire), raw)
        for level in (2, 6, 9):
            with self.assertRaisesRegex(ValueError, "level"):
                encoding.member(wire, raw, level)
        joined, linked = cases.linked(cases.sample(2 * cases.SHARD + 1))
        self.assertEqual(zlib.decompress(joined), linked)
        with self.assertRaises(zlib.error):
            encoding.member(joined, linked, 1)

    def test_empty_zstd_frame(self):
        frames = cases.Frames()
        frame = bytes.fromhex("28 b5 2f fd 04 38 01 00 00 99 e9 d8 51")
        self.assertEqual(frames.split(frame, b""), [frame])
        for wrong in (b"", frame[:-1], cases.flip(frame), frame + frame):
            with self.assertRaises(ValueError):
                frames.split(wrong, b"")

    def test_endian_words_and_flags(self):
        case = cases.Case("big", 9, 2, 0x12345, struct.pack(">III", 2, 0x12345, 8), flags=cases.BIG)
        request = case.request()
        self.assertEqual(cases.REQUEST.unpack_from(request), (9, 32, 4, 0, 2, 0x12345, 1, 0, 0))
        self.assertEqual(request[40:], bytes.fromhex("00000002 00012345 00000008"))
        self.assertNotEqual(request[40:], struct.pack("<III", 2, 0x12345, 8))

    def test_window_descriptor_and_rle_blocks(self):
        size = 128 << 10
        header = bytes.fromhex("28 b5 2f fd 00 69")
        self.assertEqual(cases.rle_frame(size + 2, 105), header + bytes.fromhex("02 00 10 41 13 00 00 41"))

    def test_only_final_in_a_closed_projection(self):
        impls = "\n".join("impl ByteOrder for Order<" + arg + "> {\nconst A: u8 = 0; const B: u8 = 1;\n}"
                          for arg in ("true", "false"))
        methods = "".join(f"\n    fn {m}<T: Int>() {{}}" for m in ("get", "put", "get_at", "put_at", "read"))
        actual = shard_release.final_accessors(impls + methods)
        self.assertEqual(actual.count("final fn"), 5)
        self.assertEqual(actual.replace("final fn", "fn"), impls + methods)
        for changed in (impls.replace("const A", "fn f() {} const A"), impls + "\nimpl ByteOrder for Other {}",
                        impls + methods):
            with self.assertRaises(ValueError):
                shard_release.final_accessors(changed + methods)

    def test_only_concrete_integer_slice_conversions(self):
        raw = (shard_release.REPO / "crates/bald-binary-read/src/endian.rs").read_text().split("#[cfg(test)]")[0]
        rewritten = shard_release.concrete_integers(raw)
        self.assertEqual(rewritten.count("T::bytes_from("), 3)
        self.assertEqual(rewritten.count("try_into().ok()"), 1)
        self.assertIn("for<'a> TryFrom<&'a [u8]>", rewritten)
        self.assertIn("T::bytes_from(data.get(at..at.checked_add(T::SIZE)?)?)?", rewritten)
        self.assertIn("T::bytes_from(&b[at..at + T::SIZE])", rewritten)
        for changed in (raw.replace("i64);", "i64, i128);"), raw.replace("..T::SIZE]", "..4]"),
                        raw + "impl Int for Other {}", rewritten):
            with self.assertRaises(ValueError):
                shard_release.concrete_integers(changed)


if __name__ == "__main__":
    unittest.main()
