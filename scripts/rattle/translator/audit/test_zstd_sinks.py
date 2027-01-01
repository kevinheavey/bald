"""Negative controls for imported byte outputs and the complete reply."""
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest

import native_compression as native
import zstd_sinks as sink


class Outputs(unittest.TestCase):
    def test_focused_sites(self):
        names = dict(compress="__demo_frame", decompress="__demo_read")
        vec = "zstd_safe::decompress(&mut out, stream)"
        record = sink.DRIVER.read_text() + vec
        edited = native.slice_calls(record, names, encode=True)
        self.assertEqual(edited.count(vec), 1)
        for name in names.values():
            self.assertEqual(edited.count(name), 1)
        for bad in [vec, record * 2, record.replace("*bytes, src", "bytes, src"),
                    record.replace("frame);", "data);"), record + names["decompress"]]:
            with self.assertRaises(ValueError):
                native.slice_calls(bad, names, encode=True)

    def test_provider(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "src").mkdir()
            record = dict(package_id="registry#zstd-safe@8.0.0", features=["std"], unit="zstd_safe", methods=[])
            original, suffix = "", ""
            for name, key in [("compress", "c" * 32), ("decompress", "d" * 32)]:
                alias = "__rattle_sink_" + key
                body = f"\n pub fn {alias} () {{ < [u8] as WriteBuf >:: write_from (ZSTD_{name} ()) }} "
                record["methods"].append(dict(file="lib.rs", source=name, source_byte=len(original) + 7,
                                              identity=key, test_identity="a" * 32, generated=alias,
                                              body_sha256=sha256(body.encode()).hexdigest()))
                original += f"pub fn {name}<D>() {{}}\n"
                suffix += body
            file, manifest = root / "src/lib.rs", root / "byte_sinks.json"
            file.write_text(original + suffix)

            def check():
                manifest.write_text(json.dumps(record))
                return native.byte_sinks(root)

            self.assertEqual(set(check()), {"compress", "decompress"})
            first, second = record["methods"]
            for place, field, value in [
                    (record, "features", ["std", "zdict_builder"]), (record, "unit", "foreign"),
                    (first, "identity", first["test_identity"]), (first, "generated", second["generated"]),
                    (second, "body_sha256", first["body_sha256"]), (second, "source", "compress"),
                    (first, "source_byte", 0), (second, "test_identity", second["identity"])]:
                old, place[field] = place[field], value
                with self.assertRaises(ValueError):
                    check()
                place[field] = old
            for changed in [original, original + suffix + suffix, original + suffix.replace("write_from", "write_to")]:
                file.write_text(changed)
                with self.assertRaises(ValueError):
                    check()

    def test_response(self):
        case = sink.Case("decoded", b"", 3, b"abc")
        reply = sink.STATUS.pack(0, 3) + b"\xa5abc" + b"\xa5" * 33
        self.assertEqual(sink.validate(None, [case], reply)["cases"], 1)
        for bad in [reply[:-1], reply + b"junk", reply.replace(b"abc", b"abd")]:
            with self.assertRaises(ValueError):
                sink.validate(None, [case], bad)
        for offset in [0, 1, sink.STATUS.size, -1]:
            changed = bytearray(reply)
            changed[offset] ^= 1
            with self.assertRaises(ValueError):
                sink.validate(None, [case], changed)


if __name__ == "__main__":
    unittest.main()
