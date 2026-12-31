"""The execution and source controls must both reject a weakened codec."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import shutil
import tempfile
import unittest

import cache_codec as codec


def sample():
    source = (codec.SOURCE / "lib.rs").read_bytes()
    bounds = []
    for name in ("count", "list"):
        key = "bald_cache_codec::{impl#1}::" + name + "@1"
        at = source.index(name.encode() + b"<const MIN_RECORD_LEN")
        bounds.append(dict(function=key, byte=at, parameter="MIN_RECORD_LEN"))
    marker = "__Width" + sha256(bounds[0]["function"].encode()).hexdigest()[:10]
    entry = dict(bounds=bounds, marker=marker, provider="bald_cache_codec", source="lib.rs",
                 selected_widths=[8], additional_test_widths=[12, 13], checked=["library", "test"],
                 classification="application subset", validated=True, rule="positive const parameter")
    body = source.decode()
    clause = f" where crate::{marker}<MIN_RECORD_LEN>: crate::{marker}Bound "
    for result in ("Option<usize>", "Option<Vec<T>>"):
        start = body.index(result, bounds[0]["byte"])
        brace = body.index("{", start)
        body = body[:brace] + clause + body[brace:]
    body = body.replace('const { NonZeroUsize::new(MIN_RECORD_LEN).expect("records require at least one byte") }',
                        f"<crate::{marker}<MIN_RECORD_LEN> as crate::{marker}Bound>::VALUE")
    body += f"\n#[doc(hidden)] pub struct {marker}<const N: usize>;\n"
    body += f"#[doc(hidden)] pub trait {marker}Bound {{ const VALUE: ::core::num::NonZeroUsize; }}\n"
    for width in [8, 12, 13]:
        body += (f"impl {marker}Bound for {marker}<{width}> {{ const VALUE: ::core::num::NonZeroUsize = "
                 f"match ::core::num::NonZeroUsize::new({width}) {{ ::core::option::Option::Some(value) => value, "
                 '::core::option::Option::None => ::core::panic!("{}", "records require at least one byte"), }; }\n')
    return entry, body


class Codec(unittest.TestCase):
    def test_source(self):
        entry, data = sample()
        self.assertEqual(codec.inventory(entry, data), [8, 12, 13])
        for key, value in [("selected_widths", []), ("selected_widths", [8, 12]),
                           ("additional_test_widths", [13, 12]), ("selected_widths", [0, 8]),
                           ("selected_widths", [True, 8]), ("validated", False), ("marker", "__Other")]:
            with self.subTest(key=key, value=value), self.assertRaises(ValueError):
                codec.inventory(dict(entry, **{key: value}), data)
        for field, value in [("function", "other::count@1"), ("byte", 12), ("parameter", "LIMIT")]:
            bad = deepcopy(entry)
            bad["bounds"][0][field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                codec.inventory(bad, data)
        for old, new in [("::new(8)", "::new(1)"), ("=> value,", "=> other,"),
                         ("Bound>::VALUE", "Bound>::OTHER"), ("(n <=", "(n <"),
                         ("where crate::", "where other::")]:
            self.assertIn(old, data)
            with self.subTest(old=old), self.assertRaises(ValueError):
                codec.inventory(entry, data.replace(old, new, 1))

    def test_projection(self):
        _, source = sample()
        with tempfile.TemporaryDirectory() as tmp:
            staged = Path(tmp) / "src"
            shutil.copytree(codec.SOURCE, staged)
            helper = b"\n#[inline(always)] const fn __sz() {}\n"
            original = source.encode()
            at = original.index(b"size_of_val(")
            change = dict(fixed_width=True, helper_sha256=sha256(helper).hexdigest(),
                          sites=[dict(byte=at, operation="bytes", file="lib.rs")])
            root = staged / "lib.rs"
            root.write_bytes(original)
            digest = codec.tree_hash(staged)
            root.write_bytes(original[:at] + b"crate::__sz" + original[at + len("size_of_val"):] + helper)
            self.assertEqual(codec.projection(codec.SOURCE, staged, change), (original, digest))
            with self.assertRaises(ValueError):
                codec.projection(codec.SOURCE, staged, dict(change, helper_sha256="0" * 64))
            (staged / "indices.rs").write_bytes(b"// unrelated edit")
            with self.assertRaises(ValueError):
                codec.projection(codec.SOURCE, staged, change)

    def test_cases(self):
        out = "tests 7 3\nwidth 8 574 228\nwidth 12 826 336\n"
        out += "".join(f"checksum {n} {n + 1}\n" for n in codec.LENGTHS)
        self.assertEqual(codec.rows(out.encode(), [8, 12]),
                         dict(count_and_list=1400, accepted=564, rejected=836, checksums=25, upstream_tests=10))
        for bad in [out[1:], out.replace("574", "573"), out.replace("228", "229"),
                    out.replace("width 12", "width 8"), out.replace("checksum 0 1", "checksum 0 -1"),
                    out.replace("checksum 0 1", f"checksum 0 {1 << 64}"),
                    out.replace("checksum 0 1", "checksum 0 01"), out.rsplit("\n", 2)[0], out + "extra\n"]:
            with self.assertRaises(ValueError):
                codec.rows(bad.encode(), [8, 12])

    def test_template(self):
        for widths in [[], [8, 8], [8, 0], [False], [4097]]:
            with self.assertRaises(ValueError):
                codec.client(widths)
        data = codec.client([8, 12])
        self.assertIn(b"widths!(8,12)", data)
        self.assertNotIn(b"/*LENGTHS*/", data)
        self.assertNotIn(b"#[test]", data)


if __name__ == "__main__":
    unittest.main()
