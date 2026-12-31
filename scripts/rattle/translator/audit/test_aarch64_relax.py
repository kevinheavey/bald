"""Bind the packed record edits to the actual test bodies and prior exports."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

from aarch64_relax import SUITES, TESTS, client, expected
from projection import packed_client


class Relax(unittest.TestCase):
    def test_locked_test_bodies(self):
        code = client()
        self.assertEqual(expected(), b"pairs 131072 matches 124 loads 3968\n")
        self.assertNotIn(b"#[test]", code)
        for module, tests in SUITES.items():
            body = (TESTS / (module + ".rs")).read_text()
            self.assertIn(body.replace("#[test]\nfn ", "pub(super) fn ").encode(), code)
            for name in tests:
                self.assertEqual(code.count(f"{module}::{name}();".encode()), 1)

    def test_added_test_requires_review(self):
        with tempfile.TemporaryDirectory() as tmp:
            for module in SUITES:
                name = module + ".rs"
                (Path(tmp) / name).write_text((TESTS / name).read_text() + "\n#[test]\nfn extra() {}\n")
            with self.assertRaisesRegex(ValueError, "integration test coverage"):
                client(Path(tmp))

    def test_dispatch_and_packed_order(self):
        source = b"fn main() {}\n"
        exports = (b"\n#[doc(hidden)]\npub mod __bald_dispatch {\n"
                   b"pub use ::bald_aarch64_got_relax::__bald_dispatch::{"
                   b"ForwardIterator, ForwardDoubleEndedIterator};\n}\n")
        final = b"fn main() { converted(); }\n" + exports
        digest = sha256(final).hexdigest()
        flags = dict(file="main.rs", before=sha256(source + exports).hexdigest(), after=digest,
                     accesses=25, operations=dict(init=24, read=1))
        info = dict(packed=dict(sites=[flags], sha256=digest),
                    dispatch=dict(sha256=digest, concrete={}, deferred=[], files=[]))
        self.assertEqual(packed_client("aarch64_relax", info, source, final), 25)
        for change in [dict(before=sha256(source).hexdigest()), dict(operations=dict(init=25)),
                       dict(accesses=26), dict(file="different.rs")]:
            altered = deepcopy(info)
            altered["packed"]["sites"][0].update(change)
            with self.assertRaises(ValueError):
                packed_client("aarch64_relax", altered, source, final)
        altered = deepcopy(info)
        altered["dispatch"]["files"].append("extra.rs")
        with self.assertRaises(ValueError):
            packed_client("aarch64_relax", altered, source, final)
        for changed in [source, final + exports, final.replace(b"ForwardIterator", b"Other")]:
            with self.assertRaises(ValueError):
                packed_client("aarch64_relax", info, source, changed)
