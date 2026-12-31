"""Refuse changes outside the two reviewed release-client rewrites."""
from copy import deepcopy
import unittest

import parallel_clients as audit

EXPORT = (b"\n#[doc(hidden)]\npub mod __bald_dispatch {\n"
          b"pub use ::rayon::__bald_dispatch::{ForwardIterator, ForwardDoubleEndedIterator};\n}\n")


def example(name):
    rule, original, replacement = audit.CHANGES[name]
    before = b"original\n" + original + b"\n"
    after = before.replace(original, replacement) + EXPORT
    site = dict(file="lib.rs", byte=before.index(original))
    if name == audit.SORT:
        site.update({"byte": before.index(b"iter_mut"), "from": "iter_mut", "to": "into_iter",
                     "terminal": "rayon::iter::IntoParallelIterator::into_par_iter",
                     "route": "/".join(f"DefPathHash(Fingerprint(100, {i}))" for i in range(4))})
    else:
        site["field"] = "kept.keep"
    comparisons = [dict(records=i, sha256=str(i)*64) for i in [1, 2]]
    edits = [dict(rule=rule, classification="experimental", edits=[site], comparisons=comparisons),
             dict(rule="resolved method forwarding")]
    return edits, before, after


class Clients(unittest.TestCase):
    def test_only_reviewed_changes(self):
        for name in audit.CHANGES:
            edits, before, after = example(name)
            audit.check_edit(name, edits, before, after)
            for old, new in [(before, after + b"\n"), (before, after.replace(b"original", b"altered")),
                             (before + before, after), (before, after.replace(b"::rayon", b"::elsewhere"))]:
                with self.assertRaises(ValueError):
                    audit.check_edit(name, edits, old, new)
            for key, value in [("classification", "automatic"), ("comparisons", edits[0]["comparisons"][:1]),
                               ("comparisons", [dict(records=True, sha256="a"*64)]*2)]:
                with self.assertRaises(ValueError):
                    audit.check_edit(name, [dict(edits[0], **{key: value}), edits[1]], before, after)

    def test_call_evidence(self):
        for name, fields in [(audit.SORT, {"route": "a/b/c/d", "terminal": "other", "to": "iter"}),
                             (audit.SETTLE, {"field": "kept.other"})]:
            edits, before, after = example(name)
            for key, value in dict(fields, byte=0, file="other.rs").items():
                malformed = deepcopy(edits)
                malformed[0]["edits"][0][key] = value
                with self.assertRaises(ValueError):
                    audit.check_edit(name, malformed, before, after)
            with self.assertRaises(ValueError):
                audit.check_edit(name, edits + [edits[1]], before, after)
