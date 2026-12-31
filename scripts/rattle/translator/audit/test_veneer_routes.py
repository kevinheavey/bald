"""Reject a change to the iterator, its borrower, or the routing algorithm."""
from copy import deepcopy
import unittest

import veneer_routes as audit


class VeneerRoutes(unittest.TestCase):
    def setUp(self):
        self.before = b"let locals = " + audit.ORIGINAL + b".map(process).collect();\n"
        self.after = self.before.replace(audit.ORIGINAL, audit.REWRITTEN) + (
            b"\n#[doc(hidden)]\npub mod __bald_dispatch {\npub use ::rayon::__bald_dispatch::{ForwardClone};\n}\n")
        site = dict(file="lib.rs", byte=self.before.index(b"iter("), argument="reborrow shared binding",
                    terminal="rayon::iter::IntoParallelIterator::into_par_iter", **{"from": "iter", "to": "into_iter"},
                    route="/".join(f"DefPathHash(Fingerprint({k}, 1))" for k in range(4)))
        checks = [dict(records=15, sha256="a" * 64), dict(records=16, sha256="b" * 64)]
        self.edits = [dict(rule="forward shared slice by reference", classification="experimental",
                           edits=[site], comparisons=checks, unoptimized=dict(comparisons=deepcopy(checks))),
                      dict(rule="application binding re-export"), dict(rule="packed integer records"),
                      dict(rule="resolved method forwarding")]

    def test_only_checked_reborrow_is_accepted(self):
        audit.check_edit(self.edits, self.before, self.after)
        for source in (self.after.replace(b"&*parts", b"parts"), self.after.replace(b"process", b"other"),
                       self.after.replace(b"into_iter", b"iter"), self.after + b"let y = 5;\n"):
            with self.subTest(source=source), self.assertRaises(ValueError):
                audit.check_edit(self.edits, self.before, source)
        first = self.edits[0]
        site, = first["edits"]
        for row, field, value in [
            (site, "route", site["route"].replace("(0, 1)", "(2, 1)")),
            (site, "terminal", "other::into_iter"),
            (site, "argument", "copy"), (site, "file", "other.rs"), (site, "byte", 0),
            (first["unoptimized"], "comparisons", []), (first, "comparisons", []),
        ]:
            with self.subTest(field=field):
                saved, row[field] = row[field], value
                with self.assertRaises(ValueError):
                    audit.check_edit(self.edits, self.before, self.after)
                row[field] = saved
