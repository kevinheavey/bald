"""Guard the queue audit's boundary between proof and runtime evidence."""
from copy import deepcopy
import unittest

from volatile_pool import QUEUE, READ, WRITE, TRANSFER, check_linked, check_projection, check_proof
from volatile_pool import check_unused_bindings


class VolatilePool(unittest.TestCase):
    def test_linked_transfers_are_distinct_from_stubs(self):
        text = "12 .text 20 1000 1000 04 2**4"
        code = b"HEAD" + TRANSFER + b" " + TRANSFER
        symbols = "".join(f"{address:x} g F .text f {name}\n2000 g F .rattle.text 18 {name}\n"
                          f"2100 g F .rattle.text 4f rt_volatile::{name}::adapter\n"
                          for name, address in [(READ, 4096), (WRITE, 4112)])
        check_linked(code, text, symbols)
        unused = "".join(row for row in symbols.splitlines(keepends=True) if "::adapter" not in row)
        check_unused_bindings(code, text, unused)
        with self.assertRaises(ValueError):
            check_linked(code, text, unused)
        with self.assertRaises(ValueError):
            check_unused_bindings(code, text, symbols)
        with self.assertRaises(ValueError):
            check_unused_bindings(code[:-1], text, unused)
        for image, table in [(code[:-1], symbols), (code, symbols.replace("1010", "1000")),
                             (code, symbols.replace(".text f", ".rattle.text f")),
                             (code, symbols.replace("::adapter", "::other")), (code, symbols * 2)]:
            with self.assertRaises(ValueError):
                check_linked(image, text, table)

    def test_only_known_foreign_transfers_block_verdict(self):
        helper = "//h/rt_volatile"
        part = (f"ERROR: Checking the theorem of {helper}:rt_volatile failed: (Exit 1): executing "
                "RattleTheorem command\n" + "".join(
                    f"error: a proved function uses `rt_volatile::{name}`, which is foreign and unsafe\n"
                    for name in (READ, WRITE)) + "found 2 errors\n")
        check_proof(helper, part)
        check_proof(helper, part + part.replace(":rt_volatile failed", ":rt_volatile.tests failed"))
        for changed in [part.replace(READ, WRITE), part.replace("2 errors", "3 errors"),
                        part.replace(helper, "//other"), part.replace("foreign and unsafe", "unresolved"),
                        part.replace("found 2", "error: another failure\nfound 3")]:
            with self.assertRaises(RuntimeError):
                check_proof(helper, changed)

    def test_reject_changed_payload_or_dispatch(self):
        calls = {"a::push": 2, "b::pop": 1, "c::steal": 2}
        methods = {n: "T" for n in [*calls, "read", "write", *[f"extra{i}" for i in range(8)]]}
        sites = [{"owner": op, "replacement": f"::rt_volatile::{op}_volatile"} for op in ["read", "write"]]
        scope = {"scope": "selected application only"}
        modes = dict(scope, qualified_mir=["library", "test"])
        record = dict(scope, calls=calls, payload="rayon_core::job::JobRef", provider=QUEUE,
                      rust_fields=["pointer:8:data", "execute_fn:0:function"])
        rows = [dict(scope, classification="foreign", methods=methods, sites=sites),
                dict(record, classification="experimental"),
                dict(modes, rule="closed volatile access family", methods=methods, volatile_sites=2),
                dict(modes, **record, rule="closed volatile payload")]
        check_projection(*rows)
        for index, field, value in [(0, "sites", [sites[0]] * 2), (0, "classification", "automatic"),
                                    (1, "rust_fields", list(reversed(record["rust_fields"]))),
                                    (2, "qualified_mir", ["library"]), (3, "scope", "any consumer"),
                                    (3, "calls", dict(calls, unexpected=1)), (3, "calls", {"a::push": True})]:
            changed = deepcopy(rows)
            changed[index][field] = value
            with self.assertRaises(ValueError):
                check_projection(*changed)


if __name__ == "__main__":
    unittest.main()
