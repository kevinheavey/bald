"""Fail-closed controls for the memory and downstream instruction audits."""
import subprocess
import unittest
from unittest.mock import patch

import kani_write
import parallel_write as clients
import prefetch
import prefetch_four
import prefetch_hash
import write_strict


class Evidence(unittest.TestCase):
    def test_production_excerpts_and_single_site_mutations(self):
        original = kani_write.proof_input()
        self.assertEqual(kani_write.HARNESS.keys(), kani_write.FAULTS.keys())
        for name, (before, after, _) in kani_write.FAULTS.items():
            with self.subTest(harness=name):
                self.assertEqual(original.count(before), 1)
                self.assertEqual(kani_write.test_source(name, False), original)
                self.assertEqual(kani_write.test_source(name, True), original.replace(before, after))
        for function in ("split_parts", "move_part", "validate_ordinals", "emit_ordinals"):
            self.assertEqual(original.count("fn " + function), 1)

    def test_coverage_requires_all_witnesses(self):
        output = ["Checking harness spare_to_live...", "** 0 of 12 failed (2 unreachable)",
                  "** 2 of 2 cover properties satisfied", "VERIFICATION:- SUCCESSFUL",
                  "Complete - 1 successfully verified harnesses, 0 failures, 1 total."]
        expected = {"spare_to_live": 2}
        kani_write.check_report(output, expected, exact=True)
        for line in ["** 1 of 2 cover properties satisfied", "** 1 of 1 cover properties satisfied",
                     "CBMC failed with status 9", "** 2 of 2 cover properties satisfied (1 undetermined)"]:
            with self.subTest(line=line), self.assertRaises(ValueError):
                kani_write.check_report([*output[:2], line, *output[3:]], expected, exact=True)

    def test_proof_control_sites(self):
        for proof in write_strict.CASES.values():
            write_strict.check_source(proof)
            code = (proof.package / "src/lib.rt").read_text()
            for old, new, _ in proof.mutations:
                self.assertEqual(code.count(old), 1)
                self.assertNotEqual(code, code.replace(old, new))

    def test_named_clients(self):
        self.assertEqual(set(clients.CASES), clients.PACKAGES.keys() | clients.ADDITIONAL.keys())
        for name in clients.CASES:
            self.assertTrue((clients.DRIVERS / (name + ".rs")).is_file())

    def test_exact_production_schedule(self):
        bodies, _ = prefetch_hash.sources()
        self.assertEqual(bodies.keys(), {"inline", "each", "ahead"})
        for body in bodies.values():
            self.assertNotIn("/*PRODUCTION*/", body)
            self.assertIn("let mut seen = Slots::with_capacity(order.len());", body)
        self.assertEqual(bodies["each"].count("use super::prefetch_read;"), 1)
        self.assertIn("#[inline(never)]\npub fn prefetch_ahead", bodies["ahead"])
        variants = prefetch_four.sources()
        self.assertEqual(variants["scalar"], prefetch.sources()["inline"])
        self.assertEqual(variants["grouped"].count("prefetch_t0("), 5)
        self.assertNotEqual(variants["call4"], variants["grouped"])

    def check_loop(self, name, ops):
        result = subprocess.CompletedProcess(["driver"], 0, clients.CASES[name][0], b"")
        with (patch.object(clients, "instructions", return_value=(list(range(len(ops))), ops)),
              patch.object(subprocess, "run", return_value=result)):
            clients.check_consumer(name, clients.DRIVERS / (name + ".rs"))

    def test_hash_lookahead_must_be_inline_and_staged(self):
        ops = ["mov 0x40(%rcx,%rdi,4),%eax", "prefetcht0 (%rsi)",
               "mov 0x20(%rcx,%rdi,4),%eax", "prefetcht0 (%rdx)", "prefetcht0 (%rsi)",
               "mov 0x10(%rcx,%rdi,4),%eax", "prefetcht0 (%rax)"]
        for name in ("pdb_first", "hash_slots"):
            self.check_loop(name, ops)
            for changed in (ops[1:], ops[:-1], [*ops[:2], "call warm", *ops[2:]],
                            [*ops[:4], "nop", *ops[4:]], [*ops, "prefetchnta (%rax)"]):
                with self.subTest(client=name, code=changed), self.assertRaises(ValueError):
                    self.check_loop(name, changed)

    def test_gdb_prefetch_must_use_the_checked_index(self):
        ops = ["lea 0x8(%rdi),%rax", "mov 0x10(%r8),%rsi", "cmp %r9,%rax", "jae 12 <end>",
               "cmp %rsi,%rax", "jae 34 <bounds>", "mov 0x8(%r8),%rcx", "shl $0x5,%rax",
               "mov (%rcx,%rax,1),%rax", "prefetcht0 (%rax)"]
        self.check_loop("gdb_order", ops)
        for index, bad in [(0, "lea 0x4(%rdi),%rax"), (2, "cmp %r9,%rbx"), (5, "nop"),
                           (7, "shl $0x4,%rax"), (9, "prefetcht0 (%rcx)")]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.check_loop("gdb_order", [*ops[:index], bad, *ops[index + 1:]])
