"""Fail-closed controls for the memory and downstream instruction audits."""
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import call, patch

import automatic_writes
import kani_write
import parallel_rattle as trial
import parallel_write as clients
import prefetch
import prefetch_count
import prefetch_four
import prefetch_hash
import prefetch_pdb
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

    def test_append_checks_every_filtered_length(self):
        with patch.object(kani_write, "verify_case") as check:
            kani_write.verify("append_pieces", faults=True)
        self.assertEqual(check.call_args_list, [
            call("append_pieces", negative, jobs) for jobs in range(4) for negative in (False, True)
        ])
        for jobs in range(4):
            source = kani_write.proof_input(jobs)
            self.assertIn(f"const APPEND_JOBS: usize = {jobs};", source)
            guard = source.index("if runs.len() != APPEND_JOBS { return false; }")
            self.assertLess(source.index("runs.filter(|run| !run.is_empty())"), guard)
            self.assertLess(guard, source.index("Vec::with_capacity(APPEND_JOBS)"))
            self.assertLess(source.index("assert_eq!(checked, expected == APPEND_JOBS"), source.index("if !checked"))
        for invalid in (-1, 4):
            with self.assertRaises(ValueError):
                kani_write.proof_input(invalid)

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

    def test_automatic_worker_requires_the_complete_unused_family(self):
        def entry(*functions):
            return dict(decision="application subset", candidates=[
                dict(source="lib.rs", reason="unused inline prefetch family",
                     owners=[f"crate:hash:{name}" for name in group]) for group in functions])

        worker = entry(["prefetch_t0", "prefetch_t0::{constant#0}"], ["prefetch_read_at"], ["prefetch_read"])
        consumer = entry(["ObjectFile::<'link>::prefetch_section_header"])
        libraries = {"bald-parallel-write": worker, "bald-input-types": consumer}
        automatic_writes.check_removals(libraries)
        for invalid in [
            {"bald-parallel-write": worker},
            {**libraries, "extra": consumer},
            {**libraries, "bald-input-types": dict(consumer, decision="rejected")},
            {**libraries, "bald-parallel-write": dict(worker, candidates=worker["candidates"][1:])},
            {**libraries, "bald-input-types": entry(["prefetch_foreign"])},
        ]:
            with self.subTest(variant=invalid), self.assertRaises(ValueError):
                automatic_writes.check_removals(invalid)

    def test_nested_writes_require_their_own_layout_witness(self):
        name, worker = automatic_writes.NAME, trial.WORKER
        row = "SeededOnceSlot\tSeededOnce\t32\t8\tseed\t0\t8\t8\tvalue\t0\t32\t8"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "observe-cells").touch()
            for unit in (name, worker):
                (root / f"{unit}.reach").write_text(f"U\t{unit}\tid\n")
                (root / f"{unit}.cells").touch()
            (root / f"{worker}.cells").write_text(f"{worker}\t{row}\n")
            with self.assertRaisesRegex(ValueError, "missing publication.*nested_writes"):
                trial.check_layouts(root, name, {worker}, {worker: [row]})
            (root / f"{name}.cells").write_text(f"{worker}\t{row}\n")
            trial.check_layouts(root, name, {worker}, {worker: [row]})

    def test_whole_slice_callers_remain_visible(self):
        owner = "bald_parallel_write:hash:bald_parallel_write::"
        view = owner + "SharedMut::<'a, T>::"
        refs = dict(bald_macho_loh=[view + "as_mut_slice"], bald_macho_finish_relocate=[view + "as_mut_slice"],
                    bald_macho_link_image=[view + "range"], bald_input_types=[owner + "prefetch_read"])
        self.assertEqual(automatic_writes.check_consumers(refs), ["bald_macho_finish_relocate", "bald_macho_loh"])
        for new in ([owner + "prefetch_read_at"], [view + "as_mut_slice"], [view + "range"]):
            with self.subTest(new=new), self.assertRaises(ValueError):
                automatic_writes.check_consumers(dict(refs, unknown=new))

    def test_separate_count_patch_matches_the_original_linker(self):
        prefetch_count.check(prefetch_count.REPO, prefetch_count.BEFORE)
        with self.assertRaisesRegex(ValueError, "PDB count patch"):
            prefetch_count.check(prefetch_count.REPO, prefetch_count.AFTER)

    def test_closed_publication_layout_in_private_clients(self):
        worker = trial.WORKER
        name = "veneer_bins"
        deps = {worker, "bald_layout_merge_types"}
        row = "SeededOnceSlot\tSeededOnce\t32\t8\tseed\t0\t8\t8\tvalue\t0\t32\t8"
        layouts = {worker: [row]}
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "observe-cells").touch()
            for unit in {*deps, name}:
                (root / f"{unit}.reach").write_text(f"U\t{unit}\tid\n")
                (root / f"{unit}.cells").touch()

            def check():
                trial.check_layouts(root, name, deps, layouts)

            with self.assertRaisesRegex(ValueError, "missing publication"):
                check()
            # The owner is instantiated in the dependency, not the driver.
            (root / "bald_layout_merge_types.cells").write_text(f"{worker}\t{row}\n")
            check()
            for extra in (row.replace("value\t0\t32", "value\t0\t16"), row.replace("seed", "other")):
                (root / f"{name}.cells").write_text(f"{worker}\t{extra}\n")
                with self.assertRaisesRegex(ValueError, "different union layout"):
                    check()
            (root / f"{name}.cells").write_text("")
            for file in ("observe-cells", f"{name}.cells", f"{worker}.reach", "bald_layout_merge_types.cells"):
                before = (root / file).read_bytes()
                (root / file).unlink()
                with self.assertRaisesRegex(ValueError, "incomplete"):
                    check()
                (root / file).write_bytes(before)
            (root / f"{worker}.reach").write_text(f"U\t{name}\tid\n")
            with self.assertRaisesRegex(ValueError, "wrong compiler unit"):
                check()

    def test_layout_witnesses_belong_to_individual_units(self):
        worker, library, driver = trial.WORKER, "bald_layout_merge_types", "merge_once"
        row = "SeededOnceSlot\tSeededOnce\t32\t8\tseed\t0\t8\t8\tvalue\t0\t32\t8"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "observe-cells").touch()
            for unit in (library, driver, worker):
                (root / f"{unit}.reach").write_text(f"U\t{unit}\tid\n")
                (root / f"{unit}.cells").write_text("" if unit == worker else f"{worker}\t{row}\n")

            def check():
                trial.check_layouts(root, driver, {worker, library}, {worker: [row]})

            check()
            for unit in (library, driver):
                file = root / f"{unit}.cells"
                before = file.read_bytes()
                file.write_bytes(b"")
                with self.subTest(unit=unit), self.assertRaisesRegex(ValueError, f"missing publication.*{unit}"):
                    check()
                file.write_bytes(before)
            (root / "unexpected.cells").touch()
            with self.assertRaisesRegex(ValueError, "incomplete"):
                check()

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

    def test_pdb_batch_checks_guards_and_back_edge(self):
        ops = []
        for lead in [16, 8, 4]:
            start = len(ops)
            ops += [f"lea {lead:#x}(%rsi),%rax", "cmp %r9,%rax", "jae end", "mov 0x8(%rsp),%rax",
                    f"mov {lead * 4:#x}(%rax,%rsi,4),%r14d", "cmp %r14,%r12", "jbe ff",
                    "lea (%r14,%r14,2),%rax"]
            if lead == 16:
                ops += ["prefetcht0 (%r8,%rax,8)"]
            else:
                ops += ["mov (%r8,%rax,8),%r14", "movabs $0x9e3779b97f4a7c15,%rcx", "imul %rcx,%r14",
                        "mov %edx,%ecx", "shr %cl,%r14", "cmp %rbp,%r14", "jae ff"]
                if lead == 8:
                    ops += ["lea (%r8,%rax,8),%rax", "mov 0x8(%rax),%rax", "shl $0x5,%r14",
                            "prefetcht0 (%rdi,%r14,1)", "prefetcht0 (%rax)"]
                else:
                    ops += ["shl $0x5,%r14", "cmpl $0xffffffff,0x8(%rdi,%r14,1)", "je end",
                            "add %rdi,%r14", "mov 0x10(%r14),%rax", "prefetcht0 (%rax)"]
                    ops[-4] = f"je {len(ops):x}"
            ops[start + 2] = f"jae {len(ops):x}"
        ops += ["jmp 0", "ud2"]
        addresses = [*range(len(ops) - 1), 0xff]
        self.assertTrue(prefetch_pdb.schedule(addresses, ops))
        changes = [("cmp %r9,%rax", "cmp %r9,%rbx"), ("jae 9", "jae 8"),
                   ("mov 0x8(%rsp),%rax", "mov 0x8(%rsp),%rbx"),
                   ("mov 0x40(%rax,%rsi,4),%r14d", "mov 0x40(%rbx,%rsi,4),%r14d"),
                   ("mov 0x40(%rax,%rsi,4),%r14d", "mov 0x20(%rax,%rsi,4),%r14d"),
                   ("jbe ff", "jbe 8"), ("jae ff", "jae fe"), ("cmp %r14,%r12", "cmp %r14,%r10"),
                   ("mov %edx,%ecx", "mov %ebx,%ecx"), ("cmp %rbp,%r14", "cmp %r9,%r14"),
                   ("mov 0x8(%rax),%rax", "mov 0x10(%rax),%rax"), ("imul %rcx,%r14", "nop"),
                   ("shl $0x5,%r14", "shl $0x4,%r14"), ("prefetcht0 (%rax)", "prefetchnta (%rax)"),
                   ("cmpl $0xffffffff,0x8(%rdi,%r14,1)", "cmpl $0x0,0x8(%rdi,%r14,1)"),
                   (ops[-6], "je 0"), ("add %rdi,%r14", "call 0"),
                   ("mov 0x10(%r14),%rax", "mov 0x10(%r14),%rbx"), ("jmp 0", "jmp 1")]
        for before, change in changes:
            index = ops.index(before)
            with self.subTest(change=change), self.assertRaises(ValueError):
                prefetch_pdb.schedule(addresses, [*ops[:index], change, *ops[index + 1:]])

    def test_gdb_prefetch_must_use_the_checked_index(self):
        ops = ["lea 0x8(%rdi),%rax", "mov 0x10(%r8),%rsi", "cmp %r9,%rax", "jae 12 <end>",
               "cmp %rsi,%rax", "jae 34 <bounds>", "mov 0x8(%r8),%rcx", "shl $0x5,%rax",
               "mov (%rcx,%rax,1),%rax", "prefetcht0 (%rax)"]
        self.check_loop("gdb_order", ops)
        for index, bad in [(0, "lea 0x4(%rdi),%rax"), (2, "cmp %r9,%rbx"), (5, "nop"),
                           (7, "shl $0x4,%rax"), (9, "prefetcht0 (%rcx)")]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.check_loop("gdb_order", [*ops[:index], bad, *ops[index + 1:]])
