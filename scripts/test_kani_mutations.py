"""Selection and replay tests. No Kani installation needed."""

import csv
import io
import re
import runpy
import subprocess
import tempfile
import unittest
from contextlib import redirect_stdout
from dataclasses import replace
from pathlib import Path
from threading import Barrier, Event
from unittest.mock import patch

from kani import MUTATION_SECONDS


runner = runpy.run_path(str(Path(__file__).with_name("kani-mutations.py")))
select = runner["select"]
success = "2 of 2 cover properties satisfied\nComplete - 1 successfully verified harnesses, 0 failures, 1 total."
failure = ('Failed Checks: assertion failed: correct\n File: "crates/pkg/src/proofs.rs", line 3, in h\n'
           'Complete - 0 successfully verified harnesses, 1 failures, 1 total.')


def fixture(name, harness):
    return runner["Case"](name, Path("input.rs"), Path("crates/pkg/src/proofs.rs"),
                          harness, "original", name, "correct")


class Mutations(unittest.TestCase):
    def setUp(self):
        self.a = fixture("LAY1", "a")
        self.b = fixture("LAY1.other", "b")
        self.c = fixture("LAY2", "a")
        self.cases = {x.name: x for x in (self.a, self.b, self.c)}

    def test_individual_or_whole_family(self):
        self.assertEqual(select(self.cases, ["LAY1"], True, 1, 1), [self.a])
        self.assertEqual(select(self.cases, ["LAY1", "LAY1.other"], False, 1, 1), [self.a, self.b])
        self.assertEqual(select(self.cases, ["LAY1.other"], False, 1, 1), [self.b])
        for names in ([], [""], ["invalid"], ["LAY1", "none"]):
            with self.assertRaises(ValueError):
                select(self.cases, names, True, 1, 1)

    def test_shards(self):
        for index, count in ((0, 1), (1, 0), (3, 2)):
            with self.assertRaises(ValueError):
                select(self.cases, [], False, index, count)
        shards = [select(self.cases, [], False, i, 3) for i in range(1, 4)]
        self.assertEqual(shards, [[self.a, self.c], [self.b], []])

    def test_shards_charge_one_baseline_per_harness(self):
        other = fixture("LAY3", "other")
        cases = {**self.cases, other.name: other}
        # Harness b costs 40 seconds. Both edits of a cost 30 together,
        # so that shard also receives the remaining 20-second group.
        with patch.dict(MUTATION_SECONDS, {"a": 10, "b": 20, "other": 10}):
            shards = [select(cases, [], False, i, 2) for i in (1, 2)]
        self.assertEqual(shards, [[self.b], [self.a, self.c, other]])

    def test_compositions_cover_distinct_harnesses_and_share_base(self):
        cases = runner["catalog"](runner["ROOT"])
        composed = [case for name, case in cases.items() if name.startswith("X")]
        self.assertEqual(len({(c.proof, c.harness) for c in composed}), 0)
        planner = runpy.run_path(str(Path(__file__).with_name("kani-changes.py")))
        selected = {"crates": planner["crates_with_proofs"](), "mutations": sorted(cases)}
        jobs = planner["matrix"](selected, cases)["include"]
        # A full sweep can need fewer runners as Lean takes over proofs.
        self.assertLessEqual(len(jobs), 18)
        self.assertEqual(len(jobs), 3)
        for kind, names in selected.items():
            groups = [job["targets"].split() for job in jobs if job["kind"] == kind]
            self.assertCountEqual([name for group in groups for name in group], names)
            if kind == "mutations":
                for group in groups:
                    serial, shared = runner["parallel_batches"]([cases[name] for name in group])
                    batches = [serial, *shared]
                    self.assertCountEqual([case.name for batch in batches for case in batch], group)

    def test_cli_lean_links_require_a_theorem_and_an_audit(self):
        index = runpy.run_path(str(runner["ROOT"] / "scripts/check-cli-proof-coverage.py"))
        check = index["check_link"]
        wrapper = "[wrapper](../verification/aeneas/WireWrapper.lean)"
        check(wrapper, True)
        reply = "[CliAnswer.plan](../verification/aeneas/CliAnswerPlan.lean)"
        check(reply, True)
        with self.assertRaisesRegex(ValueError, "missing Lean theorem"):
            check(reply.replace("CliAnswer.plan", "Other.plan"), True)
        with self.assertRaisesRegex(ValueError, "axiom checks"):
            check("[CliLimit.borrowed](../verification/aeneas/CliLimitParts.lean)", True)
        with self.assertRaisesRegex(ValueError, "missing Lean theorem"):
            check(wrapper.replace("[wrapper]", "[wrap]"), True)
        with self.assertRaisesRegex(ValueError, "axiom checks"):
            check(wrapper.replace("[wrapper]", "[callBound]"), True)
        with self.assertRaisesRegex(ValueError, "unexpected Lean proof link"):
            check(wrapper.replace("verification/aeneas", "scripts"), True)
        with self.assertRaisesRegex(ValueError, "unexpected evidence path"):
            check(wrapper, False)

    def test_allocation_edits_moved_to_lean(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-spans.py"))
        names = project["CASES"]
        self.assertEqual(names, [
            "X139", "RelroFirst", "MinWord", "EmptyTls", "TailFit", "PrefixFit", "RoomFit", "OpenFull",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["sources"](None)
        for name in names:
            with self.subTest(case=name):
                edited = project["sources"](name)
                self.assertEqual(sum(clean[k] != v for k, v in edited.items()), 1)

    def test_wasm_archive_edits_moved_to_lean(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-width.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "X120", "X120.defined", "X120.imports", "X120.clang", "X120.feature", "X120.linking"
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_wasm_signature_edits_moved_to_lean(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-symbols.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, ["X62", "X62.search", "X62.merge", "X62.rewrite", "X62.query"])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_dense_mutations_target_extracted_methods(self):
        root = runner["ROOT"]
        catalog = runpy.run_path(str(root / "scripts/aeneas-cases.py"))["catalog"]
        path = root / "scripts/dense-aeneas-mutations.tsv"
        source = (root / "crates/bald-ragged-table/src/dense.rs").read_text()
        names = ["MEM10", "MEM10.span", "MEM10.width", "MEM10.fill", "MEM10.base", "MEM10.index",
                 "MEM10.read", "MEM10.replace", "MEM10.store", "MEM10.delete", "MEM10.keep"]
        rows = catalog(path, names, source)
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        self.assertEqual(rows[0]["before"], "width > max_slots")
        for row in rows:
            with self.subTest(case=row["case"]):
                proof = root / "verification/aeneas" / (row["proof"] + ".lean")
                self.assertIn("theorem " + row["target"] + " ", proof.read_text())
        with self.assertRaises(ValueError):
            catalog(path, names, source + source)
        with self.assertRaises(ValueError):
            catalog(path, names[:-1], source)

    def test_element_binding_has_lean_counterexamples(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-bind.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "BindCode", "BindHeap", "BindBound", "BindBadType", "BindRollback", "BindLookup",
            "BindMissing", "BindKind", "BindSaved", "BindSkip", "BindValue", "BindPublish",
            "BindDirect", "BindSingle",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_wrap_selection_has_lean_counterexamples(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-wrap.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "WrapReal", "WrapAlias", "WrapUnder", "WrapMatch", "WrapPresent", "WrapQuery",
            "WrapEither", "WrapAppend", "WrapPast", "WrapStep", "WrapFinish",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_counting_order_has_lean_counterexamples(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-order.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "RankSeed", "RankKey", "RankWhen", "RankBucket", "RankCount", "RankPrefix",
            "RankTotal", "RankSlot", "RankStore", "RankId", "RankAdvance",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_compression_coordinates_have_lean_counterexamples(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-compress.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "ByteZero", "ByteEdge", "ByteCast", "ByteBack", "ByteSkip",
            "ByteBlank", "ByteGrow", "ByteAdd", "ByteSign",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_wasm_lookup_edits_have_lean_counterexamples(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-lookups.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "MapThreshold", "MapDuplicates", "MapWindow", "MapTouch", "MapEnd", "MapGap",
            "PieceEdge", "PieceKey", "PiecePrev", "PieceDelta", "PiecePool", "PieceTarget",
            "PieceSlot", "PieceMissing",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        for row in rows:
            with self.subTest(case=row["case"]):
                module = row["module"]
                self.assertNotEqual(project["project"](module), project["project"](module, row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_worker_bitmap_edits_have_lean_counterexamples(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-marks.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "BitWeight", "BitIndex", "BitMask", "BitUpdate", "BitCount", "BitDuplicate", "BitQuery", "BitEnd",
            "BitRow", "BitStart", "BitRange", "BitVisit", "BitSparse", "BitPeel", "BitFull", "BitBudget",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_runtime_options_edits_moved_to_lean(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-runtime.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "RtShared", "RtGc", "RtMerge", "RtDynamic", "RtMode", "RtReport", "RtLlvm", "RtDebug", "RtKeep",
            "RtEntry", "RtOptional", "RtUndefined", "RtExplicit", "RtBulk", "RtStartup", "RtGlobal", "RtIndex", "RtBit",
            "RtName", "RtPic", "RtThreads",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_unresolved_export_edits_moved_to_lean(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-unresolved.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "FlagReplace", "FlagWarn", "FlagHidden", "FlagAllow", "FlagImport", "FlagBad", "FlagDynamic",
            "ExportReport", "ExportHard", "ExportCap", "ExportZero", "ExportQuiet", "ExportFatal", "ExportSink",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_output_kind_edits_moved_to_lean(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-kind.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "OutPie", "OutBoth", "OutEntry", "OutFull", "OutSlot", "OutTable", "OutMaximum",
            "OutMemory", "OutComma", "OutCopy", "OutThread", "OutOrder", "OutLimit", "OutRead",
            "OutStop", "OutStrip", "OutGc", "OutEmpty", "OutDebug", "OutRule", "OutWorker",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_build_id_edits_moved_to_lean(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-identifier.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "IdBare", "IdAlias", "IdError", "IdDigit", "IdSingle", "IdPair", "IdSlice",
            "IdLength", "IdMarker", "IdName", "IdPayload", "IdTail",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_memory_limits_edits_moved_to_lean(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-limits.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "LimitCursor", "LimitRequest", "LimitCeiling", "LimitLower", "LimitZero",
            "LimitPic", "LimitPages", "LimitLast", "LimitList", "LimitFormat",
            "ArgSet", "ArgFixed", "ArgPlus", "ArgSigned", "ArgBad",
            "ArgPage", "ArgZero", "ArgConflict", "ArgOrder", "ArgSecondary",
            "ArgEcho",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                self.assertNotEqual(clean, project["project"](row))
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_wasm_reuse_edits_moved_to_lean(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm-reuse.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "WAS1", "WAS1.caller", "WAS1.field", "WAS1.body", "WAS1.last", "WAS1.payload",
            "WAS4", "WAS4.bound", "WAS4.insert", "WAS7", "WAS7.count", "WAS7.tail",
            "WAS7.width", "WAS7.index",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                mutated = project["project"](row)
                self.assertEqual(sum(clean[k] != v for k, v in mutated.items()), 1)

    def test_wasm_edits_moved_to_lean(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-wasm.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "X83", "X84", "X85", "PaddedCode", "PaddedData", "RoomStep",
            "X95", "X96", "X145", "ExactFit", "WAS6",
            "UlebPair", "UlebFinal", "CommandLocal", "CommandTarget", "CommandDispatch",
            "MemoryFlags", "MemoryMaximum", "MemoryExponent",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                mutated = project["project"](row)
                self.assertEqual(sum(clean[k] != v for k, v in mutated.items()), 1)
                self.assertNotEqual(row["clean"], row["mutant"])

    def test_validator_edits_moved_to_lean(self):
        root = runner["ROOT"]
        project = runpy.run_path(str(root / "scripts/extract-aeneas-validators.py"))
        rows = project["catalog"]()
        names = [row["case"] for row in rows]
        self.assertEqual(names, [f"X{i}" for i in (*range(28, 37), *range(133, 139))])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        clean = project["project"]()
        for row in rows:
            with self.subTest(case=row["case"]):
                mutated = project["project"](row)
                self.assertEqual(sum(clean[k] != v for k, v in mutated.items()), 1)
                self.assertNotEqual(row["clean"], row["mutant"])
                if row["file"] != "fields.rs":
                    self.assertEqual(row["clean"] == "some true", row["case"] in {"X33", "X36"})

    def test_relr_edits_moved_to_lean(self):
        root = runner["ROOT"]
        with (root / "scripts/relr-aeneas-mutations.tsv").open(newline="") as stream:
            rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
        names = [row["case"] for row in rows]
        self.assertEqual(names, [
            "X01", "X02", "X04", "X05", "X10", "X11", "X68", "X76", "X77", "X78", "X79", "X80",
            "X129", "X130", "X131", "X132", "X178", "X179", "X180", "X181", "X182",
            "ELF1", "ELF2", "ELF8",
        ])
        self.assertTrue(set(names).isdisjoint(runner["catalog"](root)))
        for row in rows:
            self.assertNotEqual(row["clean"], row["mutant"])
            self.assertNotEqual(row["before"], row["after"])

    def test_lean_roadmap_requires_audited_theorems_and_mutations(self):
        roadmap = runpy.run_path(str(Path(__file__).with_name("check-kani-roadmap.py")))
        replays = roadmap["lean_replays"]()
        self.assertEqual(replays, {
            "ELF1": "relr", "ELF2": "relr", "ELF8": "relr",
            "LAY5": "crates", "DRV2": "crates", "DRV4": "crates", "DRV5": "crates", "DRV6": "crates", "ELF3": "crates", "ELF4": "crates", "ELF5": "crates", "ELF6": "crates", "ELF9": "crates", "ELF10": "crates",
            "LAY1": "crates", "LAY2": "crates", "LAY7": "crates", "INIT9": "crates", "INIT16": "crates", "MEM2": "crates", "MEM6": "crates", "MEM9": "crates",
            "RES4": "crates", "OPT2": "crates", "OPT5": "crates", "OPT6": "crates", "RES6": "crates", "RES7": "crates", "RES9": "crates",
            "MAC1": "crates", "MAC4": "crates", "MAC6": "crates",
            "MEM10": "dense",
            "PDB1": "crates", "PE1": "crates", "PE3": "crates", "PE5": "crates", "PE7": "crates", "PE8": "crates",
            "PUB1": "crates", "PUB4": "crates",
            "WAS1": "wasm-reuse", "WAS4": "wasm-reuse", "WAS6": "wasm", "WAS7": "wasm-reuse",
        })
        for key, theorem in (
            ("ELF1", "ordinaryLoader"), ("ELF2", "authLoader"), ("ELF8", "reservationRebound"),
            ("LAY5", "gnu_exact"), ("RES4", "equal_exact"), ("DRV4", "offsets_exact"), ("DRV6", "least_sufficient_bucket"), ("ELF3", "fits_branch_iff"), ("ELF9", "merge_eflags_consensus"),
            ("LAY2", "coarse_exact"), ("LAY1", "remap_boundary_exact"), ("LAY7", "place_least"), ("MEM2", "starts_exact"), ("MEM6", "read_uleb128_decodes"), ("MEM9", "partitioned"), ("INIT9", "read_exact"), ("INIT16", "scattered"), ("PUB4", "walk_exact"), ("RES6", "find_exact"), ("RES7", "one_pass"), ("RES9", "boundaries_follow_the_kept_inputs"), ("OPT2", "new_exact"), ("OPT5", "escaped_name_reads_back"), ("OPT6", "scan_ranks_count"),
            ("MAC1", "plan_exact"), ("MAC4", "lookup_seeks"), ("MAC6", "value_read"),
            ("MEM10", "isolation"),
            ("WAS1", "resolve"), ("WAS4", "fresh"), ("WAS6", "ranges"), ("WAS7", "roundTrip"),
        ):
            runner_words = roadmap["audited_names"](replays[key])
            row = next(line for line in roadmap["DOC"].read_text().splitlines() if line.startswith(f"| {key} |"))
            self.assertIn("| Lean |", row)
            link = row.split("|")[5].strip().split(" · ")[0]
            self.assertTrue(link.startswith(f"[{theorem}]"))
            roadmap["check_lean"](link, runner_words)
            with self.assertRaisesRegex(ValueError, "axiom checks"):
                roadmap["check_lean"](link, runner_words - {theorem})
            with self.assertRaisesRegex(ValueError, "stale Lean theorem"):
                roadmap["check_lean"](link.split("#")[0] + "#L1)", runner_words)

    def test_roadmap_follows_functions_that_moved(self):
        roadmap = runpy.run_path(str(Path(__file__).with_name("check-kani-roadmap.py")))
        text = roadmap["DOC"].read_text()
        stale = re.sub(r"(\.(?:rs|lean)#L)\d+\)", r"\g<1>1)", text)
        fixed, current = (roadmap["moved_lines"](rows) for rows in (stale, text))
        # A name declared more than once stays stale, for its author to fix.
        kept = [pair for pair in zip(fixed.splitlines(), current.splitlines(), strict=True) if "#L1)" not in pair[0]]
        self.assertGreater(sum("#L" in line for line, _ in kept), 50)
        for line, expected in kept:
            self.assertEqual(line, expected)
        self.assertGreater(stale.count("#L1)"), 10 * fixed.count("#L1)"))

    def test_incomplete(self):
        self.assertTrue(runner["baseline"](0, success))
        self.assertFalse(runner["baseline"](0, success, required=3))
        self.assertTrue(runner["caught"](self.a, 1, failure))
        self.assertFalse(runner["baseline"](0, success.replace("2 of", "1 of")))
        self.assertFalse(runner["caught"](self.a, 1, failure.replace("correct", "wrong")))
        for message in ("Out of memory", "CBMC failed with status 6", "SIGKILL"):
            self.assertFalse(runner["baseline"](0, message + success))
            self.assertFalse(runner["caught"](self.a, 1, message + failure))

    def test_parallel_edits_have_private_sources_targets_and_baselines(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / self.a.source
            source.write_text("original")
            third = fixture("LAY3", "c")
            edits = {"a": [], "b": [], "c": []}
            roots = {}
            ready = Barrier(3, timeout=10)

            def verify(cmd, *, cwd, env, **kwargs):
                harness = cmd[cmd.index("--harness") + 1]
                self.assertEqual(roots.setdefault(harness, cwd), cwd)
                self.assertEqual(Path(env["CARGO_TARGET_DIR"]), cwd / "target")
                # All workers must see the clean tree, then their own
                # simultaneous edits of the same relative path.
                if len(edits[harness]) < 2:
                    ready.wait()
                value = (cwd / self.a.source).read_text()
                edits[harness].append(value)
                caught = value in {"LAY1", "LAY2", "LAY3"}
                return subprocess.CompletedProcess(cmd, int(caught), stdout=failure if caught else success)

            output = io.StringIO()
            with patch.object(subprocess, "run", verify), redirect_stdout(output), self.assertRaises(SystemExit):
                runner["run_cases"](root, [self.a, self.b, self.c, third], parallel=True)
            self.assertEqual(len(set(roots.values())), 3)
            self.assertEqual(edits, {"a": ["original", "LAY1", "LAY2"], "b": ["original", "LAY1.other"],
                                     "c": ["original", "LAY3"]})
            self.assertEqual(source.read_text(), "original")
            self.assertIn("Caught 3 of 4 mutations: LAY1 LAY2 LAY3", output.getvalue())
            self.assertIn("FAIL LAY1.other survived", output.getvalue())

    def test_first_free_worker_takes_the_next_whole_harness(self):
        cases = [fixture(name, name) for name in "abcde"]
        cases.append(fixture("e.other", "e"))
        ready = Barrier(3, timeout=10)
        finished = Event()
        roots = {}

        def replay(root, case, verified):
            roots[case.name] = root
            if case.name in "abc":
                ready.wait()
            if case.name in "ab":
                self.assertTrue(finished.wait(10))
            if case.name == "e.other":
                finished.set()

        costs = {"a": 100, "b": 90, "c": 80, "d": 40, "e": 10}
        parallel = runner["replay_parallel"]
        with tempfile.TemporaryDirectory() as directory, patch.dict(MUTATION_SECONDS, costs), \
                patch.dict(parallel.__globals__, replay=replay):
            results = parallel(Path(directory), list(reversed(cases)))
        self.assertCountEqual(results, [case.name for case in cases])
        self.assertEqual(len({roots[k] for k in "abc"}), 3)
        self.assertEqual({roots[k] for k in ("d", "e", "e.other")}, {roots["c"]})

    def test_serial_cases_and_single_harness_need_no_second_checkout(self):
        heavy = replace(self.c, proof=Path("crates/bald-args-parse-b/src/proofs.rs"))
        batches = runner["parallel_batches"]
        serial, workers = batches([heavy, self.a, self.b])
        self.assertEqual(serial, [heavy])
        self.assertCountEqual(workers, [[self.a], [self.b]])
        for cases in ([heavy], [self.a, heavy], [self.a, self.c]):
            self.assertEqual(batches(cases), (cases, []))

    def test_ordinary_composition_can_share_workers_while_parse_b_runs_alone(self):
        heavy = replace(self.c, proof=Path("crates/bald-args-parse-b/tests/proof.rs"))
        composed = fixture("X113", "composed")
        serial, workers = runner["parallel_batches"]([self.a, composed, heavy])
        self.assertEqual(serial, [heavy])
        self.assertCountEqual(workers, [[self.a], [composed]])

    def test_replay_continues_and_restores(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / self.a.source
            source.write_text("original")
            edits = []

            def verify(cmd, **kwargs):
                edits.append(source.read_text())
                caught = edits[-1] in {"LAY1", "LAY2"}
                return subprocess.CompletedProcess(cmd, int(caught), stdout=failure if caught else success)

            output = io.StringIO()
            with patch.object(subprocess, "run", verify), redirect_stdout(output), self.assertRaises(SystemExit):
                runner["run_cases"](root, [self.a, self.b, self.c])
            self.assertEqual(edits, ["original", "LAY1", "original", "LAY1.other", "LAY2"])
            self.assertEqual(source.read_text(), "original")
            self.assertIn("Caught 2 of 3 mutations: LAY1 LAY2", output.getvalue())
            self.assertIn("FAIL LAY1.other survived", output.getvalue())


if __name__ == "__main__":
    unittest.main()
