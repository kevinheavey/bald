import Decision
import RelrPlannerMir
import Control_bald_elf_replace_plan
import Control_bald_elf_replace_spans
import Control_bald_elf_replace_tables
import Control_bald_elf_replace

open Aeneas.Control Observe Relr.Planner

open Control_bald_elf_replace_plan in
private def sources : IO Unit := do
  require fn_previous [(0, ".present"), (0, "::is_some"), (2, "0usize>")]
  decisions "retired object" fn_previous 1 (fun b => [(1, bit (b 0))])
    (fun b => !(ranges ⟨b 0, [⟨0, 1, false⟩]⟩).isEmpty)
    [(2, "promoted_const", false), (3, ".ranges", true)] {} [1]
  check "object ranges" fn_retired [["objects", "ranges", "code", "pair", "index"]]
    [(0, "::iter", "objects"), (1, "::flat_map", "ranges"), (2, "::filter", "code"),
     (3, "::map", "pair"), (4, "Spans}::new", "index")]
  require fn_ranges [(0, "Old}::replaced")]
  require fn_code [(0, "copy (*(*_3)).2")]
  decisions "selection predicate" fn_code 1 (fun b => [(0, bit (b 0))])
    (fun b => b 0) [(1, "const true", true), (2, "~(const CODE)", false)] {} [0]
  require fn_endpoints [(0, "copy (*_3).0"), (0, "copy (*_3).1"), (0, "_0 = (move _6, move _7)")]

open Control_bald_elf_replace_spans in
private def indexBuild : IO Unit := do
  check "collect spans" fn_collect [["input", "filter", "collect", "compact"]]
    [(0, "::into_iter", "input"), (1, "::filter_map", "filter"), (2, "::collect<", "collect"),
     (3, "::from_occupied", "compact")]
  require fn_nonempty [(0, "Occupied}::new"), (0, "move _6, move _7")]
  require fn_start [(0, "_0 = copy (*_3).first")]
  require fn_compact [(6, "_13 = const 0usize"), (7, "start: const 1usize, end: move _16"),
    (12, "panic.+ const 1usize"), (19, "panic.+ const 1usize"), (19, "_12 = move _35")]
  sequences "sorted first span" fn_compact 1 (fun b => [(5, arm (b 0) "Some" "*")])
    (fun b => ["sort", "head"] ++ if b 0 then ["rest"] else [])
    [(1, "::sort_unstable_by_key", "sort"), (3, "::first", "head"), (7, "::into_iter", "rest")]
    { stop := [9] } [5]
  sequences "compact span" fn_compact 2
    (fun b => [(10, arm (b 0) "Some" "None"), (16, bit (b 1))])
    (fun b => if b 0 then ["read", "join"] ++ (if b 1 then [] else ["flush", "advance"])
      else ["final", "truncate"])
    [(14, "::index", "read"), (15, "::join_if_connected", "join"),
     (18, "::index_mut", "flush"), (19, "(*_31) = move _30", "advance"),
     (11, "::index_mut", "final"), (12, "::truncate", "truncate")]
    { entry := 9, iteration := true } [10, 16]

open Control_bald_elf_replace Control_bald_elf_replace_tables in
private def consumer : IO Unit := do
  require fn_dynamic [(0, "::kinds"), (2, "copy _4.relative"), (2, "sym: const 0u32"),
    (2, "kind: move _8, addend: move _9")]
  decisions "dynamic record" fn_dynamic 1 (fun b => [(1, arm (b 0) "Relative" "Symbolic")])
    (fun b => b 0 && (dynamic 0 0).relative && (dynamic 0 0).symbol == 0)
    [(2, "Relative", true), (3, "Symbolic", false)] {} [1]
  require fn_gone [(0, "Spans}::contains"), (0, "copy _3")]
  require fn_update [(0, "plan::replaced"), (0, "false>(move _15)"), (1, "&_14"),
    (1, "closure#1"), (6, "copy _20.relative"), (6, "&_16"), (6, "move _37, move _39, move _40"),
    (465, "::from_residual")]
  sequences "retirement callback" fn_update 1 (fun b => [(4, residual (b 0))])
    (fun b => ["replaced"] ++ if b 0 then [] else ["kind", "rewrite"])
    [(0, "::replaced", "replaced"), (5, "::kinds", "kind"), (6, "::rewrite", "rewrite")]
    { stop := [7, 465] } [4]

def main : IO Unit := do
  sources
  indexBuild
  consumer
  IO.println "Checked range selection, interval compaction, dynamic records and retirement callbacks."
