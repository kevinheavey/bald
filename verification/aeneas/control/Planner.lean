import Decision
import RelrPlannerMir
import Control_bald_elf_replace_plan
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
  consumer
  IO.println "Checked range selection, dynamic records and retirement callbacks."
