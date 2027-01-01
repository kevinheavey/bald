import GlobalRecordPolicy

/-! Mutate the compiled gates and the argument bindings. For every
reversed switch require a concrete valuation that changes the answer. -/
open Aeneas.Control.Boolean Aeneas.Control.Data Observe
open Control_bald_layout_assign Control_bald_layout_assign_symbols Control_bald_performance_policy
namespace GlobalRecords.Mode

private def reverseAt (g : Graph) (recover : Graph → Option Expr)
    (inputs : List String) (pcs : List Nat) : IO Unit := do
  let some tree := recover g | throw (IO.userError "missing decision")
  for pc in pcs do
    let some (.branch arg t f) := g.edge? pc | throw (IO.userError s!"no switch at bb{pc}")
    let edge i := if pc == i then some (Edge.branch arg f t) else g.edge? i
    let some changed := recover {g with edge? := edge} | throw (IO.userError s!"lost decision at bb{pc}")
    unless (List.range (2^inputs.length)).any (fun mask =>
        let read := fun name => mask.testBit (inputs.idxOf name)
        tree.eval read != changed.eval read) do
      throw (IO.userError s!"reversal at bb{pc} had no effect")

def branches : IO Unit := do
  let g := bool_fn_assign
  reverseAt bool_fn_prepare (prep · "_633") ["strip","relocs","incremental"] [297,298]
  reverseAt g relaxing ["riscv","loongarch"] [298]
  reverseAt g plain ["shared","pie","noScript","noVersionScript","noDynamic"] [302,303,305,307]
  reverseAt g fast ["emit","origins","relax","plain","large","moving"] [313,314,315,317,320]
  reverseAt g (fun a => (sizes a).map Prod.fst) ["relax","enough"] [328,331]
  reverseAt g (dispatch · false true false) ["emit","fast"] [371,372]

def operands : IO Unit := do
  let g := bool_fn_assign
  rejectChanges g.writes (request · data_fn_prepare) [
    (170,"_318",.use (.copy "_8.sections.emit_relocs" .bool)),
    (170,"_319",.use (.bool false)),(175,"_342",.use (.bool true))]
  rejectChanges data_fn_prepare (request g.writes) [
    (339,"_724",.use (.copy "_633" .bool)),(339,"_725",.use (.copy "_631" .bool))]
  rejectChanges g.writes tests [
    (297,"_566",.use (.copy "_282.arch" .other)),
    (304,"_572",.other "&_8.version_script"),(306,"_574",.other "&_8.sections.script"),
    (308,"_575",.other "&_8.sections.script"),(318,"_583",.other "&(*_3).gc_dead_globals"),
    (322,"_585",.other "&_23")]
  rejectChanges g.writes (fun t => source {g with writes := t}) [
    (281,"_515",.other "&_24"),(281,"_519",.other "&_23"),(287,"_551",.other "&_23"),
    (355,"_623",.other "&(*_3).gc_dead_globals")]
  rejectChanges g.writes (fun t => sizes {g with writes := t} == some (batchSize,128,128,1)) [
    (331,"_588",.binary .gt (.move "_589" .usize) (.int .usize 128)),
    (331,"_589",.binary (.div .panic) (.move "_592" .usize) (.move "_590" .usize)),
    (332,"_586",.use (.int .usize 127)),(334,"_586",.use (.int .usize 0))]
  rejectChanges data_fn_large (fun t => threshold data_fn_limit t == some 262144) [
    (0,"_4",.use (.copy "_1.large_table_min_symbols" .usize)),
    (0,"_0",.binary .gt (.move "_3" .usize) (.move "_4" .usize))]
  rejectChanges g.writes (fun t => directCall {g with writes := t}) [
    (373,"_652",.other "&mut (*_3).values"),(374,"_656",.use (.copy "_586" .usize)),
    (375,"_660",.other "&(*_3).globals"),(376,"_663",.other "&_576"),(376,"_664",.other "&_600"),
    (376,"_671",.use (.copy "_616" .other)),(376,"_674",.other "&mut _623")]
  rejectChanges g.writes (fun t => generalCall {g with writes := t}) [
    (397,"_689",.other "&mut (*_3).globals"),(399,"_695",.use (.copy "_622" .usize)),
    (399,"_697",.other "&_600"),(399,"_701",.other "&_624")]
  rejectChanges g.writes (fun t => quietCall {g with writes := t}) [
    (421,"_717",.use (.int .usize 0)),(423,"_724",.other "&_564"),(423,"_727",.other "&_624")]
  rejectChanges data_fn_fast (direct fn_fast) [
    (0,"_10",.use (.bool false)),(1,"_14",.other "&mut (*_6)"),
    (3,"_17",.use (.int .usize 0)),(3,"_20",.other "&mut (*_5)")]
  rejectChanges data_fn_general general [
    (0,"_5",.use (.move "_4.1" .other)),(0,"_11",.use (.int .usize 0))]
  rejectChanges data_fn_quiet quiet [
    (0,"_7",.use (.int .usize 0)),(0,"_8",.use (.move "_2.0" .other))]

def examples : IO Unit := do
  let plain : Settings := ⟨false,false,false,false,false,false,false,false,false,false,false⟩
  let script := {plain with script := true}
  let relax := {script with moving := true, riscv := true}
  let check (s : Settings) (n : Nat) (expected : Plan) := do
    unless run s n 2 == some expected do throw (IO.userError s!"unexpected plan for {n} globals")
  unless (run relax 256 0).isNone do throw (IO.userError "accepted zero workers")
  check plain 1 ⟨.fast false,1⟩
  check {plain with strip := true} 1 ⟨.quiet,1⟩
  check {plain with relocs := true} 1 ⟨.general,1⟩
  check {plain with incremental := true} 1 ⟨.general,1⟩
  check script 262143 ⟨.general,1⟩
  check script 262144 ⟨.fast false,1⟩
  check {script with moving := true} 262144 ⟨.general,1⟩
  check relax 255 ⟨.fast true,1⟩
  check relax 256 ⟨.fast true,128⟩
  check {relax with strip := true} 256 ⟨.quiet,128⟩

end GlobalRecords.Mode

def main : IO Unit := do
  GlobalRecords.Mode.branches
  GlobalRecords.Mode.operands
  GlobalRecords.Mode.examples
  IO.println "Checked global record flags, resolver selection, paired arguments and task sizes."
