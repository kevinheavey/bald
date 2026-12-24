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
  reverseAt bool_fn_prepare (prep · "_551") ["strip","relocs","incremental"] [265,266]
  reverseAt g relaxing ["riscv","loongarch"] [282]
  reverseAt g plain ["shared","pie","noScript","noVersionScript","noDynamic"] [286,287,289,291]
  reverseAt g fast ["emit","origins","relax","plain","large","moving"] [297,298,299,301,304]
  reverseAt g (fun a => (sizes a).map Prod.fst) ["relax","enough"] [312,315]
  reverseAt g (dispatch · false true false) ["emit","fast"] [340,341]

def operands : IO Unit := do
  let g := bool_fn_assign
  rejectChanges g.writes (request · data_fn_prepare) [
    (160,"_301",.use (.copy "_8.sections.emit_relocs" .bool)),
    (160,"_302",.use (.bool false)),(165,"_325",.use (.bool true))]
  rejectChanges data_fn_prepare (request g.writes) [
    (307,"_642",.use (.copy "_551" .bool)),(307,"_643",.use (.copy "_549" .bool))]
  rejectChanges g.writes tests [
    (281,"_542",.use (.copy "_265.arch" .other)),
    (288,"_548",.other "&_8.version_script"),(290,"_550",.other "&_8.sections.script"),
    (292,"_551",.other "&_8.sections.script"),(302,"_559",.other "&(*_3).gc_dead_globals"),
    (306,"_561",.other "&_23")]
  rejectChanges g.writes (fun t => source {g with writes := t}) [
    (265,"_491",.other "&_24"),(265,"_495",.other "&_23"),(271,"_527",.other "&_23"),
    (339,"_599",.other "&(*_3).gc_dead_globals")]
  rejectChanges g.writes (fun t => sizes {g with writes := t} == some (batchSize,128,128,1)) [
    (315,"_564",.binary .gt (.move "_565" .usize) (.int .usize 128)),
    (315,"_565",.binary (.div .panic) (.move "_568" .usize) (.move "_566" .usize)),
    (316,"_562",.use (.int .usize 127)),(318,"_562",.use (.int .usize 0))]
  rejectChanges data_fn_large (fun t => threshold data_fn_limit t == some 262144) [
    (0,"_4",.use (.copy "_1.large_table_min_symbols" .usize)),
    (0,"_0",.binary .gt (.move "_3" .usize) (.move "_4" .usize))]
  rejectChanges g.writes (fun t => directCall {g with writes := t}) [
    (342,"_611",.other "&mut (*_3).values"),(343,"_615",.use (.copy "_562" .usize)),
    (344,"_619",.other "&(*_3).globals"),(345,"_622",.other "&_552"),(345,"_623",.other "&_576")]
  rejectChanges g.writes (fun t => generalCall {g with writes := t}) [
    (365,"_642",.other "&mut (*_3).globals"),(367,"_648",.use (.copy "_598" .usize)),
    (367,"_650",.other "&_576")]
  rejectChanges g.writes (fun t => quietCall {g with writes := t}) [
    (389,"_669",.use (.int .usize 0)),(391,"_676",.other "&_540")]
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
