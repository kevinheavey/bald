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
  reverseAt bool_fn_prepare (prep · "_563") ["strip","relocs","incremental"] [261,262]
  reverseAt g relaxing ["riscv","loongarch"] [290]
  reverseAt g plain ["shared","pie","noScript","noVersionScript","noDynamic"] [294,295,297,299]
  reverseAt g fast ["emit","origins","relax","plain","large","moving"] [305,306,307,309,312]
  reverseAt g (fun a => (sizes a).map Prod.fst) ["relax","enough"] [320,323]
  reverseAt g (dispatch · false true false) ["emit","fast"] [348,349]

def operands : IO Unit := do
  let g := bool_fn_assign
  rejectChanges g.writes (request · data_fn_prepare) [
    (168,"_315",.use (.copy "_8.sections.emit_relocs" .bool)),
    (168,"_316",.use (.bool false)),(173,"_339",.use (.bool true))]
  rejectChanges data_fn_prepare (request g.writes) [
    (303,"_654",.use (.copy "_563" .bool)),(303,"_655",.use (.copy "_561" .bool))]
  rejectChanges g.writes tests [
    (289,"_555",.use (.copy "_279.arch" .other)),
    (296,"_561",.other "&_8.version_script"),(298,"_563",.other "&_8.sections.script"),
    (300,"_564",.other "&_8.sections.script"),(310,"_572",.other "&(*_3).gc_dead_globals"),
    (314,"_574",.other "&_23")]
  rejectChanges g.writes (fun t => source {g with writes := t}) [
    (273,"_504",.other "&_24"),(273,"_508",.other "&_23"),(279,"_540",.other "&_23"),
    (347,"_612",.other "&(*_3).gc_dead_globals")]
  rejectChanges g.writes (fun t => sizes {g with writes := t} == some (batchSize,128,128,1)) [
    (323,"_577",.binary .gt (.move "_578" .usize) (.int .usize 128)),
    (323,"_578",.binary (.div .panic) (.move "_581" .usize) (.move "_579" .usize)),
    (324,"_575",.use (.int .usize 127)),(326,"_575",.use (.int .usize 0))]
  rejectChanges data_fn_large (fun t => threshold data_fn_limit t == some 262144) [
    (0,"_4",.use (.copy "_1.large_table_min_symbols" .usize)),
    (0,"_0",.binary .gt (.move "_3" .usize) (.move "_4" .usize))]
  rejectChanges g.writes (fun t => directCall {g with writes := t}) [
    (350,"_624",.other "&mut (*_3).values"),(351,"_628",.use (.copy "_575" .usize)),
    (352,"_632",.other "&(*_3).globals"),(353,"_635",.other "&_565"),(353,"_636",.other "&_589")]
  rejectChanges g.writes (fun t => generalCall {g with writes := t}) [
    (373,"_655",.other "&mut (*_3).globals"),(375,"_661",.use (.copy "_611" .usize)),
    (375,"_663",.other "&_589")]
  rejectChanges g.writes (fun t => quietCall {g with writes := t}) [
    (397,"_682",.use (.int .usize 0)),(399,"_689",.other "&_553")]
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
