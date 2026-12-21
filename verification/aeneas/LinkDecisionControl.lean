import LinkDecisionOperands

/-! Trace normal exits and both arms of every loop branch through
typed data rows. Drop glue has no comparison or append effect.
The gap cap is read from the code, including its fallback edge. -/
namespace LinkPatch.Comparison
open Aeneas.Control Control_bald_input_patch_compare

private def step (state : Env × List Term) (w : Data.Write) : Option (Env × List Term) := do
  let value ← rhs state.1 w.value
  let actions := match w.value,value with
    | .call ..,.first | .call ..,.pushed | .call ..,.equal | .call ..,.suffix => value::state.2
    | _,_ => state.2
  return ((w.place,value)::state.1,actions)

private def live : Op → Bool
  | .drop _ => false
  | _ => true

private def placeOf : Op → Option String
  | .call name _ | .assign name _ => some name
  | _ => none

private def walk (p : Program) (t : Data.Table) (e : Env) (lo hi : Nat) (exit : Exit)
    (calls : List Term) : Option Env := do
  let mut state := (e,[])
  for pc in [lo:hi+1] do
    let some block ← p[pc]? | none
    let row ← t.row? pc
    guard ((block.ops.filter live).mapM placeOf = some (row.map (·.place)))
    guard (block.exit = if pc == hi then exit else .jump (pc+1))
    state ← row.foldlM step state
  guard (state.2 = calls)
  return state.1

private def branch (name : String) (a b : Nat) :=
  Exit.switch (.value ("move " ++ name)) [("true",a),("false",b)] none

private def next (name : String) (a b : Nat) :=
  Exit.switch (.variant name)
    [("core::option::Option::None",a),("core::option::Option::Some",b)] none

private def unchanged (e : Env) (required : Env) :=
  required.all fun (k,v) => e.lookup k == some v

/-- matches_output after successful source and output lookups with
no relaxations. Mismatches return false before visiting the suffix. -/
def boolean (p : Program) (t : Data.Table) : Option Unit := do
  let path := walk p t
  let start ← path [("_1",.windows),("(_25.0 as variant core::option::Option::Some)._0",.input),
    ("(_25.1 as variant core::option::Option::Some)._0",.prior)] 13 15 (.jump 16) []
  let keep := [("_23",Term.input),("_24",.prior),("_45",.table)]
  guard (unchanged start (("_41",.zero)::keep))
  let loop ← path (("_41",.cursor)::keep) 16 17 (next "_46" 18 22) [.first]
  let tail ← path loop 18 21 (.jump 38) [.suffix]
  let done ← path tail 38 38 .ret []
  guard (done.lookup "_0" = some .suffix)
  let test ← path loop 22 22 (branch "_55" 23 29) []
  guard (test.lookup "_55" = some .more)
  let cmp ← path test 23 26 (branch "_58" 27 28) [.equal]
  guard (cmp.lookup "_58" = some .equal)
  let err ← path cmp 28 28 (.jump 35) []
  let back ← path err 35 35 (.jump 37) []
  let stop ← path back 37 38 .ret []
  guard (stop.lookup "_0" = some .mismatch)
  let copied ← path cmp 27 27 (.jump 30) []
  let skip ← path test 29 29 (.jump 30) []
  for before in [copied,skip] do
    let after ← path before 30 31 (.jump 16) []
    guard (unchanged after (("_41",.advanced)::keep))

/-- changed_gaps after successful slice lookup. A full accumulator
must return None. A successful exit returns the entire vector. -/
def bounded (p : Program) (t : Data.Table) : Option Nat := do
  let path := walk p t
  let start ← path [("_1",.windows),("_6",.size),("_17",.input),
    ("(_43 as variant core::ops::control_flow::ControlFlow::Continue)._0",.prior)]
    19 23 (.jump 24) []
  let keep := [("_17",Term.input),("_42",.prior),("_69",.chain),("_59",.copies)]
  guard (unchanged start (("_60",.zero)::keep))
  let loop ← path (("_60",.cursor)::keep) 24 25 (next "_70" 26 31) [.first]
  let complete ← path loop 26 30 (.jump 75) []
  let done ← path complete 75 75 .ret []
  guard (done.lookup "_0" = some .kept)
  let test ← path loop 31 31 (branch "_79" 32 45) []
  guard (test.lookup "_79" = some .more)
  let cmp ← path test 32 35 (branch "_82" 36 37) [.equal]
  guard (cmp.lookup "_82" = some .equal)
  let limit ← path cmp 37 38 (branch "_97" 39 43) []
  let some (.limit n) := limit.lookup "_97" | none
  let full ← path limit 39 42 (.jump 62) []
  let full ← path full 62 62 (.jump 65) []
  let full ← path full 65 65 (.jump 71) []
  let full ← path full 71 71 (.jump 74) []
  let decline ← path full 74 75 .ret []
  guard (decline.lookup "_0" = some .fallback)
  let write ← path limit 43 44 (.jump 46) [.pushed]
  let same ← path cmp 36 36 (.jump 46) []
  let skip ← path test 45 45 (.jump 46) []
  for before in [write,same,skip] do
    let after ← path before 46 47 (.jump 24) []
    guard (unchanged after (("_60",.advanced)::keep))
  return n

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem checks : boolean fn_matches data_fn_matches = some () := by decide +kernel
theorem capacity : bounded fn_gaps data_fn_gaps = some 8 := by decide +kernel

end LinkPatch.Comparison
