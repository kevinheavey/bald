import LinkRollback

open LinkRollback

private def digit (k : Nat) := (decide (k ≥ 5), k % 5)

/-- The default probe runs all three-revision histories over two storage
choices and five transaction outcomes. Identity and permission changes
follow on independent names, with and without existing output bytes. -/
private def histories (permissions : Bool) : List (List (Bool × Nat)) :=
  let triples := (List.range 1000).map fun n =>
    [digit (n / 100), digit (n / 10 % 10), digit (n % 10)]
  triples ++ [false,true].bind fun old =>
    [false,true].bind fun reuse =>
      (List.range (if permissions then 6 else 5)).filterMap fun i =>
        let k := i + 5
        if k == 7 && (!old || reuse) then none
        else some ((if old then [(false,0)] else []) ++ [(reuse,k)])

/-- Exchange is the Linux path for an existing name. Removing the working
file before commit forces the fallback renames. Empty paths model an
earlier blocked sibling or an early rollback, prior to this installation. -/
private def path (prior : Option Nat) (k : Nat) : Trace :=
  if k == 1 || k == 3 then []
  else if k == 9 then
    if prior.isSome then fallbackFailure else [.stat,.statError,.install,.err,.failed]
  else if prior.isSome then [.stat,.exists,.exchange,.swapped,.saved]
  else [.stat,.statError,.install,.installed,.vacant]

private def change : Nat → Change Nat
  | 5 | 8 => .occupied 99
  | 6 => .gone
  | 7 => .backup (some 99)
  | 10 => .removeError
  | _ => .quiet

private def covered (old : Option Nat) (r : Request Nat) :=
  letI : Decidable (Good old r) := by unfold Good Stable; infer_instance
  decide (Good old r)

def main : IO Unit := do
  let input ← IO.getStdin
  let mode := (← input.getLine).trim
  unless mode == "permissions 0" || mode == "permissions 1" do
    throw (IO.userError "expected restore_absent controls")
  let permissions := mode == "permissions 1"
  let tests := histories permissions
  let mut total := 0
  let mut errors := 0
  let mut reversals := 0
  for history in tests do
    let mut old := none
    for (index,(reuse,k)) in history.enum do
      let prior := if reuse then none else old
      let t := path prior k
      let r : Request Nat := ⟨index + 1,reuse,t,true,k == 0⟩
      unless covered old r do throw (IO.userError "unsupported installation assumptions")
      let after := finish old r (change k)
      let callbacks := if r.commit then 1 else if installed t && k != 4 then 2 else 0
      let expected := [prior.getD 0,(staged old r).visible.getD 0,
        after.visible.getD 0,after.saved.getD 0,after.failed.toNat,callbacks]
      let observed := (← input.getLine).trim
      let row := String.intercalate " " (expected.map toString)
      unless observed == row do
        throw (IO.userError s!"row {total}, request {k}, expected {row}, got {observed}")
      old := after.visible
      total := total + 1
      errors := errors + after.failed.toNat
      reversals := reversals + (callbacks == 2).toNat
  unless (← input.getLine).isEmpty do throw (IO.userError "unexpected transaction")
  IO.println s!"Matched {total} ordinary output revisions in {tests.length} histories, {errors} rollback errors, {reversals} retraction pairs."
  if permissions then IO.println "Checked denied removal and hard-link restoration with denied cleanup."
  else IO.println "Directory permissions bypassed. Skipped permission-denial controls."
