import GlobalProgress

/-! Remove each observed write, swap the destinations of every
nonconstant retained switch, and try to introduce a self-loop at
every compiled block. No change may pass the corresponding check. -/
open Aeneas.Control Aeneas.Control.Data Observe Observe.Contract
open Control_bald_layout_assign_values GlobalEffects

private def transpose (a b : Nat) (exit : Exit) : Exit :=
  rename (fun x => if x == a then b else if x == b then a else x) exit

private def replace (pc : Nat) (b : Block) : Chunks :=
  [fn_general.setIfInBounds pc (some b)]

def main : IO Unit := do
  let mut writes := 0
  let mut switches := 0
  let mut loops := 0
  for pc in [:fn_general.size] do
    let some (some b) := fn_general[pc]? | continue
    let some row := data_fn_general.row? pc | throw (IO.userError s!"missing row at {pc}")
    unless check data_fn_general pc && progress blocks data_fn_general accepts pc do
      throw (IO.userError s!"failed positive check at {pc}")
    let cycle := replace pc {b with exit := .jump pc}
    if progress cycle data_fn_general accepts pc then
      throw (IO.userError s!"accepted self-loop at {pc}")
    loops := loops+1
    for w in row, n in [:row.length] do
      if (watch w).isSome then
        let t := data_fn_general.withRow pc (row.eraseIdx n)
        if check t pc then throw (IO.userError s!"accepted removal of {w.place} at {pc}")
        writes := writes+1
    let .switch _ arms other := b.exit | continue
    let a :: rest := arms.map Prod.snd ++ other.toList | continue
    for d in rest do
      if tag a != tag d then
        let changed := replace pc {b with exit := transpose a d b.exit}
        if checkedAt changed data_fn_general events tag graph pc then
          throw (IO.userError s!"accepted swapped successors {a} and {d} at {pc}")
        switches := switches+1
  IO.println s!"Rejected {writes} missing writes, {switches} swapped targets and {loops} cycles in resolve_general."
