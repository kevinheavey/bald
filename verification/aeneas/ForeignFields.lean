import Lean

/-! Give a foreign function its value by its name. The runner numbers the functions that a translation leaves out, and the numbers move whenever
one comes or goes. -/
open Lean Meta Elab Tactic

/-- After `constructor` on a class of foreign functions, `foreign_fn f => v` makes `v` the value of the function that the translation calls `f`. -/
elab "foreign_fn " f:ident " => " v:term : tactic => do
  let name ← realizeGlobalConstNoOverloadWithInfo f
  let some body := (← getConstInfo name).value? | throwErrorAt f "{name} has no definition"
  let some field := (body.getUsedConstants.filterMap fun | .str _ s => if s.startsWith "function" then some s else none | _ => none)[0]?
    | throwErrorAt f "{name} is not a foreign function"
  let tag := mkIdent (.mkSimple field)
  evalTactic (← `(tactic| case $tag:ident => exact $v))
