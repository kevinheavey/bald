import DynCheck

/-! The explicit entry points in DynCheck also guard against an expected
theorem disappearing. Scan every theorem in the imported dynamic modules
so adding a new proof without naming it there cannot evade the axiom check. -/
open Lean

private def included (n : Name) : Bool :=
  n.toString.startsWith "Dyn" || n.toString.startsWith "RelrDynamic"

run_cmd do
  let env ← Lean.getEnv
  -- All roots share one environment. Reuse the visited set of the
  -- standard Lean axiom collector across overlapping dependencies.
  let mut state : Lean.CollectAxioms.State := {}
  let modules := env.header.moduleNames.filter included
  let mut proofs := 0
  for (k,v) in env.constants do
    if !(v matches .thmInfo ..) then continue
    let some i := env.getModuleIdxFor? k | continue
    if !included env.header.moduleNames[i.toNat]! then continue
    proofs := proofs + 1
    let (_, next) := ((Lean.CollectAxioms.collect k).run env).run state
    state := next
    for ax in state.axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {k}"
  if proofs = 0 then throwError "empty dynamic audit"
  logInfo m!"Audited {proofs} theorem declarations across {modules.size} dynamic modules"
