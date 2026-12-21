import DynCheck

/-! The explicit entry points in DynCheck also guard against an expected
theorem disappearing. Scan every theorem in the imported dynamic modules
so adding a new proof without naming it there cannot evade the axiom check. -/
open Lean

private def included (n : Name) : Bool :=
  n.toString.startsWith "Dyn" || n.toString.startsWith "RelrDynamic" ||
    n.toString.startsWith "LinkReferenceDynamic"

run_cmd do
  let env ← Lean.getEnv
  let modules := env.header.moduleNames.filter included
  let mut proofs := 0
  for (k,v) in env.constants do
    if !(v matches .thmInfo ..) then continue
    let some i := env.getModuleIdxFor? k | continue
    if !included env.header.moduleNames[i.toNat]! then continue
    proofs := proofs + 1
    for ax in ← Lean.collectAxioms k do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {k}"
  if proofs = 0 then throwError "empty dynamic audit"
  logInfo m!"Audited {proofs} theorem declarations across {modules.size} dynamic modules"
