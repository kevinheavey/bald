import Lean
import ClaimStages
import DriverStages
import LinkReferenceSystemEquivalence
open Lean Elab Command Meta
/-- All definitions of this repository that the statement rests on, without proofs. -/
partial def closure (env : Environment) (start : Array Name) (stop : Array Name := #[]) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := start
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || stop.contains n then continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i]!
    if [`Init,`Std,`Lean].contains m.getRoot then continue
    let some info := env.find? n | continue
    if info matches .thmInfo _ then continue
    seen := seen.insert n
    todo := todo ++ info.type.getUsedConstants
    match info with
    | .defnInfo d => todo := todo ++ d.value.getUsedConstants
    | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
    | .inductInfo d => todo := todo ++ d.ctors.toArray
    | .ctorInfo d => todo := todo.push d.induct
    | _ => pure ()
  return seen
def lines (env : Environment) (names : NameSet) : CommandElabM (Std.HashMap (Name × Nat) Unit) := do
  let mut found := {}
  for n in names do
    let some i := env.getModuleIdxFor? n | continue
    let some r ← findDeclarationRanges? n | continue
    for l in [r.range.pos.line:r.range.endPos.line+1] do found := found.insert (env.header.moduleNames[i]!,l) ()
  return found
def report (title : String) (names : NameSet) (without : Std.HashMap (Name × Nat) Unit := {}) : CommandElabM (Std.HashMap (Name × Nat) Unit) := do
  let ls ← lines (← getEnv) names
  let new := ls.toList.filter (!without.contains ·.1)
  let mut by_ : NameMap Nat := {}
  for ((m,_),_) in new do by_ := by_.insert m ((by_.find? m).getD 0 + 1)
  logInfo m!"{title}: {names.toList.length} constants, {ls.size} lines, {new.length} of them new, in {by_.toList.length} modules\n{(by_.toList.mergeSort (fun a b => b.2 ≤ a.2)).take 14}"
  return ls
run_cmd do
  let env ← getEnv
  let ty (n : Name) := ((env.find? n).map (·.type.getUsedConstants)).getD #[]
  let q := `LinkReference.Equivalence
  let bare ← report "claim without the Lean linker's own run" (closure env #[q ++ `SystemEquivalentIf] #[q ++ `reference])
  for n in [`AsksSystem,`Clashes,`Shows,`Excused] do discard <| report s!"  {n}" (closure env #[q ++ n] #[q ++ `reference])
  let claim ← report "claim SystemEquivalentIf" (closure env #[q ++ `SystemEquivalentIf]) bare
  let _ ← report "driver_system with its assumptions" (closure env (ty (q ++ `driver_system))) claim
  let _ ← report "Lean linker" (closure env #[q ++ `reference]) claim
