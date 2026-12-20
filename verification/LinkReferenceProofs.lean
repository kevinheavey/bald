import Lean
import LinkReferenceRuntime
import LinkReferenceNames

/-! Check all dependencies of the exported reference results, including
the agreement proofs for the replacement writer and the real ELF reader. -/
open LinkReference
run_cmd do
  let env ← Lean.getEnv
  let mut state : Lean.CollectAxioms.State := {}
  for name in [``link_correct, ``link_complete, ``check_iff, ``roundTrip,
      ``programTable, ``LinkReference.entry, ``image_load, ``refinement,
      ``LinkObjects.key_unique, ``LinkObjects.local_unique, ``LinkObjects.separate_names,
      ``positioned, ``mapped, ``loaded, ``zero_loaded, ``link_loaded,
      ``linked, ``executable_entry, ``verifyAt_iff, ``auditImage_iff, ``audited_link,
      ``audit_agrees, ``revision_agrees, ``LinkReference.compare, ``LinkPlan.Correct.targets, ``LinkObjects.archive_exact] do
    let (_,next) := ((Lean.CollectAxioms.collect name).run env).run state
    state := next
    for ax in state.axioms do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
