import LinkBatchLookup
import LinkBatchSymbols

/-! A winner suppresses the weak fallback. Only a missing name can
make two references to the same spelling disagree. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted
open LinkLayout LinkObjects LinkPlan LinkResolve LinkReference.Binding
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

abbrev Query := Option Nat × Bool

/-- The two input queries have the same destination for every initial
Rust global. They need not have the same undefined-weak bit. -/
def Equivalent (select : SelectorFn) (j : Job) (l : Layout) (a b : Query) :=
  ∀ g, decision select j l g a = decision select j l g b

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray}
  {keep : Selection.Eliminate} {k : Nat} {d : Defn}

theorem winner_query (ready : prepare r = .ok j) (image : Implements j l out)
    (masked : keep (select j.source.input) = ok (unmasked j.source.input))
    (assign : AssignFn) (winner : lookup j.source.input k = some d) (u v : Bool) :
    Equivalent (usingAssignment keep assign) j l (some k,u) (some k,v) := by
  intro g
  have chosen : (spec (candidates j.source.input k)).winner = some d := by
    rwa [lookup_oracle] at winner
  simp only [decision,usingAssignment,usingSelection,Selection.catalog_ok ready masked,bind_ok,
    Interleaved.selected ready image.2.resolved,Interleaved.expected,chosen]
  cases (spec (candidates j.source.input k)).collision <;> rfl

theorem missing_query (ready : prepare r = .ok j) (image : Implements j l out)
    (masked : keep (select j.source.input) = ok (unmasked j.source.input))
    (assign : AssignFn) (missing : lookup j.source.input k = none) (g : Global) :
    decision (usingAssignment keep assign) j l g (some k,false) = none ∧
    decision (usingAssignment keep assign) j l g (some k,true) = some weakTarget := by
  have noWinner : (spec (candidates j.source.input k)).winner = none := by
    rwa [lookup_oracle] at missing
  have clean : (spec (candidates j.source.input k)).collision = false := by
    have count := image.2.resolved.1 k
    simp only [spec,decide_eq_false_iff_not]
    omega
  simp [decision,usingAssignment,usingSelection,Selection.catalog_ok ready masked,
    Interleaved.selected ready image.2.resolved,Interleaved.expected,clean,noWinner]

/-- Exact criterion for using a common destination at this name,
including cases where neither occurrence has a relocation. -/
theorem same_destination_iff (ready : prepare r = .ok j) (image : Implements j l out)
    (masked : keep (select j.source.input) = ok (unmasked j.source.input))
    (assign : AssignFn) (k : Nat) (u v : Bool) (g : Global) :
    decision (usingAssignment keep assign) j l g (some k,u) =
      decision (usingAssignment keep assign) j l g (some k,v) ↔
    u = v ∨ ∃ d, lookup j.source.input k = some d := by
  cases h : lookup j.source.input k with
  | some d => exact ⟨fun _ => .inr ⟨d,rfl⟩,fun _ => winner_query ready image masked assign h u v g⟩
  | none =>
    obtain ⟨strong,weak⟩ := missing_query ready image masked assign h g
    cases u <;> cases v <;> simp [strong,weak]

end LinkReference.Batch
