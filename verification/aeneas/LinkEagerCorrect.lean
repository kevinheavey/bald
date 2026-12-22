import LinkEagerSelect
import LinkBatchPhysical

/-! A global row identified by its selected file and physical
symbol index supplies the address or size of every live reference.
The shared ID is insensitive to the weak bit once a winner exists. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkRepair.Extracted LinkReference.Batch LinkReference.Defining LinkReference.Extracted
namespace LinkReference.Eager
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {strict : Bool}

theorem correct (mode : GlobalValue.Mode) (ready : prepare r = .ok j)
    (image : Implements j l out) (host : InCore r) (files : FitsFiles j)
    (plain : strict → ∀ k, OrdinaryName j k) :
    Batch.correct (selector strict mode r) j l := by
  intro a live g
  cases named : a.key with
  | none =>
    exact ⟨Binding.nullTarget,rfl,by simp [Addressed,operandValue,Binding.nullTarget,place,named]⟩
  | some k =>
    rw [selects mode l ready image.2.resolved host.inMemory files g k (fun h => plain h k)]
    cases win : lookup j.source.input k with
    | none =>
      rw [lookup_oracle] at win
      have weak := (live_binding image.2 live named).2 win
      exact ⟨weakTarget,by simp [expected,missing,weak],
        by simp [Addressed,operandValue,weakTarget,place,named,win]⟩
    | some d =>
      have assigned := GlobalValue.assigned mode ready image host.inMemory host.direct live named win
      rw [lookup_oracle] at win
      exact ⟨translated l d,by simp [expected,resolved,assigned],addressed image live named win⟩

theorem compatible (mode : GlobalValue.Mode) (l : Layout) (ready : prepare r = .ok j)
    (sound : Sound j.source.input) (host : Binding.InMemory r) (files : FitsFiles j)
    (plain : strict → ∀ k, OrdinaryName j k) :
    CompatibleQueries (selector strict mode r) j l := by
  rintro k u v (rfl | ⟨d,win⟩) g
  · rfl
  rw [decision,decision,selects mode l ready sound host files g k (fun h => plain h k),
      selects mode l ready sound host files g k (fun h => plain h k),win]
  rfl

end LinkReference.Eager
