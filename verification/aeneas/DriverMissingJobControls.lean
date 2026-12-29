import DriverMissingJob

/-! Negative controls for the cursor and the checked invocation. -/
namespace LinkReference.Equivalence.DriverMissingJob
open bald_undefined_diagnose DriverRefusalJob DriverProductionRefusal
open DriverProductionRoot.Bald (Types)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

variable {σ α β γ τ ω μ : Type} [Foreign σ] [bald_script_gc_roots.Foreign α]
  [bald_elf_section_edits.Foreign β] [bald_elf_reserved_symbols.Foreign γ]
  [bald_elf_lto_diagnostics.Foreign τ] [bald_elf_lto_diagnostics.Calls τ]
  [bald_resolve_shard_state.Foreign ω] [SharedTypes.Foreign μ]
  {i : BaldStage.Inner} {ε G P R D L : Type}
  (r : DriverProductionObserve.Native (Types i μ) ε G P R D L)
  (site : P → Site σ α β γ τ ω) (resolution : R → Res σ) (pop : P)
  (p : BaldStage.Program μ)

theorem failedBind {e} (failed : r.bind pop = .error e) :
    lookup r site resolution pop p = none := by
  simp [lookup,failed,Except.toOption]

/-- Even when two resolutions have identical compared columns, the
returned job has the full restored state from this bind. -/
theorem exactCursor {a} {j : Job σ} (bound : r.bind pop = .ok a)
    {script : (site pop).caller.script = none}
    (before : Before (installed (site pop) (resolution a) script)
      (resolution a) (resolution a) (resolution a))
    (hit : lookup r site resolution pop p = some j) :
    j = (site pop).caller.job (resolution a) ∧ source p = target j := by
  simp only [lookup,bound,Except.toOption,Option.bind_eq_bind,Option.bind_some,dite_eq_left script] at hit
  obtain ⟨_,measures,columns⟩ := selectedExactly hit
  exact ⟨Option.some.inj (measures.symm.trans (measured before).2.2.2.2.2),columns⟩

theorem wrongSlots {a} (bound : r.bind pop = .ok a)
    {script : (site pop).caller.script = none}
    (before : Before (installed (site pop) (resolution a) script)
      (resolution a) (resolution a) (resolution a))
    (changed : (source p).slots ≠ (target ((site pop).caller.job (resolution a))).slots) :
    lookup r site resolution pop p = none := by
  cases hit : lookup r site resolution pop p with
  | none => rfl
  | some j =>
    obtain ⟨rfl,columns⟩ := exactCursor r site resolution pop p bound before hit
    exact absurd (congrArg Columns.slots columns) changed

#print axioms failedBind
#print axioms exactCursor
#print axioms wrongSlots
end LinkReference.Equivalence.DriverMissingJob
