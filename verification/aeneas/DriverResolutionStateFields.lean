import DriverPositiveDiag

/-! The value interface uses the diagnosis extraction's own records. These
are write footprints for successful calls, independent of how a candidate
is selected or whether the call can report a Rust error. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverResolutionState
open bald_resolve_types (Resolution Global)
open DriverPositiveDiag
variable {σ : Type} [Foreign σ]

/-- On GNU, a discarded section alias can turn into an absolute zero.
The caller does not have to establish that the alias list is empty. -/
def AliasWrite (g h : Global (σ := σ)) : Prop :=
  h = g ∨ ((∃ s, g.def = .Section s) ∧
    h = { g with «def» := .Absolute 0#u64 0#u64 0#u8 false })

/-- SHF_EXCLUDE can matter even for Some(None). The callee supplies the
winning input and merged visibility. All other global fields are framed. -/
def RestoreWrite (g h : Global (σ := σ)) : Prop :=
  h = g ∨ ((g.def = .WeakUndef ∨ ∃ src t n w, g.def = .Dynamic src t n w) ∧
    ∃ s v, h = { g with «def» := .Section s, rank := 3#u8, visibility := v })

/-- Includes the file maps, explicit undefined indices, tail, start/stop
markers, values, name index and every other field outside the global vector. -/
structure Writes (edit : Global (σ := σ) → Global (σ := σ) → Prop)
    (a b : Resolution (σ := σ)) : Prop where
  rest : b = { a with globals := b.globals }
  size : b.globals.val.length = a.globals.val.length
  slot : ∀ (i : Nat) g, b.globals.val[i]? = some g →
    ∃ old, a.globals.val[i]? = some old ∧ edit old g

/-- A zeroed alias cannot itself be an unresolved restoration candidate. -/
def OrdinaryWrite (g h : Global (σ := σ)) := AliasWrite g h ∨ RestoreWrite g h

variable {a b c : Resolution (σ := σ)}

theorem compose (aliases : Writes AliasWrite a b) (excluded : Writes RestoreWrite b c) :
    Writes OrdinaryWrite a c := by
  constructor
  · calc
      c = { b with globals := c.globals } := excluded.rest
      _ = { a with globals := c.globals } := by
        exact congrArg (fun r => { r with globals := c.globals }) aliases.rest
  · exact excluded.size.trans aliases.size
  · intro i g atC
    obtain ⟨m,atB,restored⟩ := excluded.slot i g atC
    obtain ⟨old,atA,changed⟩ := aliases.slot i m atB
    refine ⟨old,atA,?_⟩
    rcases restored with rfl | ⟨eligible,write⟩
    · exact .inl changed
    rcases changed with rfl | ⟨_,rfl⟩
    · exact .inr (.inr ⟨eligible,write⟩)
    simp at eligible

theorem transport (writes : Writes OrdinaryWrite a b) (tables : ready a = true) :
    ready b = true := by
  obtain ⟨all,valid⟩ := Bool.and_eq_true_iff.mp tables
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,?_⟩
  · intro g mem
    obtain ⟨i,atB⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨old,atA,change⟩ := writes.slot i g atB
    have clear := List.all_eq_true.mp all old (List.mem_iff_getElem?.mpr ⟨i,atA⟩)
    rcases change with (rfl | ⟨_,rfl⟩) | (rfl | ⟨_,s,v,rfl⟩)
    all_goals first | exact clear | exact (quiet_iff _).mpr (by simp [Quiet])
  · have ids : b.undefined = a.undefined := congrArg (fun r => r.undefined) writes.rest
    rw [ids,writes.size]
    exact valid

#print axioms compose
#print axioms transport
end bald_undefined_diagnose.DriverResolutionState
