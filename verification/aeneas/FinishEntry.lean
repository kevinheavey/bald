import LayoutAssignFinish

/-! Where a program starts, for every kind of output: `finish` takes the value of the global with the name of
the entry. The layout gives a missing definition another address (`missing_entry`). -/
open Aeneas Aeneas.Std Result bald_layout_assign_finish bald_layout_assign_finish.bald_resolve_types
namespace FinishEntry
variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Name (σ : Type) [Foreign σ] := Global (σ := σ)

/-- An input file, the command line or the linker defines the global. -/
def Defined (g : Name σ) : Prop := g.def ≠ .WeakUndef ∧ g.def ≠ .DeferredUndef ∧ ∀ s t n w, g.def ≠ .Dynamic s t n w

variable {T : Type} {inst : core.ops.function.FnOnce T DynamicSource (Option Std.U64)} {f : T} {g : Name σ}
  {v : bald_input_types.SymbolValue} {lld : Bool}

omit [Calls σ] in
private theorem taken (some_ : g.def ≠ .DeferredUndef) : Global.value g v = ok (some v) := by
  unfold Global.value
  cases h : g.def <;> first
    | exact absurd h some_
    | simp [core.bool.Bool.then,Global.value.closure.Insts.CoreOpsFunctionFnOnceTupleU64.call_once,
        bald_input_types.SymbolValue.resolved_value]

/-- **A defined entry has the value of its global.** -/
theorem own (d : Defined g) : entry.defined inst g v lld f = ok (some v) := by
  have run := taken (v := v) d.2.1
  unfold entry.defined
  cases h : g.def with
  | WeakUndef => exact absurd h d.1
  | DeferredUndef => exact absurd h d.2.1
  | Dynamic s t n w => exact absurd h (d.2.2 s t n w)
  | _ => exact run

/-- A name that only the entry itself mentions has no definition. -/
theorem missing (weak : g.def = .WeakUndef) (forced : g.strong = 1#u32) : entry.defined inst g v lld f = ok none := by
  have mark : Global.strong_ref g = ok (some .Forced) := by
    cases g
    cases forced
    rfl
  unfold entry.defined
  simp [weak,mark]

/-- A definition in a shared library: GNU mode asks `dependency`, and LLD mode takes the value of the global. -/
theorem library {s : DynamicSource} {t n w} (from_ : g.def = .Dynamic s t n w) :
    entry.defined inst g v false f = inst.call_once f s ∧
      (∀ d, s.dso = ok (some d) → entry.defined inst g v true f = ok (some v)) ∧
      (s.dso = ok none → entry.defined inst g v true f = ok none) := by
  have run := taken (g := g) (v := v) (by rw [from_]; simp)
  unfold entry.defined
  simp only [from_]
  exact ⟨by simp,fun d h => by simp [h,core.option.Option.is_none,run],fun h => by simp [h,core.option.Option.is_none]⟩

/-- Only Thumb code changes the address. -/
theorem started (x : Std.U64) : entry.address x false = ok x ∧ entry.address x true = ok (x ||| 1#u64) := by
  simp [entry.address]

#print axioms own
#print axioms missing
#print axioms library
#print axioms started
end FinishEntry
