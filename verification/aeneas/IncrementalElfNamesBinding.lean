import IncrementalElfNamesClear
import LinkBindingRefines

/-! Replay ordinary command-order definitions through the translated full
selector. No earlier archive, multiple-definition option or pending demand
is needed. The selector carries the actual file and absolute symbol id. -/
open Aeneas Aeneas.Std Result
open bald_resolve_binding bald_resolve_binding.bald_input_types bald_resolve_binding.bald_resolve_types
open LinkBinding.Extracted
namespace IncrementalElfNames
set_option maxHeartbeats 1000000

def Row.source (r : Row) : InputSymbolId := ⟨r.file,r.symbol.sym⟩

def choose (g : Global) (r : Row) :=
  bald_resolve_binding.select (BuiltinFn ..) (BuiltinFnOnce ..) g r.source
    (if r.symbol.weak then 2#u8 else 1#u8) ⟨false,false⟩ false
    (fun _ => ok false) (fun _ => ok ())

def replay : List Row → Global → Result (Option Global)
  | [],g => ok (some g)
  | r :: rs,g => do
    let (collision,next) ← choose g r
    if collision.isSome then ok none else replay rs next

private theorem step (g : Global) (prior : InputSymbolId) (r : Row) (rank : LinkBinding.Mir.Rank)
    (clean : g.strong = 0#u32) (eligible : rank ≠ .strong ∨ r.symbol.weak = true) :
    choose (initial g prior rank) r = ok (none,
      if !r.symbol.weak then initial g r.source .strong
      else if rank = .undef then initial g r.source .weak else initial g prior rank) := by
  have eq := ordinary g prior r.source rank r.symbol.weak false false false
    (fun _ => ok false) (fun _ => ok ())
  unfold run at eq
  unfold choose
  rw [eq]
  have zero : (initial g prior .undef).strong_ref = ok none := by
    unfold Global.strong_ref
    simp only [initial,clean]
    rfl
  cases rank <;> cases h : r.symbol.weak <;>
    simp [h] at eligible <;>
    simp [projected,zero,demand,LinkBinding.Mir.select,applyUpdate] <;>
    simp [initial] <;> exact ⟨rfl,rfl⟩

private theorem kept (g : Global) (clean : g.strong = 0#u32) (id : InputSymbolId)
    (rs : List Row) (empty : strong rs = []) :
    replay rs (initial g id .strong) = ok (some (initial g id .strong)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.symbol.weak with
    | false => simp [strong,h] at empty
    | true =>
      rw [replay,step g id r .strong clean (.inr h)]
      simpa [h] using ih (by simpa [strong,h] using empty)

theorem replay_unique (g : Global) (clean : g.strong = 0#u32) (rs : List Row) (r : Row)
    (one : strong rs = [r]) (prior : InputSymbolId) (rank : LinkBinding.Mir.Rank) (low : rank ≠ .strong) :
    replay rs (initial g prior rank) = ok (some (initial g r.source .strong)) := by
  induction rs generalizing prior rank with
  | nil => simp [strong] at one
  | cons x xs ih =>
    rw [replay,step g prior x rank clean (.inl low)]
    cases h : x.symbol.weak with
    | false =>
      simp [strong,h] at one
      obtain ⟨rfl,empty⟩ := one
      simp [kept g clean _ xs (by simpa [strong] using empty)]
    | true =>
      have tail : strong xs = [r] := by simpa [strong,h] using one
      cases rank with
      | strong => contradiction
      | undef => simpa [h] using ih tail x.source .weak (by decide)
      | weak => simpa [h] using ih tail prior .weak (by decide)

#print axioms replay_unique
end IncrementalElfNames
