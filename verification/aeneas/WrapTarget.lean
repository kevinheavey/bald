import WrapPolicy
import Wrap

/-! Check both literal prefixes against Rust's actual fallback closure. -/
open Aeneas Aeneas.Std Result Wasm.Text wrap
namespace Wasm.Wrap

def aliasOf (s : Str) := if marked (bytes s) then some (Str.dropBytes s 7) else none

theorem aliasBytes (s : Str) : (aliasOf s).map bytes = target (bytes s) := by
  unfold aliasOf target
  split <;> simp [remaining]

theorem lookup (s : Str) : alias_target s = ok (aliasOf s) := by
  simp only [alias_target,strip,core.option.Option.or_else,bind_ok,
    alias_target.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str.call_once,
    aliasOf,marked,← show real = bytes (toStr "__real_") from rfl,
    ← show wrapper = bytes (toStr "__wrap_") from rfl,realLength,wrapLength]
  by_cases h : real.isPrefixOf (bytes s) = true <;> simp [h]

theorem result (s : Str) :
    ∃ r, alias_target s = ok r ∧
      (∀ t, r.map bytes = some t ↔ bytes s = real ++ t ∨ bytes s = wrapper ++ t) ∧
      ∀ t, r = some t → (bytes t).length + 7 = (bytes s).length ∧
        ∀ i : Nat, (bytes t)[i]? = (bytes s)[i + 7]? := by
  refine ⟨_,lookup s,fun t => by rw [aliasBytes,complete],?_⟩
  intro t h
  have eq := (complete (bytes s) (bytes t)).mp (by rw [← aliasBytes,h]; rfl)
  constructor
  · rcases eq with eq|eq <;> rw [eq,List.length_append] <;>
      simp [realLength,wrapLength,Nat.add_comm]
  · intro i
    unfold aliasOf at h
    split at h
    · cases Option.some.inj h
      rw [remaining,List.getElem?_drop,Nat.add_comm]
    · simp at h

#print axioms aliasBytes
#print axioms lookup
#print axioms result
end Wasm.Wrap
