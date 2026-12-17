import RelrDual
import RelrSparseBytes

namespace Relr.Dual.Compact
open Store FileHistory
variable {α : Type} (gone : α → Bool) {wire : α → List Nat}

theorem placed (w : ∀ a, (wire a).length = 24) (old coming suffix : List α)
    (o size : Nat) (f : File) (prior : holds wire f o old)
    (room : o + 24 * (split gone old coming + suffix.length) ≤ size)
    (s : Schedule (rewrite gone wire o old coming suffix)) :
    let ws := rewrite gone wire o old coming suffix
    let result := store size f (s.workers ++ serial ws s.order)
    result.2 ∧ holds wire result.1 o (compact gone old coming ++ suffix) ∧
      ∀ q, q < o ∨ o + 24 * (split gone old coming + suffix.length) ≤ q → result.1 q = f q := by
  obtain ⟨exactBytes, bound⟩ := rewrite_wire gone w old coming suffix o f prior
  rw [List.length_append, (sparse_exact gone old coming).2.2.2] at bound
  have fits : ∀ a ∈ rewrite gone wire o old coming suffix, stop a ≤ size :=
    fun a ha => Nat.le_trans (bound _ ha).2 room
  dsimp only
  rw [store_scheduled _ _ _ _ s.perm s.sorted _ _ s.parallel fits, commit_ok _ fits]
  refine ⟨rfl, exactBytes, ?_⟩
  intro q outside
  apply Store.frame
  intro a ha
  obtain ⟨start,finish⟩ := bound _ ha
  unfold stop at finish
  omega

end Relr.Dual.Compact
