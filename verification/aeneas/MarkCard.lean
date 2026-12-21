import MarkMask

/-! Inserting a late root changes exactly one bit. Duplicates preserve
the stored population and the bitmap. -/
open Aeneas Aeneas.Std
namespace Wasm.Marks

theorem marked (w : Word) (i j : Nat) (bound : i < 64) :
    j ∈ hot (w ||| single i) ↔ j ∈ hot w ∨ j = i := by
  rw [mem,mem,mark w i j bound]
  by_cases h : j = i
  · subst j
    simp [bound]
  simp [h]

theorem sameWord (w : Word) (i : Nat) (bound : i < 64) (on : w.getLsbD i = true) :
    w ||| single i = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  apply Bool.eq_iff_iff.mpr
  rw [mark w i j bound]
  exact or_iff_left_of_imp (fun e => e.symm ▸ on)

theorem increment (w : Word) (i : Nat) (bound : i < 64) (off : w.getLsbD i = false) :
    (hot (w ||| single i)).length = (hot w).length + 1 := by
  have fresh : i ∉ hot w := by simp [mem,off]
  have nodup := (increasing (w ||| single i)).nodup
  have other := List.nodup_cons.mpr ⟨fresh,(increasing w).nodup⟩
  have same : (hot (w ||| single i)).Perm (i :: hot w) :=
    List.perm_ext_iff_of_nodup nodup other |>.mpr (by
      intro j
      rw [marked w i j bound,List.mem_cons,or_comm])
  exact same.length_eq

#print axioms marked
#print axioms sameWord
#print axioms increment
end Wasm.Marks
