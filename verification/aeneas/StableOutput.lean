import StableSlot
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Nodup

/-! The scatter loop fixes one new slot per input. Its initial contents
are immaterial. The same specification holds if the input was sorted and
the algorithm returned the identity permutation immediately. -/
namespace Wasm.Stable

def placed (xs : List Seg) (n : Nat) (out : List Nat) :=
  out.length = xs.length ∧
    ∀ i, i < n → ∀ x, xs[i]? = some x → out[position xs i x]? = some i

variable {xs : List Seg} {out : List Nat}

theorem extend {n : Nat} (old : placed xs n out) {x : Seg} (hit : xs[n]? = some x) :
    placed xs (n+1) (out.set (position xs n x) n) := by
  refine ⟨by simp [old.1],?_⟩
  intro i lt y prior
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with earlier | rfl
  · rw [List.getElem?_set_ne (distinct prior hit earlier).symm]
    exact old.2 i earlier y prior
  · rw [Option.some.inj (prior.symm.trans hit)]
    exact List.getElem?_set_self (by rw [old.1]; exact room hit)

theorem identity (order : sorted xs) : placed xs xs.length (List.range xs.length) := by
  refine ⟨List.length_range,?_⟩
  intro i lt x atI
  rw [fixed order atI,List.getElem?_range lt]

theorem permutation (h : placed xs xs.length out) :
    out.Perm (List.range xs.length) := by
  have covers : List.range xs.length ⊆ out := by
    intro i m
    have inside := List.mem_range.mp m
    exact List.mem_of_getElem? (h.2 i inside _ (List.getElem?_eq_getElem inside))
  exact ((List.nodup_range.subperm covers).perm_of_length_le (by simp [h.1])).symm

theorem unique (h : placed xs xs.length out) {i j : Nat} {x : Seg} (atI : xs[i]? = some x) :
    out[j]? = some i ↔ j = position xs i x := by
  have lt := (List.getElem?_eq_some_iff.mp atI).choose
  have run := h.2 i lt _ atI
  refine ⟨fun eq => ?_,fun eq => eq.symm ▸ run⟩
  have once := (permutation h).nodup_iff.mpr List.nodup_range
  obtain ⟨_,left⟩ := List.getElem?_eq_some_iff.mp eq
  obtain ⟨_,right⟩ := List.getElem?_eq_some_iff.mp run
  exact once.getElem_inj_iff.mp (left.trans right.symm)

theorem relative (h : placed xs xs.length out) {i j a b : Nat} {x y : Seg}
    (xi : xs[i]? = some x) (yj : xs[j]? = some y)
    (left : out[a]? = some i) (right : out[b]? = some j) :
    a < b ↔ key x < key y ∨ key x = key y ∧ i < j := by
  rw [(unique h xi).mp left,(unique h yj).mp right,priority xi yj]

#print axioms extend
#print axioms identity
#print axioms permutation
#print axioms unique
#print axioms relative
end Wasm.Stable
