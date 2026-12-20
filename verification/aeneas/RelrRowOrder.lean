import RelrRowEffect
import RelrRanks

/-! X130–X131. Swapping records in the middle of a speculative edit can
change a packed addend. Residual RELA records retain their original order. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode History

def untouched (loc : Locate) (k : Std.U32) (q : Nat) (rs : List Rela) : Prop :=
  ∀ r ∈ rs, hits loc k q r = false

/-- The first common overwrite makes the two remaining folds identical.
Until then each staged word retains its own original value. -/
theorem commonSuffix (loc : Locate) (k : Std.U32) (q x y : Nat) (rs : List Rela) :
    let left := rs.foldl (update loc k q) x
    let right := rs.foldl (update loc k q) y
    (left ≠ right ↔ x ≠ y ∧ untouched loc k q rs) ∧
    (left ≠ right → left = x ∧ right = y) := by
  induction rs with
  | nil => simp [untouched]
  | cons r rs ih =>
    have step : untouched loc k q (r :: rs) ↔
        hits loc k q r = false ∧ untouched loc k q rs := by simp [untouched]
    cases h : hits loc k q r
    · simpa only [step, h, true_and, List.foldl_cons, update, Bool.false_eq_true, ite_false] using ih
    · simp [step, h, update]

/-- The places include duplicate writes. Every permutation preserves both
ranks, the mapping failure flag and the entire encoded table, even if
the plan will be refused. -/
theorem samePlan (loc : Locate) (k : Std.U32) (q : Nat) (old : List Std.U64)
    (xs ys : List Rela) (perm : xs.Perm ys) :
    let a := old ++ placed loc k xs
    let b := old ++ placed loc k ys
    a.Perm b ∧ allMapped loc k xs = allMapped loc k ys ∧
    below q (a.map UScalar.val) = below q (b.map UScalar.val) ∧
    below (q+1) (a.map UScalar.val) = below (q+1) (b.map UScalar.val) ∧
    data a = data b := by
  have ps := perm.filter (fun r => decide (packs k r))
  have eq := ((ps.filter fun r => (loc r.offset).isSome).map Rela.offset).append_left old
  have sites := eq.map UScalar.val
  refine ⟨eq, ps.all_eq, sites.countP_eq _, sites.countP_eq _, ?_⟩
  have same : canonical ((old ++ placed loc k xs).map UScalar.val) =
      canonical ((old ++ placed loc k ys).map UScalar.val) :=
    List.Pairwise.eq_of_mem_iff (canonical_sorted _) (canonical_sorted _)
      (fun _ => by rw [canonical_mem, canonical_mem]; exact sites.mem_iff)
  simp only [data, same]

/-- Any prefix and suffix, with no assumptions about the prior addend or
availability of other mappings. Differing staged words are exactly the
two writes at the cut, in last-writer order. -/
theorem exchanged (loc : Locate) (k : Std.U32) (q old : Nat) (a b : Rela)
    (pre post : List Rela) :
    let left := (pre ++ a :: b :: post).foldl (update loc k q) old
    let right := (pre ++ b :: a :: post).foldl (update loc k q) old
    (left ≠ right ↔ hits loc k q a ∧ hits loc k q b ∧
      a.addend.bv.toNat ≠ b.addend.bv.toNat ∧ untouched loc k q post) ∧
    (left ≠ right → left = b.addend.bv.toNat ∧ right = a.addend.bv.toNat) := by
  let step := update loc k q
  let prior := pre.foldl step old
  have h := commonSuffix loc k q (step (step prior a) b) (step (step prior b) a) post
  dsimp only
  rw [List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_cons,
    List.foldl_cons, List.foldl_cons]
  by_cases ha : hits loc k q a <;> by_cases hb : hits loc k q b <;>
    simp [step, prior, update, ha, hb, Ne.symm, ne_comm] at h ⊢
  exact h

#print axioms commonSuffix
#print axioms samePlan
#print axioms exchanged
end Relr.Extracted.Edit
