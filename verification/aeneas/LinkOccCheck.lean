import LinkOccLength

/-! Resolution avoids scanning lengths for a small, terminated string
table. For a large table it checks every global's actual name length. -/
open Aeneas Aeneas.Std Result ControlFlow OccData
open OccData.bald_input_facts.member core.slice.iter
namespace LinkReference.Occurrence
set_option maxHeartbeats 2800000

def short (x : GsymMeta) := decide (x.len.val < 2^31 - 1)

private theorem walk (s : Slice GsymMeta) (i : Nat) (xs : List GsymMeta)
    (rest : s.val.drop i = xs) :
    original_lengths_fit_loop sentinel ⟨s,i⟩ = ok (xs.all short) := by
  induction xs generalizing i with
  | nil =>
    have past : ¬ i < s.val.length := by
      have eq := congrArg List.length rest
      simp only [List.length_drop,List.length_nil] at eq
      omega
    unfold original_lengths_fit_loop
    rw [loop.eq_1]
    simp [original_lengths_fit_loop.body,IteratorSliceIter.next,past]
  | cons x xs ih =>
    have read : s.val[i]? = some x := by
      have h : (s.val.drop i)[0]? = some x := by rw [rest]; rfl
      rwa [List.getElem?_drop,Nat.add_zero] at h
    obtain ⟨inside,atRow⟩ := List.getElem?_eq_some_iff.mp read
    have next : IteratorSliceIter.next ⟨s,i⟩ = ok (some x,⟨s,i+1⟩) := by
      simp [IteratorSliceIter.next,inside]
      exact atRow
    have call := ih (i+1) (by rw [← List.drop_drop,rest,List.drop_succ_cons,List.drop_zero])
    have body : original_lengths_fit_loop.body sentinel ⟨s,i⟩ =
        if x.len ≥ sentinel then ok (done false) else ok (cont ⟨s,i+1⟩) := by
      rw [original_lengths_fit_loop.body,next,bind_ok]
      rfl
    unfold original_lengths_fit_loop
    rw [loop.eq_1,body,List.all_cons]
    by_cases lt : x.len.val < 2^31-1
    · have no : ¬x.len ≥ sentinel := Nat.not_le.mpr lt
      rw [ite_eq_right no,bind_ok,show short x = true from decide_eq_true lt,Bool.true_and]
      exact call
    · have ge : x.len ≥ sentinel := Nat.le_of_not_lt lt
      rw [ite_eq_left ge,bind_ok,show short x = false from decide_eq_false lt,Bool.false_and]

theorem checked (bytes : Std.Usize) (s : Slice GsymMeta) :
    original_lengths_fit bytes s =
      ok (if bytes.val ≤ 2^31-1 then true else s.val.all short) := by
  have value : (UScalar.cast .Usize sentinel).val = 2^31-1 := by
    have eq : (UScalar.cast .Usize sentinel).val = sentinel.val := by scalar_tac
    exact eq
  rw [original_lengths_fit,wrapped,bind_ok,lift,bind_ok]
  by_cases small : bytes.val ≤ 2^31-1
  · have le : bytes ≤ UScalar.cast .Usize sentinel := small.trans_eq value.symm
    rw [ite_eq_left le,ite_eq_left small]
  · have gt : ¬bytes ≤ UScalar.cast .Usize sentinel := fun h => small (Nat.le_trans h value.le)
    rw [ite_eq_right gt,ite_eq_right small]
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      bind_ok]
    exact walk s 0 _ (List.drop_zero)

theorem accepted {bytes : Std.Usize} {s : Slice GsymMeta}
    (terminated : ∀ x ∈ s.val, x.len.val < bytes.val) :
    original_lengths_fit bytes s = ok true ↔ ∀ x ∈ s.val, x.len.val < 2^31-1 := by
  rw [checked]
  split
  · exact iff_of_true rfl (fun x hx => (terminated x hx).trans_le (by assumption))
  · simp [short]

end LinkReference.Occurrence
