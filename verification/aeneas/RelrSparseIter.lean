import RelrSparseBounds

/-! Interpret the slice and reverse range iterators used by fill_relatives.
The list describes the next values in order, including the final None. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.InPlace
open Reader core.iter.adapters

inductive Yields {I : Type} (next : I → Result (Option Std.Usize × I)) :
    I → List Nat → Prop where
  | nil {s t} : next s = ok (none, t) → Yields next s []
  | cons {s t x xs} : next s = ok (some x, t) → Yields next t xs → Yields next s (x.val :: xs)

theorem filtered {I P : Type} (it : core.iter.traits.iterator.Iterator I Std.Usize)
    (cb : core.ops.function.FnMut P Std.Usize Bool) (c : P) (test : Nat → Bool)
    (pure : ∀ x, cb.call_mut c x = ok (test x.val, c)) {s : I} {xs : List Nat}
    (h : Yields it.next s xs) :
    Yields (filter.Filter.next it cb) ⟨s, c⟩ (xs.filter test) := by
  induction h with
  | @nil s t stop =>
    apply Yields.nil (t := ⟨t, c⟩)
    unfold filter.Filter.next
    rw [loop.eq_1]
    simp [stop]
  | @cons s t x xs step ihTail ih =>
    cases keep : test x.val with
    | true =>
      rw [List.filter_cons, keep, ite_eq_left rfl]
      refine .cons ?_ ih
      unfold filter.Filter.next
      rw [loop.eq_1]
      simp [step, pure, keep]
    | false =>
      simp only [List.filter_cons, keep, Bool.false_eq_true, ite_false]
      have eq : filter.Filter.next it cb ⟨s, c⟩ = filter.Filter.next it cb ⟨t, c⟩ := by
        unfold filter.Filter.next
        rw [loop.eq_1]
        simp [step, pure, keep]
      generalize xs.filter test = ys at ih ⊢
      cases ih with
      | nil h => exact .nil (eq.trans h)
      | cons h ht => exact .cons (eq.trans h) ht

theorem sliceStream (s : Slice Std.Usize) (i : Nat) (xs : List Std.Usize) (tail : s.val.drop i = xs) :
    Yields core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ (xs.map UScalar.val) := by
  induction xs generalizing i with
  | nil =>
    apply Yields.nil (t := ⟨s, i⟩)
    simp [core.slice.iter.IteratorSliceIter.next, Nat.not_lt.mpr (List.drop_eq_nil_iff.mp tail)]
  | cons x xs ih =>
    exact .cons (nextItem s i x xs tail) (ih (i+1) (by rw [← List.drop_drop, tail]; rfl))

abbrev Backwards := rev.Rev (core.ops.range.Range Std.Usize)
abbrev backNext := rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize)

theorem backwards (a b : Std.Usize) :
    Yields backNext ⟨⟨a, b⟩⟩ (List.range' a.val (b.val - a.val)).reverse := by
  generalize hx : b.val - a.val = n
  induction n generalizing b with
  | zero =>
    apply Yields.nil (t := ⟨⟨a, b⟩⟩)
    simp [backNext, rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
      core.iter.range.StepUsize, core.iter.range.UScalarStep, core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt, liftFun2,
      show ¬ a.val < b.val by omega]
  | succ n ih =>
    have lt : a.val < b.val := by omega
    let prev := idx (b.val - 1)
    have val : prev.val = b.val - 1 := idxVal _ (by scalar_tac)
    rw [List.range'_concat, List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.one_mul,
      show a.val + n = prev.val by omega]
    refine .cons ?_ (ih prev (by omega))
    simp [backNext, rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
      core.iter.range.StepUsize, core.iter.range.UScalarStep, core.cmp.PartialOrdUsize,
      core.cmp.impls.PartialOrdUsize.lt, liftFun2, lt, core.iter.range.UScalarStep.backward_checked,
      show 1 ≤ b.val by omega]
    apply UScalar.eq_of_val_eq
    simpa using val.symm

end Relr.Extracted.InPlace
