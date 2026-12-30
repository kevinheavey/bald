import LoopRounds
import Straight

/-! What loops, sums and buffers of a run on a small example return. Only examples use these: their numbers are small. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace RunSteps

/-- A loop over a slice returns, if each of its rounds does. -/
theorem walk {α S X B : Type} (pack : core.slice.iter.Iter α → S → X) {body : X → Result (ControlFlow X B)} (s : Slice α) (inv : Nat → S → Prop) (post : B → Prop)
    (step : ∀ k x st, s.val[k]? = some x → inv k st → body (pack ⟨s,k⟩ st) ⦃ r => ∃ st', r = .cont (pack ⟨s,k+1⟩ st') ∧ inv (k+1) st' ⦄)
    (stop : ∀ st, inv s.val.length st → body (pack ⟨s,s.val.length⟩ st) ⦃ r => ∃ b, r = .done b ∧ post b ⦄) {st : S} (start : inv 0 st) :
    loop body (pack ⟨s,0⟩ st) ⦃ post ⦄ := by
  suffices ∀ n k st, s.val.length - k = n → k ≤ s.val.length → inv k st → loop body (pack ⟨s,k⟩ st) ⦃ post ⦄ from this _ 0 st rfl (Nat.zero_le _) start
  intro n
  induction n with
  | zero =>
    intro k st e le i
    obtain rfl : k = s.val.length := by omega
    obtain ⟨r,run,b,rfl,p⟩ := Straight.result (stop st i)
    rw [LoopRounds.last run]; simpa using p
  | succ n ih =>
    intro k st e le i
    obtain ⟨r,run,st',rfl,i'⟩ := Straight.result (step k s.val[k] st (List.getElem?_eq_getElem (by omega)) i)
    rw [LoopRounds.more run]
    exact ih _ _ (by omega) (by omega) i'

theorem next_some {α} (s : Slice α) (i : Nat) (x : α) (at_ : s.val[i]? = some x) : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter α) = ok (some x,⟨s,i+1⟩) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
theorem next_none {α} (s : Slice α) : core.slice.iter.IteratorSliceIter.next (⟨s,s.val.length⟩ : core.slice.iter.Iter α) = ok (none,⟨s,s.val.length⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next]
theorem into {α} (s : Slice α) : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s = ok ⟨s,0⟩ := rfl

@[simp, scalar_tac_simps] theorem shown {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
@[simp, scalar_tac_simps] theorem fresh {α} (n : Std.Usize) : (alloc.vec.Vec.with_capacity α n).val = [] := by simp [alloc.vec.Vec.with_capacity]
@[step] theorem extend_step (v : alloc.vec.Vec Std.U8) (x : Slice Std.U8) (h : v.val.length+x.val.length ≤ Std.Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v x ⦃ w => w.val.length = v.val.length+x.val.length ⦄ := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v x (fun _ _ => rfl) (by scalar_tac))
  rw [run]; simp [is]
/-! Without overflow checks these take the place of sums. -/
@[step] theorem sum_step (x y : Std.Usize) (h : x.val+y.val ≤ Std.Usize.max) : lift (Std.Usize.wrapping_add x y) ⦃ z => z.val = x.val+y.val ⦄ := by
  obtain ⟨z,_,w,v⟩ := Straight.plusSize x y h
  simp [lift,w,v]
@[step] theorem product_step (x y : Std.Usize) (h : x.val*y.val ≤ Std.Usize.max) : lift (Std.Usize.wrapping_mul x y) ⦃ z => z.val = x.val*y.val ⦄ := by
  obtain ⟨z,_,w,v⟩ := Straight.timesSize x y h
  simp [lift,w,v]
@[step] theorem less_step (x y : Std.Usize) (h : y.val ≤ x.val) : lift (Std.Usize.wrapping_sub x y) ⦃ z => z.val = x.val-y.val ⦄ := by
  obtain ⟨z,_,w,v⟩ := Straight.minusSize x y h
  simp [lift,w,v]
@[step] theorem minus_step (x y : Std.U64) (h : y.val ≤ x.val) : lift (Std.U64.wrapping_sub x y) ⦃ z => z.val = x.val-y.val ⦄ := by
  obtain ⟨z,_,w,v⟩ := Straight.minus64 x y h
  simp [lift,w,v]
@[step] theorem round_step (n : Std.Usize) (h : n.val ≤ 1000) : core.num.Usize.next_multiple_of n 8#usize ⦃ m => m.val ≤ n.val+8 ∧ n.val ≤ m.val ⦄ := by
  have := UScalar.checked_next_multiple_of_spec n 8#usize
  unfold core.num.Usize.next_multiple_of UScalar.next_multiple_of
  revert this
  cases UScalar.checked_next_multiple_of n 8#usize with
  | none =>
    intro this
    have max : 2^32-1 ≤ UScalar.max .Usize := by rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.max,UScalarTy.numBits,h]
    simp [UScalar.roundUp] at this
    omega
  | some m =>
    intro this
    simp [UScalar.roundUp] at this ⊢
    omega
@[step] theorem size_step (v : alloc.vec.Vec Std.U8) (n : Std.Usize) (x) : alloc.vec.Vec.resize core.clone.CloneU8 v n x ⦃ w => w.val.length = n.val ⦄ := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 v n x rfl)
  rw [run]; simp [is]

end RunSteps
