import IteratorStream
import Straight

/-! What `any`, `all` and `position` find in a slice. The predicate need only behave on the elements that are there, since a
checked sum in it can fail on others. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator core.slice.iter
namespace ScanOn

variable {T P : Type}

theorem any (pred : core.ops.function.FnMut P T Bool) (p : P) (key : T → Bool) (s : Slice T)
    (call : ∀ x ∈ s.val, pred.call_mut p x = ok (key x,p)) :
    ∃ j, IteratorSliceIter.any pred ⟨s,0⟩ p = ok (s.val.any key,j) := by
  obtain ⟨j,h⟩ := IteratorStream.findOn (core.iter.traits.iterator.IteratorSliceIter T) pred p key (IteratorStream.slice s) call
  exact ⟨j,by simp [IteratorSliceIter.any,Iterator.any.default,h,List.isSome_find?]⟩

theorem all (pred : core.ops.function.FnMut P T Bool) (p : P) (key : T → Bool) (s : Slice T)
    (call : ∀ x ∈ s.val, pred.call_mut p x = ok (key x,p)) :
    ∃ j, IteratorSliceIter.all pred ⟨s,0⟩ p = ok (s.val.all key,j) := by
  obtain ⟨j,h⟩ := IteratorStream.findOn (core.iter.traits.iterator.IteratorSliceIter T) pred.negate p (fun x => !key x)
    (IteratorStream.slice s) (fun x hx => by simp [core.ops.function.FnMut.negate,call x hx])
  refine ⟨j,?_⟩
  simp only [IteratorSliceIter.all,Iterator.all.default,h,bind_ok,uncurry]
  congr 2
  apply Bool.eq_iff_iff.mpr
  simp

/-- `(a..e).contains(&x)` on 64-bit words. -/
theorem within (a e x : Std.U64) :
    core.ops.range.Range.contains core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 {start := a, «end» := e} x =
      ok (decide (a.val ≤ x.val ∧ x.val < e.val)) := by
  have lo : core.cmp.impls.PartialOrdU64.le a x = decide (a.val ≤ x.val) := rfl
  have hi : core.cmp.impls.PartialOrdU64.lt x e = decide (x.val < e.val) := rfl
  unfold core.ops.range.Range.contains
  by_cases h : a.val ≤ x.val <;> simp [lo,hi,h]

private theorem search (pred : core.ops.function.FnMut P T Bool) (p : P) (key : T → Bool) (s : Slice T)
    (call : ∀ x ∈ s.val, pred.call_mut p x = ok (key x,p)) (n : Nat) : ∀ (i : Nat) (k : Std.Usize), s.val.length - i = n → k.val ≤ i →
    ∃ r j, loop (Iterator.positionStep (core.iter.traits.iterator.IteratorSliceIter T) pred) (⟨s,i⟩,p,k) = ok (r,j) ∧
      match r with
      | none => ∀ x ∈ s.val.drop i, key x = false
      | some m => ∃ a x b, s.val.drop i = a ++ x :: b ∧ m.val = k.val + a.length ∧ (∀ y ∈ a, key y = false) ∧ key x = true := by
  induction n with
  | zero =>
    intro i k left _
    refine ⟨none,⟨s,i⟩,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp⟩
    rw [loop.eq_def]
    simp [Iterator.positionStep,IteratorSliceIter.next,show ¬ i < s.val.length by omega]
  | succ n ih =>
    intro i k left le
    have lt : i < s.val.length := by omega
    have top := s.property
    have next : IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩) := by
      simp [IteratorSliceIter.next,lt]
      rfl
    have hit := call s.val[i] (List.getElem_mem _)
    rw [List.drop_eq_getElem_cons lt]
    cases found : key s.val[i] with
    | true =>
      refine ⟨some k,⟨s,i+1⟩,?_,[],s.val[i],s.val.drop (i+1),rfl,by simp,by simp,found⟩
      rw [loop.eq_def]
      simp only [Iterator.positionStep,next,hit,found,bind_ok,uncurry,ite_true]
    | false =>
      obtain ⟨m,add,_,mv⟩ := Straight.plusSize k 1#usize (by change k.val + 1 ≤ _; omega)
      have mv : m.val = k.val + 1 := mv
      obtain ⟨r,j,run,are⟩ := ih (i+1) m (by omega) (by omega)
      refine ⟨r,j,?_,?_⟩
      · rw [loop.eq_def]
        simp only [Iterator.positionStep,next,hit,found,add,bind_ok,uncurry,Bool.false_eq_true,ite_false]
        exact run
      · cases r with
        | none =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact found
          · exact are x hx
        | some q =>
          obtain ⟨a,x,b,shape,pos,miss,yes⟩ := are
          refine ⟨s.val[i] :: a,x,b,by rw [shape]; rfl,by simp; omega,?_,yes⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact found
          · exact miss y hy

theorem position (pred : core.ops.function.FnMut P T Bool) (p : P) (key : T → Bool) (s : Slice T)
    (call : ∀ x ∈ s.val, pred.call_mut p x = ok (key x,p)) :
    ∃ r j, IteratorSliceIter.position pred ⟨s,0⟩ p = ok (r,j) ∧
      match r with
      | none => ∀ x ∈ s.val, key x = false
      | some m => ∃ a x b, s.val = a ++ x :: b ∧ m.val = a.length ∧ (∀ y ∈ a, key y = false) ∧ key x = true := by
  obtain ⟨r,j,run,are⟩ := search pred p key s call _ 0 0#usize rfl (Nat.le_refl _)
  refine ⟨r,j,run,?_⟩
  rw [List.drop_zero] at are
  cases r with
  | none => exact are
  | some m =>
    obtain ⟨a,x,b,shape,pos,rest⟩ := are
    exact ⟨a,x,b,shape,by rw [pos]; simp,rest⟩

end ScanOn
