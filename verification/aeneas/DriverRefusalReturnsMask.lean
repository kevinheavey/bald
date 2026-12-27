import UndefinedRefused
import Straight

/-! Normal execution of the candidate bitmap and visibility scans. -/
open Aeneas Aeneas.Std Result ControlFlow bald_undefined_diagnose
namespace LinkReference.Equivalence.DriverRefusalReturns

abbrev MaskItem := bald_input_types.GlobalId × Option bald_resolve_types.StrongReference × Std.U8

private theorem marksRun {s : Slice MaskItem} (xs : List MaskItem) (i : Nat) (v : alloc.vec.Vec Bool)
    (rest : s.val.drop i = xs) (valid : ∀ c ∈ xs, (show Std.U32 from c.1).val < v.val.length) :
    ∃ w, diagnose_undefined_loop0 ⟨s,i⟩ v = ok w ∧ w.val.length = v.val.length := by
  induction xs generalizing i v with
  | nil =>
    refine ⟨v,?_,rfl⟩
    rw [diagnose_undefined_loop0]
    exact LoopRounds.last (by simp [diagnose_undefined_loop0.body,LoopRounds.noItem _ i rest])
  | cons c cs ih =>
    rcases c with ⟨id,ref,vis⟩
    obtain ⟨next,left,_⟩ := LoopRounds.item s i (id,ref,vis) cs rest
    have inside := valid (id,ref,vis) List.mem_cons_self
    let k := UScalar.cast .Usize (show Std.U32 from id)
    let m := v.set k true
    have len : m.val.length = v.val.length := by simp [m,alloc.vec.Vec.set]
    obtain ⟨w,run,len'⟩ := ih (i+1) m left (by
      rw [len]
      exact fun x h => valid x (List.mem_cons_of_mem _ h))
    refine ⟨w,?_,len'.trans len⟩
    rw [diagnose_undefined_loop0,LoopRounds.more (y := (⟨s,i+1⟩,m)) ?_]
    · exact run
    · simp [diagnose_undefined_loop0.body,next,bald_input_types.GlobalId.index,
        alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize,
        alloc.vec.Vec.index_usize,List.getElem?_eq_getElem inside,m,k]

open core.iter.traits.iterator
open diagnose_undefined.closure.Insts

private theorem visibility {s : Slice MaskItem} (xs : List MaskItem) (i : Nat)
    (rest : s.val.drop i = xs) :
    ∃ r, Iterator.find.default (IteratorSliceIter MaskItem)
      CoreOpsFunctionFnMutTupleShared7TupleGlobalIdOptionStrongReferenceU8Bool
      ⟨s,i⟩ () = ok r := by
  induction xs generalizing i with
  | nil =>
    refine ⟨(none,⟨s,i⟩),?_⟩
    rw [Iterator.find.default]
    exact LoopRounds.last (by simp [LoopRounds.noItem _ i rest])
  | cons c cs ih =>
    rcases c with ⟨id,ref,vis⟩
    obtain ⟨next,left,_⟩ := LoopRounds.item s i (id,ref,vis) cs rest
    rw [Iterator.find.default]
    by_cases h : (vis != 0#u8) = true
    · refine ⟨(some (id,ref,vis),⟨s,i+1⟩),LoopRounds.last ?_⟩
      simp [next,
        CoreOpsFunctionFnMutTupleShared7TupleGlobalIdOptionStrongReferenceU8Bool.call_mut,h]
    · obtain ⟨r,run⟩ := ih (i+1) left
      refine ⟨r,?_⟩
      rw [LoopRounds.more (y := (⟨s,i+1⟩,())) ?_]
      · exact run
      · simp [next,
          CoreOpsFunctionFnMutTupleShared7TupleGlobalIdOptionStrongReferenceU8Bool.call_mut,h]

theorem masks (n : Std.Usize) (cs : alloc.vec.Vec MaskItem)
    (valid : ∀ c ∈ cs.val, (show Std.U32 from c.1).val < n.val) :
    ∃ initial it marks i b rest, alloc.vec.from_elem_global core.clone.CloneBool false n = ok initial ∧
      alloc.vec.IntoIteratorSharedVec.into_iter cs = ok it ∧
      diagnose_undefined_loop0 it initial = ok marks ∧ marks.val.length = n.val ∧
      core.slice.Slice.iter cs.deref = ok i ∧ core.slice.iter.IteratorSliceIter.any
        CoreOpsFunctionFnMutTupleShared7TupleGlobalIdOptionStrongReferenceU8Bool i () = ok (b,rest) := by
  obtain ⟨v,made,_,len⟩ := Straight.result
    (alloc.vec.from_elem_global_spec core.clone.CloneBool false n rfl)
  change v.val.length = n.val at len
  obtain ⟨w,run,size⟩ := marksRun (s := cs.deref) cs.val 0 v (by simp [alloc.vec.Vec.deref]) (by rw [len]; exact valid)
  obtain ⟨⟨found,rest⟩,search⟩ := visibility (s := cs.deref) cs.val 0 (by simp [alloc.vec.Vec.deref])
  refine ⟨v,⟨cs.deref,0⟩,w,⟨cs.deref,0⟩,found.isSome,rest,made,rfl,run,size.trans len,rfl,?_⟩
  simp only [core.slice.iter.IteratorSliceIter.any,Iterator.any.default,search,bind_ok]
  rfl

#print axioms masks

end LinkReference.Equivalence.DriverRefusalReturns
