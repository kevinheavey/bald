import WasmCut

/-! Construct the initial identity vector and account for both
enumeration counters, including the final call on the exhausted input. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator core.iter.adapters.enumerate
namespace Wasm.Stable

abbrev Output := alloc.vec.Vec Std.U32
def ids (v : Output) := v.val.map UScalar.val
abbrev rangeIter := IteratorRange core.iter.range.StepU32

theorem range32 (lo hi : Std.U32) :
    ∃ xs, rangeIter.Yields ⟨lo,hi⟩ xs ∧
      xs.map UScalar.val = List.range' lo.val (hi.val-lo.val) := by
  generalize eq : hi.val-lo.val = n
  induction n generalizing lo with
  | zero =>
    obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Cut.returned
      (core.iter.range.IteratorRange.next_U32_none_spec ⟨lo,hi⟩ (by dsimp; omega))
    exact ⟨[],.nil run,rfl⟩
  | succ n ih =>
    obtain ⟨⟨_,j,last⟩,step,rfl,val,rfl⟩ := Cut.returned
      (core.iter.range.IteratorRange.next_U32_some_spec ⟨lo,hi⟩ (by dsimp; omega))
    change j.val = lo.val+1 at val
    obtain ⟨ys,run,values⟩ := ih j (by omega)
    exact ⟨lo :: ys,.cons step run,by simp [List.range',values,val]⟩

theorem cast32 (n : Std.Usize) (fits : n.val ≤ Std.U32.max) :
    (UScalar.cast .U32 n).val = n.val := by
  have h := UScalar.cast_inBounds_spec .U32 n (by scalar_tac)
  simpa only [lift,WP.spec_ok] using h

theorem initial (n : Std.Usize) (fits : n.val ≤ Std.U32.max) :
    ∃ out, Iterator.collect.default rangeIter (core.iter.traits.collect.FromIteratorVec Std.U32)
      ⟨0#u32,UScalar.cast .U32 n⟩ = ok out ∧ ids out = List.range n.val := by
  obtain ⟨xs,run,eq⟩ := range32 0#u32 (UScalar.cast .U32 n)
  have values : xs.map UScalar.val = List.range n.val := by
    rw [eq,cast32 _ fits,List.range_eq_range']; rfl
  have len : xs.length = n.val := by simpa using congrArg List.length values
  obtain ⟨out,collect,atOut⟩ := run.collect (by rw [len]; scalar_tac)
  exact ⟨out,collect,by rw [ids,atOut,values]⟩

variable {I T : Type} {it : Iterator I T} {s t : I}

theorem stop (done : it.next s = ok (none,t)) (k : Std.Usize) :
    IteratorEnumerate.next it ⟨s,k⟩ = ok (none,⟨t,k⟩) := by
  simp [IteratorEnumerate.next,done]

theorem advance {x : T} (step : it.next s = ok (some x,t))
    (k : Std.Usize) (space : k.val < Std.Usize.max) :
    ∃ j : Std.Usize, IteratorEnumerate.next it ⟨s,k⟩ = ok (some (k,x),⟨t,j⟩) ∧
      j.val = k.val+1 := by
  obtain ⟨j,add,eq⟩ := Cut.returned (Std.Usize.add_spec (x := k) (y := 1#usize) (by simp; omega))
  exact ⟨j,by simp [IteratorEnumerate.next,step,add],by simpa using eq⟩

#print axioms range32
#print axioms cast32
#print axioms initial
#print axioms stop
#print axioms advance
end Wasm.Stable
