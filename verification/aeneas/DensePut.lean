import DenseAccess

/-! Each insertion is valid only in its originating interval. Reads and
removals are total, including at either side of the interval. -/
open Aeneas Aeneas.Std Result alloc.vec dense
namespace Ragged.Dense

variable {T : Type}

theorem forward (v : Vec T) (i : Std.Usize) (hit : i.val < v.val.length) :
    Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i =
      ok (v.val[i.val],v.set i) := by
  obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := returned (Vec.index_mut_usize_spec v i hit)
  rw [Vec.index_mut_slice_index]
  exact run

theorem optionSet (xs : List T) (i : Nat) (x : T) :
    xs.set_opt i (some x) = xs.set i x ∧ xs.set_opt i none = xs := by
  induction xs generalizing i with
  | nil => simp
  | cons y ys ih =>
    cases i with
    | zero => simp
    | succ i => simp [(ih i).1,(ih i).2]

def write (s : DenseRange T) (k : Std.U64) (x : Option T) : DenseRange T :=
  if k.val < s.base.val then s else
  { s with entries := Vec.from (s.entries.val.set (k.val - s.base.val) x) (by simp) }

theorem insert (host : Std.Usize.max = Std.U64.max) (s : DenseRange T) (k : Std.U64)
    (x : T) (valid : legal s k) :
    s.insert k x = ok (peek s k,write s k (some x)) := by
  obtain ⟨i,run,v⟩ := address host s k valid.1
  have hit : i.val < s.entries.val.length := by unfold legal at valid; omega
  have high := not_lt_of_ge valid.1
  simp only [DenseRange.insert,run,bind_ok,core.option.Option.expect,ofOption,uncurry,forward _ i hit,
    core.option.Option.replace,write,peek,high,↓reduceIte,← v,List.getElem?_eq_getElem hit]
  rfl

theorem remove (host : Std.Usize.max = Std.U64.max) (s : DenseRange T) (k : Std.U64) :
    s.remove k = ok (peek s k,write s k none) := by
  by_cases h : k.val < s.base.val
  · simp [DenseRange.remove,below host s k h,peek,write,h]
  obtain ⟨i,run,v⟩ := address host s k (by omega)
  simp only [DenseRange.remove,run,core.option.Try.branch,bind_ok,lift,uncurry,Vec.deref_mut,mutableSlot,
    peek,write,h,↓reduceIte,← v]
  rw [show s.entries.slice.val = s.entries.val from rfl]
  cases hit : s.entries.val[i.val]? with
  | none =>
    have out := List.getElem?_eq_none_iff.mp hit
    simp [uncurry,Slice.set_opt,show s.entries.slice.val = s.entries.val from rfl, List.set_eq_of_length_le out,(optionSet _ _ (none : Option T)).2]
    exact Vec.ext _ _ (by simp [Vec.val])
  | some x =>
    simp [uncurry,core.option.Option.take,Slice.set_opt,show s.entries.slice.val = s.entries.val from rfl,(optionSet _ _ (none : Option T)).1]
    rfl

#print axioms insert
#print axioms remove
end Ragged.Dense
