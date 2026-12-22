import DenseWidth
import Dense

/-! An address below the base does not alias slot zero. The accessible
window is precisely the half-open interval cut out by the vector. -/
open Aeneas Aeneas.Std Result alloc.vec dense
namespace Ragged.Dense

variable {T : Type}

def legal (s : DenseRange T) (k : Std.U64) :=
  s.base.val ≤ k.val ∧ k.val < s.base.val + s.entries.val.length

def peek (s : DenseRange T) (k : Std.U64) :=
  if k.val < s.base.val then none else s.entries.val[k.val - s.base.val]?.join

theorem below (host : Std.Usize.max = Std.U64.max) (s : DenseRange T) (k : Std.U64)
    (lt : k.val < s.base.val) : s.index k = ok none := by
  rcases diff host s.base k with ⟨_,e⟩ | ⟨h,_⟩
  · simp [DenseRange.index,lift,e]
  · omega

theorem address (host : Std.Usize.max = Std.U64.max) (s : DenseRange T) (k : Std.U64)
    (le : s.base.val ≤ k.val) :
    ∃ i, s.index k = ok (some i) ∧ i.val = k.val - s.base.val := by
  rcases diff host s.base k with ⟨h,_⟩ | ⟨_,d,e,_,i,run,v⟩
  · omega
  refine ⟨i,?_,v⟩
  unfold convert at run
  simp [DenseRange.index,lift,e,run]

theorem getSlot (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get]

theorem mutableSlot (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice T) s i =
      ok (s.val[i.val]?,s.set_opt i) := by
  simp [core.slice.Slice.get_mut]

theorem get (host : Std.Usize.max = Std.U64.max) (s : DenseRange T) (k : Std.U64) :
    s.get k = ok (peek s k) := by
  by_cases h : k.val < s.base.val
  · simp [DenseRange.get,below host s k h,peek,h]
  obtain ⟨i,run,v⟩ := address host s k (by omega)
  simp only [DenseRange.get,run,bind_ok,core.option.Try.branch,getSlot]
  rw [peek,ite_eq_right h,← v]
  rw [show s.entries.deref.val = s.entries.val by simp [Vec.deref]]
  cases s.entries.val[i.val]? <;> simp [core.option.Option.as_ref]

theorem miss (s : DenseRange T) (k : Std.U64) (outside : ¬ legal s k) : peek s k = none := by
  unfold legal at outside
  unfold peek
  split
  · rfl
  rw [List.getElem?_eq_none (by omega)]
  rfl

#print axioms address
#print axioms get
#print axioms miss
end Ragged.Dense
