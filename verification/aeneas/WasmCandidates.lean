import OverflowMode
import Extent
import WasmArithmetic
import WasmStep

/-! Each item of the inclusive Rust range produces a checked multiple of
the step. Search stops at the first candidate covering the request. -/
open Aeneas Aeneas.Std Result extent core.iter.traits.iterator
open OverflowMode
namespace Wasm.Room

abbrev Quarters := core.ops.range.RangeInclusive Std.Usize
abbrev Values := core.iter.adapters.map.Map Quarters Std.Usize
abbrev interval := core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepUsize
abbrev candidate := checked_span.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize
abbrev largeEnough := checked_span.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool
abbrev values := IteratorMap interval candidate
abbrev search := Iterator.find.default values largeEnough

private theorem nextRange (r : Quarters) (live : r.exhausted = false)
    (hi : r.end.val = 8) (bound : r.start.val ≤ 8) :
    ∃ t, interval.next r = ok (some r.start,t) ∧ t.end.val = 8 ∧
      (r.start.val < 8 → t.start.val = r.start.val + 1 ∧ t.exhausted = false) := by
  have h := core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec r
  obtain ⟨⟨x,t⟩,run,post⟩ := result h
  simp only [live,hi,Bool.false_eq_true,false_or,not_lt.mpr bound,ite_false] at post
  split at post
  · rcases post with ⟨rfl,more,last,open_⟩
    exact ⟨t,run,by rw [last,hi],fun _ => ⟨more,open_⟩⟩
  · rename_i last
    rcases post with ⟨rfl,_,endEq,_⟩
    exact ⟨t,run,by rw [endEq,hi],fun h => (last h).elim⟩

theorem nextValue (r : Quarters) (power : Std.Usize)
    (live : r.exhausted = false) (hi : r.end.val = 8) (bound : r.start.val ≤ 8)
    (cap : power.val / 4 * 8 ≤ Std.Usize.max) :
    ∃ t x, values.next ⟨r,power⟩ = ok (some x,⟨t,power⟩) ∧
      x.val = power.val / 4 * r.start.val ∧ t.end.val = 8 ∧
      (r.start.val < 8 → t.start.val = r.start.val + 1 ∧ t.exhausted = false) := by
  obtain ⟨t,run,last,more⟩ := nextRange r live hi bound
  obtain ⟨d,divide,stepEq⟩ := UScalar.div_spec power (y := 4#usize) (by simp)
  have stepVal : d.val = power.val / 4 := by simpa using stepEq
  have fit : d.val * r.start.val ≤ UScalar.max .Usize := by
    rw [UScalar.max_USize_eq,stepVal]
    exact Nat.le_trans (Nat.mul_le_mul_left _ bound) cap
  obtain ⟨x,multiply,xEq⟩ := result (UScalar.mul_spec (x := d) (y := r.start) fit)
  refine ⟨t,x,?_,by rw [xEq,stepVal],last,more⟩
  change core.iter.adapters.map.Map.next interval candidate ⟨r,power⟩ = _
  change core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next
    core.iter.range.StepUsize r = ok (some r.start,t) at run
  simp only [core.iter.adapters.map.Map.next,run,uncurry,
    checked_span.closure.Insts.CoreOpsFunctionFnMutTupleUsizeUsize.call_mut,divide,bind_ok,liftMulSize multiply]

theorem findStep (i j : Values) (x n : Std.Usize) (run : values.next i = ok (some x,j)) :
    search i n = if n.val ≤ x.val then ok (some x,j) else search j n := by
  unfold search Iterator.find.default
  rw [loop.eq_def]
  change core.iter.adapters.map.Map.next interval candidate i = ok (some x,j) at run
  have check : checked_span.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool.call_mut
      n x = ok (decide (n.val ≤ x.val),n) := rfl
  by_cases yes : n.val ≤ x.val <;> simp [run,check,yes]

#print axioms nextValue
#print axioms findStep
end Wasm.Room
