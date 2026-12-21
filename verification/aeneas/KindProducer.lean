import KindBudget
import Probe

/-! The range source carries the number of calls to its mapping
closure. The extra call at the budget emits a notice and consumes
exactly one item. All subsequent reads leave that counter alone. -/
open Aeneas Aeneas.Std Result probe probe.policy_input
open core.iter.traits.iterator core.iter.adapters
namespace Wasm.Kind.Probe
open Budget

abbrev Source := map.Map (core.ops.range.Range Std.Usize) stream.closure
abbrev Output := map.Map (take.Take (enumerate.Enumerate Source)) (limit_errors.closure Line Source)

abbrev numbers := IteratorRange core.iter.range.StepUsize
abbrev producer := IteratorMap numbers stream.closure.Insts.CoreOpsFunctionFnMutTupleUsizeLine
abbrev reader := IteratorMap (IteratorTake (IteratorEnumerate producer))
  (limit_errors.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeTT
     Line.Insts.CoreConvertFromSharedStaticStr producer)

def state (n i left cap : Std.Usize) : Output := ⟨⟨⟨⟨⟨i,n⟩,i⟩,i⟩,left⟩,cap⟩

theorem start (n b : Std.Usize) :
    stream n b = ok (state n 0#usize (capacity (level b)) (level b)) := by
  simp only [stream,limit_errors,Iterator.map.default,lift,bind_ok,
    Iterator.enumerate.default, Iterator.take.trait_default,Iterator.take.default,state,capacity,level]
  split <;> simp

theorem advance (n i : Std.Usize) (lt : i.val < n.val) :
    ∃ j : Std.Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 ∧
      map.Map.next numbers stream.closure.Insts.CoreOpsFunctionFnMutTupleUsizeLine ⟨⟨i,n⟩,i⟩ = ok (some (Line.Diagnostic i j),⟨⟨j,n⟩,j⟩) := by
  obtain ⟨j,inc,h⟩ := returned (Std.Usize.add_spec (x := i) (y := 1#usize) (by simp; scalar_tac))
  simp at h
  have max := UScalar.hmax n
  have small : i.val < UScalar.max .Usize := by scalar_tac
  have step : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨i,n⟩ =
      ok (some i,⟨j,n⟩) := by
    simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,
      core.cmp.impls.PartialOrdUsize.lt,core.iter.range.UScalarStep.forward_checked,lt,small]
    apply UScalar.eq_of_val_eq
    simp [h]
  refine ⟨j,inc,h,?_⟩
  simp [map.Map.next,step,stream.closure.Insts.CoreOpsFunctionFnMutTupleUsizeLine.call_mut,
    OverflowMode.liftAddSize inc]

theorem done (n : Std.Usize) :
    map.Map.next numbers stream.closure.Insts.CoreOpsFunctionFnMutTupleUsizeLine ⟨⟨n,n⟩,n⟩ = ok (none,⟨⟨n,n⟩,n⟩) := by
  simp [map.Map.next,core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,
    core.cmp.impls.PartialOrdUsize.lt]

theorem shut (n i left cap : Std.Usize) (zero : left.val = 0) :
    reader.next (state n i left cap) = ok (none,state n i left cap) := by
  simp [map.Map.next,state,take.IteratorTake.next,zero]

theorem finish (n left cap k : Std.Usize) (pos : 0 < left.val) (sub : left - 1#usize = ok k) :
    reader.next (state n n left cap) = ok (none,state n n k cap) := by
  simp only [map.Map.next.eq_def (IteratorTake (IteratorEnumerate producer)),state,take.IteratorTake.next,Nat.ne_of_gt pos,ite_false,
    sub,enumerate.IteratorEnumerate.next,done,bind_ok,uncurry]

theorem read (n i left cap j k : Std.Usize) (pos : 0 < left.val)
    (sub : left - 1#usize = ok k) (inc : i + 1#usize = ok j)
    (src : map.Map.next numbers stream.closure.Insts.CoreOpsFunctionFnMutTupleUsizeLine ⟨⟨i,n⟩,i⟩ = ok (some (Line.Diagnostic i j),⟨⟨j,n⟩,j⟩)) :
    reader.next (state n i left cap) =
      ok (some (if i = cap then Line.Notice stop else Line.Diagnostic i j),state n j k cap) := by
  simp only [map.Map.next.eq_def (IteratorTake (IteratorEnumerate producer)),state,take.IteratorTake.next,Nat.ne_of_gt pos,ite_false,sub,
    enumerate.IteratorEnumerate.next,src,inc,bind_ok,uncurry,
    limit_errors.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeTT.call_mut]
  split <;> simp [core.convert.IntoFrom.into,Line.Insts.CoreConvertFromSharedStaticStr.from,
    ERROR_LIMIT_REACHED,stop,toStrChunks_eq]

#print axioms start
#print axioms advance
#print axioms done
#print axioms shut
#print axioms finish
#print axioms read

end Wasm.Kind.Probe
