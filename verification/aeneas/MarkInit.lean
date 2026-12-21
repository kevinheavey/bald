import Bitmap
import MarkLayout

/-! The production constructor maps each worker word to its exact
population and sums these counts with inherited overflow checks. -/
open Aeneas Aeneas.Std Result bitmap core.iter.traits.iterator
namespace Wasm.Marks

def weight (w : Std.U64) := UScalar.cast .Usize (core.num.U64.count_ones w)

theorem construct (ds : Rows) (ws : Words) (fits : count ws.val ≤ Usize.max) :
    ∃ n, Reachable.from_bits ds ws = ok (.Bits ds ws n) ∧ n.val = count ws.val := by
  let fn := Reachable.from_bits.closure.Insts.CoreOpsFunctionFnMutTupleShared0U64Usize
  have source : (IteratorSliceIter Std.U64).Yields ⟨ws.deref,0⟩ ws.val :=
    by simpa only [List.drop_zero,alloc.vec.Vec.deref,Slice.from_val] using Iterator.Yields.ofSlice ws.deref 0
  have mapped := source.map fn () weight (by
    intro w _
    simp [fn,weight,Reachable.from_bits.closure.Insts.CoreOpsFunctionFnMutTupleShared0U64Usize.call_mut,lift])
  have total : ((ws.val.map weight).map UScalar.val).sum = count ws.val := by
    simp only [count,List.map_map,Function.comp_def,weight,scalarOnes]
  obtain ⟨n,checked,wrapping,value⟩ := mapped.sumUsize (total.symm ▸ fits)
  refine ⟨n,?_,value.trans total⟩
  unfold Iterator.sum at checked wrapping
  dsimp only [fn] at checked wrapping
  simp only [Reachable.from_bits,core.slice.Slice.iter,Iterator.map.default,bind_ok]
  simp only [And.intro checked wrapping,bind_ok]

#print axioms construct
end Wasm.Marks
