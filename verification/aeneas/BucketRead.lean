import Buckets
import BucketBytes

/-! Decode complete four- and eight-byte cells. Evaluate the two
one-byte names with the extracted fold callbacks. -/
open Aeneas Aeneas.Std Result
open Evidence.Field buckets
namespace Evidence.Bucket

theorem wordCell (x : Std.U32) : word (cell x).to_slice = ok x := by
  simp only [word, allBytes, asArray,bind_ok, core.result.Result.unwrap, cell, read32]

theorem longCell (x : Std.U64) : long (core.num.U64.to_le_bytes x).to_slice = ok x := by
  simp only [long, allBytes, asArray,bind_ok, core.result.Result.unwrap, read64]

def one (x : Std.U8) : Bytes := .from [x] (by scalar_tac)

private theorem single {B F : Type} (f : core.ops.function.FnMut F (B × Std.U8) B)
    (b c : B) (op op' : F) (x : Std.U8) (call : f.call_mut op (b,x) = ok (c,op')) :
    core.slice.iter.IteratorSliceIter.fold f ⟨one x,0⟩ b op = ok c := by
  rw [core.slice.iter.IteratorSliceIter.fold,core.iter.traits.iterator.Iterator.fold.default,
      loop.eq_def]
  simp [core.slice.iter.IteratorSliceIter.next, one, call]
  rw [loop.eq_def]
  simp

private theorem left4 (x : Std.U32) :
    x <<< 4#i32 = ok (⟨x.bv <<< 4⟩ : Std.U32) ∧
      Std.U32.wrapping_shl x (IScalar.hcast .U32 4#i32) = ⟨x.bv <<< 4⟩ :=
  ⟨rfl,rfl⟩

private theorem right24 (x : Std.U32) :
    x >>> 24#i32 = ok (⟨x.bv >>> 24⟩ : Std.U32) ∧
      Std.U32.wrapping_shr x (IScalar.hcast .U32 24#i32) = ⟨x.bv >>> 24⟩ :=
  ⟨rfl,rfl⟩

theorem sysvA : sysv (one 97#u8) = ok 97#u32 := by
  simp [sysv, core.slice.Slice.iter]
  apply single (op' := ())
  simp only [sysv.closure.Insts.CoreOpsFunctionFnMutPairU32Shared1U8U32.call_mut,
    lift,bind_ok,left4,right24]
  rfl

theorem sysvC : sysv (one 99#u8) = ok 99#u32 := by
  simp [sysv, core.slice.Slice.iter]
  apply single (op' := ())
  simp only [sysv.closure.Insts.CoreOpsFunctionFnMutPairU32Shared1U8U32.call_mut,
    lift,bind_ok,left4,right24]
  rfl

theorem gnuA : gnu (one 97#u8) = ok 177670#u32 := by
  simp [gnu, core.slice.Slice.iter]
  apply single (op' := ())
  simp only [gnu.closure.Insts.CoreOpsFunctionFnMutPairU32Shared1U8U32.call_mut,lift,bind_ok]
  rfl

theorem gnuC : gnu (one 99#u8) = ok 177672#u32 := by
  simp [gnu, core.slice.Slice.iter]
  apply single (op' := ())
  simp only [gnu.closure.Insts.CoreOpsFunctionFnMutPairU32Shared1U8U32.call_mut,lift,bind_ok]
  rfl

end Evidence.Bucket
