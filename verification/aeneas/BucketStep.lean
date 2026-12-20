import OverflowMode
import BucketAccess

/-! One successful step checks the entire chain word except the low
bit and tests both probes before writing the mark. A clear low bit
continues with the next index. -/
open Aeneas Aeneas.Std Result ControlFlow buckets
open OverflowMode
namespace Evidence.Bucket

private theorem leftBit6 :
    1#u64 <<< 6#u32 = ok 64#u64 ∧
    Std.U64.wrapping_shl 1#u64 6#u32 = 64#u64 := by
  constructor <;> rfl

private theorem highBits177670 :
    177670#u32 >>> 6#u32 = ok 2776#u32 ∧
    Std.U32.wrapping_shr 177670#u32 6#u32 = 2776#u32 := by
  constructor <;> rfl

private theorem leftBit24 :
    1#u64 <<< 24#u32 = ok 16777216#u64 ∧
    Std.U64.wrapping_shl 1#u64 24#u32 = 16777216#u64 := by
  constructor <;> rfl

private theorem leftBit8 :
    1#u64 <<< 8#u32 = ok 256#u64 ∧
    Std.U64.wrapping_shl 1#u64 8#u32 = 256#u64 := by
  constructor <;> rfl

private theorem highBits177672 :
    177672#u32 >>> 6#u32 = ok 2776#u32 ∧
    Std.U32.wrapping_shr 177672#u32 6#u32 = 2776#u32 := by
  constructor <;> rfl

abbrev invalidIndex : Answer := .Err (toStr "invalid or repeated GNU hash chain index")
abbrev unfindable : Answer := .Err (toStr "GNU hash cannot find symbol")
abbrev excluded : Answer := .Err (toStr "GNU bloom filter excludes symbol")

noncomputable def scan (b : Std.U64) (a c : Std.U32) (x y : Bool) (i : Std.Usize) :=
  GnuTable.visit_loop lookup 0#usize (seen x y) names 1#usize 1#usize 6#u32 1#usize
    (bloomBytes b) (chains a c) i

theorem outside (b : Std.U64) (a c : Std.U32) (x y : Bool) (i : Std.Usize) (over : 2#usize ≤ i) :
    scan b a c x y i = ok (invalidIndex,seen x y) := by
  rw [scan,GnuTable.visit_loop,loop.eq_def]
  have bound : 2 ≤ i.val := by scalar_tac
  simp [GnuTable.visit_loop.body,seen,bound,invalidIndex]

private theorem readMask (b : Std.U64) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨0#usize⟩ (bloomBytes b) =
      ok (bloomBytes b) := fromZero b

set_option maxHeartbeats 800000 in
theorem probesA (b : Std.U64) (a c : Std.U32) :
    GnuTable.visit_loop.body lookup 0#usize names 1#usize 1#usize 6#u32 1#usize
        (bloomBytes b) (chains a c) (seen false false) 0#usize =
      if upper a ≠ upper 177670#u32 then ok (done (unfindable,seen false false))
      else if ¬ has b probeA then ok (done (excluded,seen false false))
      else if a.val % 2 = 0 then ok (cont (seen true false,1#usize))
      else ok (done (.Ok (),seen true false)) := by
  obtain ⟨_,div,_⟩ := UScalar.div_spec (idx 177670#u32) (y := 64#usize) (by simp)
  unfold idx at div
  have mark : (seen false false).set 0#usize true = seen true false := by
    apply Slice.ext; simp [seen,Slice.set,Slice.setAtNat]
  have view : (seen false false).val = [false,false] := rfl
  simp [GnuTable.visit_loop.body,firstMark,addSize (increment 1#usize 0#usize 1#usize (by simp)),
    lookup,BuiltinFn,names,gnuA,chainA,lift,wordCell,modOne,shiftChain,div,mulSize offsetZero,
    readMask,longBloom,Slice.index_mut_usize,view,mark,addSize (increment 0#usize 1#usize 1#usize (by simp)),
    show 177670#u32 % 64#u32 = ok 6#u32 by rfl,
    leftBit6,
    highBits177670,
    show 2776#u32 % 64#u32 = ok 24#u32 by rfl,
    leftBit24,
    has,excluded,unfindable]

set_option maxHeartbeats 800000 in
theorem probesC (b : Std.U64) (a c : Std.U32) (x : Bool) :
    GnuTable.visit_loop.body lookup 0#usize names 1#usize 1#usize 6#u32 1#usize
        (bloomBytes b) (chains a c) (seen x false) 1#usize =
      if upper c ≠ upper 177672#u32 then ok (done (unfindable,seen x false))
      else if ¬ has b probeC then ok (done (excluded,seen x false))
      else if c.val % 2 = 0 then ok (cont (seen x true,2#usize))
      else ok (done (.Ok (),seen x true)) := by
  obtain ⟨_,div,_⟩ := UScalar.div_spec (idx 177672#u32) (y := 64#usize) (by simp)
  unfold idx at div
  have mark : (seen x false).set 1#usize true = seen x true := by
    apply Slice.ext; simp [seen,Slice.set,Slice.setAtNat]
  have view : (seen x false).val = [x,false] := rfl
  simp [GnuTable.visit_loop.body,secondMark,addSize (increment 1#usize 1#usize 2#usize (by simp)),
    lookup,BuiltinFn,names,gnuC,chainC,lift,wordCell,modOne,shiftChain,div,mulSize offsetZero,
    readMask,longBloom,Slice.index_mut_usize,view,mark,
    show 177672#u32 % 64#u32 = ok 8#u32 by rfl,
    leftBit8,
    highBits177672,
    show 2776#u32 % 64#u32 = ok 24#u32 by rfl,
    leftBit24,
    has,excluded,unfindable]

end Evidence.Bucket
