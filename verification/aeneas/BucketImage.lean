import BucketAccess

/-! The GNU header is followed by an eight-byte bloom word, one
bucket and two chain words. Prove the framing from the byte layout,
including the split of the 64-bit word across two records. -/
open Aeneas Aeneas.Std Result Evidence.Field
namespace Evidence.Bucket

def fixedHeader := packed [1#u32,1#u32,1#u32,6#u32] (by scalar_tac)
def links (h a c : Std.U32) := packed [h,a,c] (by scalar_tac)

theorem fixedLen : fixedHeader.val.length = 16 := by
  simp only [fixedHeader,packed,Slice.from_val,flatSize,List.length_map]
  rfl

theorem linkLen (h a c : Std.U32) : (links h a c).val.length = 12 := by
  simp only [links,packed,Slice.from_val,flatSize,List.length_map]
  rfl

theorem bloomLen (b : Std.U64) : (bloomBytes b).val.length = 8 := by
  simp [bloomBytes,Std.Array.to_slice]

def gnuBytes (b : Std.U64) (h a c : Std.U32) : Bytes :=
  .from (fixedHeader.val ++ (bloomBytes b).val ++ (links h a c).val)
    (by rw [List.length_append,List.length_append,fixedLen,bloomLen,linkLen]; scalar_tac)

def low (b : Std.U64) : Four :=
  .from ((bloomBytes b).val.take 4) (by simp [bloomLen])

def high (b : Std.U64) : Four :=
  .from ((bloomBytes b).val.drop 4) (by simp [bloomLen])

def records (b : Std.U64) (h a c : Std.U32) : Cells :=
  .from [cell 1#u32,cell 1#u32,cell 1#u32,cell 6#u32,low b,high b,cell h,cell a,cell c]
    (by scalar_tac)

def payload (b : Std.U64) (h a c : Std.U32) : Cells :=
  .from [low b,high b,cell h,cell a,cell c] (by scalar_tac)

theorem nineWords (b : Std.U64) (h a c : Std.U32) :
    core.slice.Slice.as_chunks 4#usize (gnuBytes b h a c) =
      ok (records b h a c,Slice.from [] (by simp)) := by
  apply core.slice.Slice.as_chunks.exact _ _ _ (by simp)
  have both : (low b).val ++ (high b).val = (bloomBytes b).val := by
    simp [low,high]
  simp only [gnuBytes,Slice.from_val,records,fixedHeader,links,packed,List.map_cons,
    List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
  rw [← List.append_assoc (low b).val (high b).val,both]

theorem bloomWindow (b : Std.U64) (h a c : Std.U32) :
    core.slice.index.SliceIndexRangeUsizeSlice.index ⟨16#usize,24#usize⟩
      (gnuBytes b h a c) = ok (bloomBytes b) := by
  rw [core.slice.index.SliceIndexRangeUsizeSlice.index]
  split
  · apply congrArg ok
    apply Slice.ext
    simp only [gnuBytes,Slice.from_val,List.slice,List.append_assoc]
    change ((fixedHeader.val ++ ((bloomBytes b).val ++ (links h a c).val)).drop 16).take 8 = _
    rw [List.drop_left' fixedLen,List.take_left' (bloomLen b)]
  · rename_i bad
    simp [Slice.length,gnuBytes,fixedLen,bloomLen,linkLen] at bad

#print axioms nineWords
end Evidence.Bucket
