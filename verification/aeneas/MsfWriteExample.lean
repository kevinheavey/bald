import MsfWrite

/-! Two streams, of 514 bytes and of none, in a file of seven pages of 512 bytes, for which the assumptions of `MsfWrite.image_written` hold. -/
open Aeneas Aeneas.Std Result bald_pdb_msf_write
namespace MsfWriteExample

def plain : core.convert.AsRef (Slice Std.U8) (Slice Std.U8) := ⟨ok⟩
def full : Slice Std.U8 := .from (List.replicate 514 17#u8) (by rw [List.length_replicate]; scalar_tac)
def streams : Slice (Slice Std.U8) := .from [full,Slice.new _] (by scalar_tac)
def sizes : Slice Std.U32 := .from [514#u32,0#u32] (by scalar_tac)
def lists : Slice (alloc.vec.Vec Std.U32) := .from [⟨.from [4#u32,5#u32] (by scalar_tac)⟩,⟨.from [] (by scalar_tac)⟩] (by scalar_tac)
def listed : Slice Std.U32 := .from [6#u32] (by scalar_tac)
def out : Slice Std.U8 := .from (List.replicate 3584 0#u8) (by rw [List.length_replicate]; scalar_tac)

/-- **The file has both streams.** -/
theorem written : ∃ (a b c : Slice Std.U8) (d : alloc.vec.Vec Std.U8), write.write_front out 512#u32 7#u32 20#u32 listed = ok a ∧
    write.copy_streams plain a streams lists 512#usize = ok b ∧ write.encode_directory sizes lists 5#usize = ok d ∧
    write.copy_stream b d.deref listed 0#u32 512#usize = ok c ∧
    MsfImage.Image c.val 512 7 [List.replicate 514 17#u8,[]] [[4#u32,5#u32],[]] [6#u32] := by
  have width : (UScalar.cast .Usize 512#u32 : Std.Usize) = 512#usize := UScalar.eq_of_val_eq (by simp)
  obtain ⟨a,b,c,d,ra,rb,rd,rc,is,_⟩ := MsfWrite.image_written plain id (fun _ => rfl) out 512#u32 7#u32 20#u32 streams sizes lists listed 5#usize
    [List.replicate 514 17#u8,[]] [[4#u32,5#u32],[]] (by simp only [streams,full,Slice.from_val,List.map_cons,List.map_nil,id]; rfl) rfl (by simp) (by simp [-List.reduceReplicate]) (by simp [-List.reduceReplicate,sizes])
    (.cons (by simp [-List.reduceReplicate,MsfImage.up]) (.cons (by simp [MsfImage.up]) .nil))
    (by simp [-List.reduceReplicate,MsfImage.words]) (by rfl) (by decide) (by decide) (by decide) (by simp [-List.reduceReplicate,out])
  rw [width] at rb rc
  exact ⟨a,b,c,d,ra,rb,rd,rc,is⟩

#print axioms written
end MsfWriteExample
