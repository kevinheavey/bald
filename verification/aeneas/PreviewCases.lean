import OutputPatch

/-! Reads of a small patched image. -/
open Aeneas Aeneas.Std Result bald_output_patch bald_output_patch.bald_output_patch_validate bald_output_patch.bald_input_patch_spans
namespace PreviewCases

instance : Foreign Unit := ⟨Unit⟩

def field : ValidatedPatchOperation := .FieldWrite ⟨⟨1#usize,9#usize⟩,Array.make 8#usize [1#u8,2#u8,3#u8,4#u8,5#u8,6#u8,7#u8,8#u8]⟩

def input : Slice Std.U8 := .from [1#u8,2#u8,3#u8,4#u8,5#u8,6#u8,7#u8,8#u8,9#u8,10#u8,11#u8,12#u8] (by scalar_tac)

/-- Twelve bytes at 10 whose first eight are protected, in a slot with one spare byte. -/
def section_ : ValidatedPatchOperation :=
  .Window ⟨⟨10#usize,22#usize⟩,input,.Explicit (.from [⟨0#usize,8#usize⟩] (by scalar_tac)),⟨10#usize,23#usize⟩⟩

def reach (operation : ValidatedPatchOperation) : Option (Nat × Nat) :=
  match (preview.written operation).match with
  | .ok (some r) => some (r.start.val,r.end.val)
  | _ => none

def X13 := reach field
def X25 := reach section_

def read (operation : ValidatedPatchOperation) (from_ to_ : Std.Usize) : Option (List Nat) :=
  match (preview.Preview.read ⟨64#usize,.from (List.replicate 64 0xaa#u8) (by scalar_tac),.from [operation] (by scalar_tac),none,.X86_64,true,
    .from [] (by scalar_tac)⟩ ⟨from_,to_⟩).match with
  | .ok (some bytes) => some (bytes.val.map (·.val))
  | _ => none

def PreviewGap := read section_ 16#usize 20#usize
def PreviewOrder := read section_ 16#usize 20#usize
def PreviewSlack := read section_ 21#usize 23#usize

/-- Every other byte of 34 is protected, too many windows to plan every gap. -/
def many : ValidatedPatchOperation :=
  .Window ⟨⟨0#usize,34#usize⟩,.from ((List.range 34).map fun i => ⟨BitVec.ofNat _ (i + 1)⟩) (by simp; scalar_tac),
    .Explicit (.from ((List.range 17).map fun i => ⟨⟨BitVec.ofNat _ (2 * i)⟩,⟨BitVec.ofNat _ (2 * i + 1)⟩⟩) (by simp; scalar_tac)),⟨0#usize,34#usize⟩⟩

def PreviewNear := read many 13#usize 15#usize

end PreviewCases
