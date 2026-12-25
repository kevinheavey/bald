import OutputPatchValidate

/-! Observations on small lists of repairs, and on a field which earlier repairs touch. -/
open Aeneas Aeneas.Std Result bald_output_patch_validate
namespace PatchValidateCases

abbrev Write := bald_input_cache_patch.FieldWrite

theorem room {T : Type} (l : List T) (h : l.length ≤ 3) : l.length ≤ Std.Usize.max := by scalar_tac

def code (offset : Std.U64) (width : Std.U8) (value : Std.U64) : Write := { output_offset := offset, width := width, value := value, target := .Section }

/-- The rows made of two repairs in a file of 24 bytes with sections 1..12 and 12..24, or none if refused. -/
def admits (w v : Write) (expected : Option (List (Nat × Nat))) : Bool :=
  match (checked_writes false 24#usize (.from [w,v] (room _ (by simp))) false (.from [(1#usize,12#usize),(12#usize,24#usize)] (room _ (by simp)))).match with
  | .ok (.Ok rows) => some (rows.val.map fun r => (r.output.start.val,r.output.end.val)) == expected
  | .ok (.Err _) => expected.isNone
  | _ => false

/-- A repair across two sections. -/
def PUB1 : Bool := admits (code 10#u64 4#u8 0#u64) (code 2#u64 1#u8 0#u64) none

def RepairWide : Bool := admits (code 2#u64 9#u8 0#u64) (code 14#u64 1#u8 0#u64) none

/-- One place, two values. -/
def RepairValues : Bool := admits (code 2#u64 4#u8 1#u64) (code 2#u64 4#u8 2#u64) none

/-- Neighbours, given in reverse. -/
def RepairTouch : Bool := admits (code 4#u64 2#u8 1#u64) (code 2#u64 2#u8 2#u64) (some [(2,4),(4,6)])

def original (start stop : Std.Usize) (value : Std.U64) : ValidatedWrite := ⟨⟨start,stop⟩,core.num.U64.to_le_bytes value⟩

/-- The field at 2..6 of ten zero bytes, before two earlier repairs. -/
def field (w v : ValidatedWrite) (expected : List Nat) : Bool :=
  match (original_field (.from (List.replicate 10 0#u8) (by rw [List.length_replicate]; scalar_tac)) ⟨2#usize,6#usize⟩ (.from [w,v] (room _ (by simp)))
      (Array.repeat 8#usize 0#u8)).match with
  | .ok (some s,_) => s.val.map (·.val) == expected
  | _ => false

/-- One original holds the whole field. -/
def FieldCovered : Bool := field (original 1#usize 7#usize 0x060504030201#u64) (original 7#usize 8#usize 9#u64) [2,3,4,5]

/-- One original starts before the field. -/
def FieldHead : Bool := field (original 1#usize 4#usize 0x030201#u64) (original 7#usize 8#usize 9#u64) [2,3,0,0]

/-- One original at each end. -/
def FieldBoth : Bool := field (original 1#usize 3#usize 0x0201#u64) (original 5#usize 7#usize 0x0403#u64) [2,0,0,3]

/-! One section of a patch. The input has the bytes 0, 1, ..., 9. -/

def input : Slice Std.U8 := .from ((List.range 10).map fun i => ⟨BitVec.ofNat _ i⟩) (by simp; scalar_tac)
def at_ (start stop : Std.Usize) : ValidatedRange := ⟨start,stop⟩
def shown (r : ValidatedRange) : Nat × Nat := (r.start.val,r.end.val)

/-- What a check gives, or none if it refuses. -/
def gives {α β ε : Type} [BEq β] (run : Result (core.result.Result α ε)) (show_ : α → β) (expected : Option β) : Bool :=
  match run.match with
  | .ok (.Ok x) => some (show_ x) == expected
  | .ok (.Err _) => expected.isNone
  | _ => false

/-- A section that ends with the file. -/
def PlanEnd : Bool := gives (section_output (some 4#u64) 4#u64 8#usize) (·.map shown) (some (some (4,8)))

/-- No room behind the section. -/
def PlanSlot : Bool := gives (section_slot (at_ 2#usize 6#usize) 1#u64 10#usize) shown (some (2,6))

def PlanFieldWidth : Bool := gives (field_repair { output_offset := 1#u64, width := 8#u8, value := 7#u64, target := .Section } 10#usize)
  (fun w => (shown w.output,w.bytes.val.map (·.val))) (some ((1,9),[7,0,0,0,0,0,0,0]))

/-- Input bytes 3 to 6 at 20 to 24 of the file, around these windows. -/
def windows (l : List (Std.Usize × Std.Usize)) (h : l.length ≤ 3) (expected : Option (List Nat)) : Bool :=
  gives (window_patch input 3#usize (at_ 20#usize 24#usize) (at_ 20#usize 24#usize)
    (.Explicit (.from (l.map fun w => ⟨w.1,w.2⟩) (room _ (by simpa using h))))) (fun p => p.input.val.map (·.val)) expected

def PlanInput : Bool := windows [(0#usize,1#usize),(2#usize,4#usize)] (by simp) (some [3,4,5,6])
def PlanWindowOrder : Bool := windows [(0#usize,2#usize),(1#usize,3#usize)] (by simp) none
def PlanCursor : Bool := PlanWindowOrder
def PlanWindowEnd : Bool := windows [(0#usize,5#usize)] (by simp) none

/-- Copies into 20 to 28 of the file, from input byte 1 on. -/
def copies (l : List (Std.Usize × Std.Usize × Std.Usize)) (h : l.length ≤ 3) (expected : Option (List ((Nat × Nat) × List Nat))) : Bool :=
  gives (gap_patch input 1#usize (at_ 20#usize 28#usize) (.from (l.map fun c => ⟨c.1,c.2.1,c.2.2⟩) (room _ (by simpa using h))))
    (fun v => v.val.map fun c => (shown c.output,c.input.val.map (·.val))) expected

def PlanGapEnd : Bool := copies [(0#usize,2#usize,0#usize),(4#usize,6#usize,3#usize)] (by simp) (some [((20,22),[1,2]),((23,25),[5,6])])
def PlanGapOrder : Bool := copies [(0#usize,2#usize,0#usize),(1#usize,2#usize,2#usize)] (by simp) none

def PlanResizeSlot : Bool := gives (resized 0#u64 9#u64 1#u64 4#u64 10#usize) (fun r => (shown r.1,shown r.2)) none
def PlanResizeEnd : Bool := gives (resized 2#u64 3#u64 1#u64 4#u64 10#usize) (fun r => (shown r.1,shown r.2)) (some ((2,3),(2,6)))

/-! A whole section. The output has 40 bytes, and gives room in 8 to 24. -/

instance : Foreign Unit := by
  constructor
  case type2 => exact Slice Std.U8
  all_goals exact Unit

/-- Repairs as they are, without the checks of `RepairRows`. -/
def written (ws : Slice Write) : alloc.vec.Vec ValidatedWrite :=
  .from (ws.val.map fun w => ⟨⟨UScalar.cast .Usize w.output_offset,⟨(UScalar.cast .Usize w.output_offset).bv + (UScalar.cast .Usize w.width).bv⟩⟩,
    core.num.U64.to_le_bytes w.value⟩) (by simp)

instance : Calls Unit where
  function0 _ := ok .X64
  function1 bytes := ok bytes
  function2 _ := ok (.Ok (.X86_64,.from [(0#usize,40#usize)] (room _ (by simp))))
  function3 _ := ok (.Ok (.from [⟨8#usize,24#usize⟩] (room _ (by simp))))
  function4 _ _ := ok (.Ok ())
  function5 _ := ok (.Ok ())
  function6 _ ws := ok (.Ok (written ws))
  function7 _ ws places := ok (.Ok (written ws),places)
  -- The metadata section of the output is number 7.
  function8 _ m _ := ok (.Ok (m.section.val == 7))
  function9 _ := ok (.from [] (room _ (by simp)))

def output_ : Slice Std.U8 := .from (List.replicate 40 0#u8) (by rw [List.length_replicate]; scalar_tac)

def told : ValidatedPatchOperation → String × (Nat × Nat) × (Nat × Nat)
  | .Window p => ("window",shown p.output,shown p.slot)
  | .Gaps g => ("gaps",shown g.output,shown g.slot)
  | .Resize r => ("resize",shown r.output,shown r.slot)
  | .FieldWrite w => ("field",shown w.output,(0,0))
  | .CodeRewrites _ => ("code",(0,0),(0,0))

/-- The operations that a section adds, and the ranges that it claims, or none if it is refused. -/
def makes (s : bald_input_cache_patch.OutputPatch) (expected : Option (List (String × (Nat × Nat) × (Nat × Nat)) × List (Nat × Nat))) : Bool :=
  match (section_operations (σ := Unit) (output_,.from [] (room _ (by simp)),none) (input,s) (.from [] (room _ (by simp))) (.from [] (room _ (by simp)))).match with
  | .ok (.Ok _,ops,_,places) => some (ops.val.map told,places.val.map fun p => (p.start.val,p.end.val)) == expected
  | .ok (.Err _,_) => expected.isNone
  | _ => false

def part (off size : Std.U64) (mode : bald_input_cache_patch.PatchMode) : bald_input_cache_patch.OutputPatch := ⟨some off,size,2#usize,mode⟩

def SectionSlot : Bool := makes (part 10#u64 4#u64 (.Window .Empty 6#u64)) (some ([("window",(10,14),(10,16))],[(10,16)]))
def SectionGapSlot : Bool := makes (part 10#u64 4#u64 (.Gaps (.from [] (room _ (by simp))) 6#u64)) (some ([("gaps",(10,14),(10,16))],[(10,16)]))
/-- The slot goes on past the code that gives room. -/
def SectionRoom : Bool := makes (part 20#u64 4#u64 (.Window .Empty 6#u64)) none
def SectionClaim : Bool := makes ⟨none,0#u64,0#usize,.FieldWrites (.from [{ output_offset := 3#u64, width := 2#u8, value := 7#u64, target := .Section }] (room _ (by simp)))⟩
  (some ([("field",(3,5),(0,0))],[(3,5)]))

/-! A resized section at 8 of the output: two bytes of old content, four new ones from input byte 2, a slot of 16. -/

/-- The fields that are written, as places and bytes. -/
def moves (t : bald_input_patch_relocs.RelocTransplant) (expected : Option (List ((Nat × Nat) × List Nat))) : Bool :=
  gives (moved_fields (.from ((List.range 40).map fun i => ⟨BitVec.ofNat _ i⟩) (by simp; scalar_tac)) (.from [] (room _ (by simp)))
    (at_ 8#usize 12#usize) (at_ 8#usize 24#usize) (.from [9#u8,9#u8,9#u8] (room _ (by simp))) (.from [t] (room _ (by simp))))
    (fun v => v.val.map fun w => (shown w.output,(w.bytes.val.take (w.output.end.val - w.output.start.val)).map (·.val))) expected

/-- An absolute field of two bytes moves from 4 to 1 and keeps its value. -/
def MoveOld : Bool := moves ⟨4#u32,1#u32,.Abs .B2⟩ (some [((9,11),[12,13])])
def MoveStart : Bool := MoveOld
/-- A fixed field must not move. -/
def MoveFixed : Bool := moves ⟨4#u32,1#u32,.Fixed .B2⟩ none
/-- The old field lies behind the slot. -/
def MoveSlot : Bool := moves ⟨15#u32,1#u32,.Abs .B2⟩ none

/-! The ranges that a patch claims, out of order. -/

def claims (l : List (Std.Usize × Std.Usize)) (h : l.length ≤ 3) (expected : Bool) : Bool :=
  match (apart (.from (l.map fun r => ⟨r.1,r.2⟩) (room _ (by simpa using h)))).match with
  | .ok (b,_) => b == expected
  | _ => false

def ApartTouch : Bool := claims [(4#usize,8#usize),(0#usize,4#usize)] (by simp) true
def ApartSort : Bool := claims [(0#usize,4#usize),(4#usize,6#usize)] (by simp) true

/-! Whole plans of two files, for the same output of 40 bytes. -/

def secs (l : List (Option bald_input_cache_patch.OutputPatch)) (h : l.length ≤ 3) : alloc.vec.Vec bald_input_cache_patch.PatchSec :=
  .from (l.map fun s => ⟨s,none,none⟩) (room _ (by simpa using h))

def file (note : bald_input_cache_patch.NoteFields) (secs : alloc.vec.Vec bald_input_cache_patch.PatchSec) : bald_input_cache_patch.PatchFile (σ := Unit) :=
  { protected_tails := .from [] (room _ (by simp)), route_changes := .from [] (room _ (by simp)), member_drifts := none, branches_changed := false,
    symbol_sizes_changed := false, path := "", data := input, input_size := 10#u64, secs := secs, drifted := .from [] (room _ (by simp)),
    symsize_commits := .from [] (room _ (by simp)), note := note, entry_mtime_off := 0#usize, new_chash := 0#u64, new_patch_check := 0#u32,
    additional_checks := .from [] (room _ (by simp)), key_renames := .from [] (room _ (by simp)), verified_time := none }

def same (off : Std.U64) : Option bald_input_cache_patch.OutputPatch := some (part off 2#u64 (.Window .Empty 2#u64))

/-- Two sections and a gap in the first file and one section in the second, an earlier change, one repair, metadata and a build ID. -/
def whole (last : Std.U64) (repair : Std.U64) (metadata : Std.Usize) (id : Std.U32) (expected : Option (List (Nat × Nat) × Option (Nat × Nat))) : Bool :=
  match (validate_patch_plan (σ := Unit) output_
    { lld := false, metadata := some ⟨metadata,30#u64,.from [1#u8,2#u8] (room _ (by simp))⟩, originals := .from [code 12#u64 1#u8 0#u64] (room _ (by simp)),
      repairs := .from [code repair 1#u8 0#u64] (room _ (by simp)), code_rewrites := .from [()] (room _ (by simp)),
      files := .from [file ⟨1#usize,by simp⟩ (secs [same 0#u64,none,same 2#u64] (by simp)),file ⟨1#usize,by simp⟩ (secs [same last] (by simp))] (room _ (by simp)),
      build_id := some ⟨4#u64,id⟩ }).match with
  | .ok (.Ok p) => some (p.operations.val.map fun o => (told o).2.1,p.build_id.map shown) == expected
  | .ok (.Err _) => expected.isNone
  | _ => false

def usual : Option (List (Nat × Nat) × Option (Nat × Nat)) := some ([(12,13),(0,2),(2,4),(28,30),(30,32),(14,15),(0,0)],some (4,8))
def FilesFirst : Bool := whole 28#u64 14#u64 7#usize 4#u32 usual
def FilesSection : Bool := FilesFirst
def FilesParts : Bool := FilesFirst
def FinishOrder : Bool := FilesFirst
/-- The last section starts in the metadata. -/
def FinishApart : Bool := whole 29#u64 14#u64 7#usize 4#u32 none
/-- The last section starts at the second byte of the metadata. -/
def MetaClaim : Bool := whole 31#u64 14#u64 7#usize 4#u32 none
def MetaFound : Bool := whole 28#u64 14#u64 6#usize 4#u32 none
/-- The last section starts in the build ID. -/
def IdClaim : Bool := whole 7#u64 14#u64 7#usize 4#u32 none
/-- The repair is the last byte of the build ID. -/
def IdRepair : Bool := whole 28#u64 7#u64 7#usize 4#u32 none
/-- No build ID has 21 bytes. -/
def IdSize : Bool :=
  match (build_id_range ⟨4#u64,21#u32⟩ 40#usize (.from [] (room _ (by simp)))).match with
  | .ok (.Err _,_) => true
  | _ => false

end PatchValidateCases
