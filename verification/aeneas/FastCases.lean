import PeFastReloc

/-! A call to 0x1020 from 0x1000 with one byte after its field, an address
that the loader moves, and the count of sections in two fields. -/
open Aeneas Aeneas.Std Result bald_pe_fast_reloc
namespace FastCases

def field (l : List Std.U8) (h : l.length ≤ 8 := by decide) : Slice Std.U8 := .from l (by scalar_tac)

def apply (kind : Std.U16) (file : Slice Std.U8) : Option (Bool × List Nat × List (Nat × Nat)) :=
  match (do apply_fast (← loaded_amd64 kind 0x1020#u64 0x140000000#u64) file 0#usize 0x1000#u64 (alloc.vec.Vec.new _)).match with
  | .ok (b,out,relocs) => some (b,out.val.map (·.val),relocs.val.map fun r => (r.1.val,r.2.val))
  | _ => none

def FastTail := apply 5#u16 (field [0#u8,0#u8,0#u8,0#u8])

def FastAddress := apply 1#u16 (field [2#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8])

def FastCount : Option (List Nat) :=
  match (finish_absolute_sections (field [255#u8,0#u8,9#u8,7#u8,0#u8]) (.from [3#usize,0#usize] (by scalar_tac)) true).match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

def spans : List (core.ops.range.Range Std.Usize) := [⟨9#usize,12#usize⟩,⟨2#usize,5#usize⟩,⟨5#usize,7#usize⟩]

/-- The sites that three disjoint ranges leave, and the ranges after the sort. -/
def discarded : Option (List Nat × List Nat) :=
  match (discard_rewritten (.from [11#usize,0#usize,7#usize,5#usize,2#usize,12#usize] (by simp; scalar_tac))
      (.from spans (by simp [spans]; scalar_tac))).match with
  | .ok (kept,sorted) => some (kept.val.map (·.val),sorted.val.map (·.start.val))
  | _ => none

def FinalSites := discarded
def FinalOrder := discarded

def pads (n : Nat) (h : n ≤ 28 := by decide) : Slice Std.U8 := .from (List.replicate n 0xcc#u8) (by simp; scalar_tac)

def code (m : Result (core.result.Result Unit thunk.Fault × Slice Std.U8)) : Option (List Nat) :=
  match m.match with
  | .ok (.Ok (),out) => some (out.val.map (·.val))
  | _ => none

/-- The RVA of a symbol below its section. -/
def FastRva : Option (Bool × List Nat) :=
  match (write_local_rva (field [0xfe#u8,255#u8,255#u8,255#u8]) 0#usize 1#u64).match with
  | .ok (b,out) => some (b,out.val.map (·.val))
  | _ => none

/-- A PE32 pointer. -/
def FastPointer : Option (Bool × List Nat) :=
  match (write_address (field [7#u8,7#u8,7#u8,7#u8]) 0#usize 0x402000#u64 true).match with
  | .ok (b,out) => some (b,out.val.map (·.val))
  | _ => none

/-- Jumps through the slot at 0x3008 from 0x1000. -/
def FastJump := code (thunk.write_import_thunk (pads 8) false 0x1000#u64 0x3008#u64)
def FastLoad := (code (thunk.write_import_thunk (pads 12) true 0x1000#u64 0x3008#u64)).map fun b => (b.drop 4).take 4

/-- The branch of a check thunk, and the end of a long one. -/
def FastCheck := (code (thunk.write_check (pads 20) 0x1000#u64 0x3008#u64 0x1040#u64 0x2000#u64)).map (·.drop 16)
def FastFar := (code (thunk.write_check (pads 28) 0x1000#u64 0x3008#u64 0x1040#u64 0x2010#u64)).map (·.drop 16)

/-- A caller without short forms that records each relocation with its number. -/
def steps : fields.Steps Unit Unit Unit where
  find _ _ _ := ok (.Ok 7#usize,())
  short _ _ _ := ok .No
  apply _ _ file index _ site _ moves := do
    let moves ← moves.push (site,UScalar.cast .U16 index)
    ok (.Ok (),(),file,moves)
  overflow := ok ()

/-- Another that takes the type of a relocation for its number, and records that. -/
def kinds : fields.Steps Unit Unit Unit := { steps with
  find := fun _ _ r => ok (.Ok (UScalar.cast .Usize r.rtype),())
  apply := fun _ _ file _ _ site at_ moves => do
    let moves ← moves.push (site,UScalar.cast .U16 at_)
    ok (.Ok (),(),file,moves) }

def relocs (kind : Std.U16) : Slice bald_coff_types.Reloc := .from [⟨16#u32,(0#u32 : Std.U32),1#u16⟩,⟨32#u32,(0#u32 : Std.U32),kind⟩] (by scalar_tac)

def looped (inst : fields.Steps Unit Unit Unit) (kind : Std.U16) : Option (List (Nat × Nat)) :=
  match (fields.apply_fields inst (core.iter.traits.iterator.IteratorSliceIter _) () () (field []) ⟨relocs kind,0⟩ 0x1000#u64 (alloc.vec.Vec.new _)).match with
  | .ok (_,_,_,moves) => some (moves.val.map fun m => (m.1.val,m.2.val))
  | _ => none

def FieldOrder := looped steps 1#u16
/-- Two types at one symbol. -/
def FieldPair := looped kinds 2#u16

def rows : Slice (core.result.Result (Array Std.U32 3#usize) Unit) := .from [.Ok (Array.make 3#usize [1#u32,2#u32,32#u32])] (by scalar_tac)

def CorrectionRow : Option (List Nat) :=
  match (corrections.write_corrections (core.iter.traits.iterator.IteratorSliceIter _) (pads 24) ⟨rows,0⟩).match with
  | .ok (.Ok (),out) => some (out.val.map (·.val))
  | _ => none

end FastCases
