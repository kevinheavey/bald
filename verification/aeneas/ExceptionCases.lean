import PeImageMetadata
import ByName

/-! Two rows of ARM64 out of order, with and without room after them. Then an object with 8192 bytes of alignment for `.data` and 64 for `.tls$`, and an image of 144 bytes with the
thread-local directory in front. -/
open Aeneas Aeneas.Std Result bald_pe_image_metadata
namespace ExceptionCases

by_name Foreign Unit where
  else by first | exact Unit | exact fun _ => Unit
/-- What the plan for late DLLs has, with other bytes for each of its parts. -/
def late : bald_pe_delay_import.Output :=
  ⟨.from [1#u8] (by simp; scalar_tac),.from [2#u8] (by simp; scalar_tac),.from [3#u8,3#u8] (by simp; scalar_tac),.from [4#u8] (by simp; scalar_tac),.from [5#u8] (by simp; scalar_tac),alloc.vec.Vec.new _⟩

by_name Calls Unit where
  | exceptions.reuse_or_sort := fun _ s _ _ => ok s
  | Shared0T.Insts.CoreBorrowBorrow.borrow := fun x => ok x
  | bald_coff_index.SectionFamilies.TLS := ok 1#u8
  | bald_coff.CoffObject.has_sections := fun _ _ => ok true
  | bald_coff.CoffObject.section_name_at := fun _ i => ok (if i.val = 1 then .from [46#u8,116#u8,108#u8,115#u8,36#u8] (by simp; scalar_tac) else .from [46#u8,100#u8] (by simp; scalar_tac))
  | bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref := fun _ => ok (.from [⟨Array.make 8#usize (List.replicate 8 0#u8),0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u16,0#u16,0xc0e00040#u32⟩,
      ⟨Array.make 8#usize (List.replicate 8 0#u8),0#u32,0#u32,0#u32,0#u32,0#u32,0#u32,0#u16,0#u16,0xc0700040#u32⟩] (by simp; scalar_tac))
  | bald_pe_placements.Placements.len := fun _ => ok 2#usize
  | bald_pe_placements.Placements.Insts.CoreOpsIndexIndexUsizePlacement.index := fun _ _ => ok ⟨0#u32,0#u32,0#u64,.Retained,false,false⟩
  | core.result.Result.Insts.AnyhowContext.with_context := fun _ _ _ r _ => ok (match r with | .Ok v => .Ok v | .Err _ => .Err ())
  | bald_pe_image_layout.symbols.Symbols.name_context := fun _ _ _ => ok (by blank)
  | bald_pe_resolve_target.resolve_name := fun _ _ _ _ => ok (.Ok ⟨0x1000#u64,.Image none⟩)
  | bald_pe_delay_import.write := fun _ _ _ _ _ _ => ok (.Ok late)
  else by intros; exact fail .panic

def file : Slice Std.U8 :=
  (Array.make 28#usize [7#u8,7#u8,7#u8,7#u8,0#u8,32#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,16#u8,0#u8,0#u8,5#u8,0#u8,0#u8,0#u8,
    9#u8,9#u8,9#u8,9#u8,9#u8,9#u8,9#u8,9#u8]).to_slice

def table (reserve : Std.U64 × Std.U64) (size : Std.U64) : exceptions.Table :=
  { rva := 0x3000#u64, file_off := 4#u64, size, reserve, arm64 := true, i386 := false }

/-- The directory and the file after it. -/
def said (t : exceptions.Table) (mingw : Bool) : Option (List Nat × List Nat) :=
  match (exceptions.write .alone file t mingw none).match with
  | .ok (.Ok d,out) => some (d.val.map (·.val),out.val.map (·.val))
  | _ => none

def RowOrder := said (table (0#u64,0#u64) 16#u64) true

def RowReserve := said (table (16#u64,8#u64) 24#u64) true

def RowExtent := said (table (16#u64,8#u64) 24#u64) false

/-! ### Thread-local data -/

/-- The directory of an x64 image at 0x140000000: the template is from 64 to 128, and the index at 128. `flags` is the high half of its last word. -/
def directory (flags : Std.U8) : List Std.U8 :=
  [64#u8,0#u8,0#u8,0x40#u8,1#u8,0#u8,0#u8,0#u8, 128#u8,0#u8,0#u8,0x40#u8,1#u8,0#u8,0#u8,0#u8, 128#u8,0#u8,0#u8,0x40#u8,1#u8,0#u8,0#u8,0#u8, 0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,
    0#u8,0#u8,0#u8,0#u8, 0#u8,0#u8,flags,0#u8] ++ List.replicate 104 0#u8

def threads (flags : Std.U8) : Slice Std.U8 := .from (directory flags) (by simp [directory]; scalar_tac)

def object : bald_coff.CoffObject := by blank
def objects : Slice bald_coff.CoffObject := .from [object] (by simp; scalar_tac)
def used : bald_pe_write_plan.Def := ⟨0#u64,0#u32,none⟩

/-- The section with the directory has this many initialized bytes. -/
def prepared (raw : Std.U64) : bald_pe_write_prepare.Prepared :=
  let p : bald_pe_write_prepare.Prepared := by blank
  {p with
    outsecs := .from [⟨none,alloc.vec.Vec.new _,64#u32,4#u64,raw,0#u64,0#u64,true,none⟩] (by simp; scalar_tac)
    out_index := ⟨[(.from [46#u8,116#u8,108#u8,115#u8] (by simp; scalar_tac),0#u32)]⟩
    placements := .from [()] (by simp; scalar_tac) }

def aligned (raw : Std.U64) := metadata.set_tls_alignment .alone (threads 0#u8) objects (prepared raw) used .Pe32Plus false

/-- The bytes that aren't zero, with their places. -/
def nonzero (raw : Std.U64) : Option (List (Nat × Nat)) :=
  match (aligned raw).match with
  | .ok (_,out) => some ((out.val.map (·.val)).zipIdx.filterMap fun (b,i) => if b = 0 then none else some (i,b))
  | _ => none

def TlsMarked := nonzero 144#u64
def TlsWord := nonzero 144#u64
def TlsLast := nonzero 40#u64

/-! ### Late DLLs -/

/-- All parts are in one section, which starts at 4 in the file. -/
def layout : bald_pe_write_prepare.DelayLayout := ⟨0#u32,0#u32,2#u64,0#u32,4#u64,0#u32,8#u64,0#u32,10#u64⟩
def delayed : bald_pe_write_prepare.Prepared :=
  {prepared 16#u64 with
    outsecs := .from [⟨none,alloc.vec.Vec.new _,64#u32,4#u64,16#u64,0#u64,4#u64,true,none⟩] (by simp; scalar_tac)
    delay_layout := some layout }
def empty : Slice Std.U8 := .from (List.replicate 20 0#u8) (by simp; scalar_tac)
def loaded := metadata.write_delay_imports empty delayed (by blank) (by blank) 0x140000000#u64

def lateBytes : Option (List (Nat × Nat)) :=
  match loaded.match with
  | .ok (.Ok _,out) => some ((out.val.map (·.val)).zipIdx.filterMap fun (b,i) => if b = 0 then none else some (i,b))
  | _ => none

def LateText := lateBytes
def LateOffset := lateBytes

end ExceptionCases
