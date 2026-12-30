import OutputProgramHeaders

/-! Program headers of small static layouts: kind, flags, file offset and alignment of each row. -/
open Aeneas Aeneas.Std Result
namespace ProgramHeaderCases
open bald_output_program_headers

def segment (flags : Std.U32) (vaddr offset filesz memsz : Std.U64) : bald_layout_placement.Segment :=
  { flags := flags, first := 0#usize, last := 0#usize, vaddr := vaddr, paddr := vaddr, offset := offset,
    filesz := filesz, memsz := memsz, align := 16#u64 }

def static (segments : List bald_layout_placement.Segment) (phnum : Std.U64) (h : segments.length ≤ Std.Usize.max) : ElfHeaderLayout :=
  { paged := true, arch := .X86_64, output_machine := 62#u16, osabi := 0#u8, abi_version := 0#u8, lld := false, pie := false,
    gnu_pie_executable := false, entry_addr := 0x401000#u64, e_flags := 0#u32, phnum := phnum, spare_program_headers := 1#u64,
    script_phdrs := none, dynamic := none, base := 0x400000#u64, outsecs := Slice.new _, segments := .from segments h,
    load_align := 4096#u64, phdr := false, relro := none, gnu_property_sec := none, note_segments := Slice.new _,
    eh_hdr_sec := none, sframe_sec := none,
    tls := some { vaddr := 0x402000#u64, paddr := 0x402000#u64, offset := 0x2000#u64, filesz := 8#u64, memsz := 16#u64, align := 8#u64 },
    stack_exec := false, gnu_stack := some 0#u64, openbsd_nobtcfi := false, openbsd_wxneeded := false, s390_pgste := false }

def table (segments : List bald_layout_placement.Segment) (phnum : Std.U64) (h : segments.length ≤ Std.Usize.max) :
    Option (List (Nat × Nat × Nat × Nat)) :=
  match (program_headers (static segments phnum h)).match with
  | .ok (.Ok rows) => some (rows.val.map fun r => (r.p_type.val,r.p_flags.val,r.p_offset.val,r.p_align.val))
  | _ => none

/-- Zero-filled data on the last page of the data, and on a page of its own. -/
def HeaderTable := table [segment 6#u32 0x402000#u64 0x2000#u64 0x10#u64 0x10#u64,segment 6#u32 0x402010#u64 0#u64 0#u64 0x100#u64,
  segment 6#u32 0x500020#u64 0#u64 0#u64 0x100#u64] 6#u64 (by simp; scalar_tac)

/-- Zero-filled data that asks for more than a page, after data on an earlier page. -/
def HeaderPage := table [segment 6#u32 0x412000#u64 0x3000#u64 0x10#u64 0x10#u64,
  { segment 6#u32 0x418000#u64 0#u64 0#u64 0x100#u64 with align := 0x10000#u64 }] 5#u64 (by simp; scalar_tac)

/-- A protected page at the end of data that has only 16 bytes in the file. -/
def HeaderRelro : Option (Nat × Nat × Nat) :=
  let segments : List bald_layout_placement.Segment := [segment 6#u32 0x412000#u64 0x3000#u64 0x10#u64 0x2000#u64]
  match (relro_row { static segments 5#u64 (by simp [segments]; scalar_tac) with relro := some ⟨0x3000#u64,0x412000#u64,0x1000#u64⟩ }).match with
  | .ok (some r) => some (r.p_offset.val,r.p_filesz.val,r.p_memsz.val)
  | _ => none

/-- A protected page without bytes in the file. -/
def HeaderRelroZero : Option (Nat × Nat × Nat) :=
  let segments : List bald_layout_placement.Segment := [segment 6#u32 0x412000#u64 0#u64 0#u64 0x2000#u64]
  match (relro_row { static segments 5#u64 (by simp [segments]; scalar_tac) with relro := some ⟨0x3000#u64,0x412000#u64,0x1000#u64⟩ }).match with
  | .ok (some r) => some (r.p_offset.val,r.p_filesz.val,r.p_memsz.val)
  | _ => none

/-- One row more than layout left room for. -/
def HeaderCount := table [] 2#u64 (by simp)

def HeaderStack := table [] 3#u64 (by simp)

/-- The order of LLD, with a row for the table itself. -/
def HeaderOrder : Option (List (Nat × Nat × Nat × Nat)) :=
  let segments : List bald_layout_placement.Segment := [segment 4#u32 0x400000#u64 0#u64 0x200#u64 0x200#u64]
  match (program_headers { static segments 5#u64 (by simp [segments]; scalar_tac) with lld := true, phdr := true }).match with
  | .ok (.Ok rows) => some (rows.val.map fun r => (r.p_type.val,r.p_flags.val,r.p_offset.val,r.p_filesz.val))
  | _ => none

/-- Place, width and number of the program headers, then the number of sections and the index of their names. -/
def HeaderSizes : Option (Nat × Nat × Nat × Nat × Nat) :=
  match (elf_header (static [] 3#u64 (by simp)) 4096#u64 9#u64).match with
  | .ok (.Ok h) => some (h.e_phoff.val,h.e_phentsize.val,h.e_phnum.val,h.e_shnum.val,h.e_shstrndx.val)
  | _ => none

/-- The section `.dynamic` at 0x2000. -/
def tags : bald_layout_merge_types.OutputSection := ⟨.new _,3#u64,6#u32,none,8#u64,0x100#u64,16#u64,0x2000#u64,0x2000#u64,0x2000#u64,0#u16,0#u16,0#u8,false,0#u8,0#u8⟩
/-- A program that can move, from GNU ld's command line, with a dynamic section. -/
def moving : ElfHeaderLayout := { static [segment 5#u32 0#u64 0#u64 0x1000#u64 0x1000#u64,segment 6#u32 0x2000#u64 0x2000#u64 0x100#u64 0x200#u64] 6#u64 (by simp; scalar_tac) with
  pie := true, gnu_pie_executable := true, base := 0#u64, tls := none, dynamic := some ⟨none,some 0#u32⟩, outsecs := .from [tags] (by simp; scalar_tac), phdr := true }
def room : Slice Std.U8 := .from (List.replicate 0x400 0xaa#u8) (by rw [List.length_replicate]; scalar_tac)

/-- The type of the file: ET_DYN, as the first segment is at zero. -/
def HeaderMoves : Option Nat := match (elf_header moving 4096#u64 9#u64).match with
  | .ok (.Ok h) => some h.e_type.val
  | _ => none
def HeaderStays : Option Nat := match (write_elf_headers (() : Unit) room moving 4096#u64 9#u64).match with
  | .ok (.Ok (),v) => v.val[16]?.map UScalar.val
  | _ => none

end ProgramHeaderCases
