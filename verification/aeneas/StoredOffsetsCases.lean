import LayoutBinOrder

/-! The offsets that a sort gives to three inputs, as they are stored, one write to real rows, the order of three SHF_LINK_ORDER inputs, and
two inputs in a new order, and the inputs of one output section. -/
open Aeneas Aeneas.Std Result bald_layout_bin_order
namespace StoredOffsetsCases

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  type9 := Unit
  type10 := Unit
  type11 := Unit
  type12 := Unit
  type13 := Unit
  type14 := Unit
  type15 := Unit
  function0 := fun _ _ _ size => ok size
  function1 := fun _ _ => ok none

/-- Rows that keep a list of what they are told: file, section and offset. -/
def written : Rows (List (Nat × Nat × Nat)) := ⟨fun rows input offset =>
  let file : Std.U32 := input.file
  let sec : Std.U32 := input.section
  ok (rows ++ [(file.val,sec.val,offset.val)])⟩

def StoredPlace : Option (List (Nat × Nat × Nat)) :=
  let id (file sec : Std.U32) : bald_input_types.InputSectionId := ⟨file,sec⟩
  let pairs := [(id 1#u32 4#u32,0#u64),(id 0#u32 2#u32,8#u64),(id 1#u32 3#u32,16#u64)]
  match (store written (core.iter.traits.iterator.IteratorSliceIter _) [] ⟨Slice.from pairs (by simp [pairs]; scalar_tac),0⟩).match with
  | .ok rows => some rows
  | _ => none

/-- The sections of file 0 in their order. The first two describe something, the third nothing. -/
def LinkedOrder : Option (List Nat) :=
  let row (last : Bool) (rank offset : Std.U64) (sec : Std.U32) : Linked := ⟨last,rank,offset,⟨0#u32,sec⟩,⟨0#u32⟩⟩
  let rows := [row true 0#u64 0#u64 3#u32,row false 5#u64 1#u64 2#u32,row false 2#u64 9#u64 1#u32]
  match (sort_linked .alone (Slice.from rows (by simp [rows]; scalar_tac))).match with
  | .ok rows => some (rows.val.map fun r => let sec : Std.U32 := r.input.section; sec.val)
  | _ => none

/-- Offset 8 in a section at 100 with rank 3: the key with GNU ld and with LLD. -/
def LinkedKey : List (Option (Nat × Nat)) := [false,true].map fun lld =>
  match (Place.key ⟨100#u64,3#u64⟩ lld 8#u64).match with
  | .ok k => some (k.1.val,k.2.val)
  | _ => none

/-- The rows of two files, as output section and offset, after a write to section 1 of file 1. -/
def RowWrite : Option (List (List (Nat × Nat))) :=
  let row (out : Std.U32) (offset : Std.U64) : bald_layout_placement.Placement := ⟨out,offset⟩
  let file (rows : List bald_layout_placement.Placement) (few : rows.length ≤ 2 := by decide) := Slice.from rows (by scalar_tac)
  let table := Slice.from [file [row 9#u32 0#u64,row 8#u32 4#u64],file [row 7#u32 0#u64,row 9#u32 2#u64]] (by simp; scalar_tac)
  match (SliceSlicePlacement.Insts.Bald_layout_bin_orderRows.set_offset table ⟨1#u32,1#u32⟩ 16#u64).match with
  | .ok rows => some (rows.val.map fun r => r.val.map fun p => let out : Std.U32 := p.out_sec; (out.val,p.offset.val))
  | _ => none

private def none_ {α : Type} : Slice α := Slice.from [] (by simp)

private def section_ (size align : Std.U64) : bald_elf_abi.Shdr := ⟨0#u32,1#u32,2#u64,0#u64,0#u64,size,0#u32,0#u32,align,0#u64⟩

/-- Section 0 has 5 bytes and alignment 4, section 1 has 3 bytes and alignment 8. -/
private def object : bald_input_types.ObjectFile where
  «name» := toStr ""
  cache_record := none
  data := none_
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ()
  name_flags := ()
  section_features := ()
  common_storage := none
  has_deplibs := false
  attributes_section := none
  sections := Slice.from [section_ 5#u64 4#u64,section_ 3#u64 8#u64] (by simp; scalar_tac)
  shstrtab := none_
  symbols := none_
  strtab := none_
  shndx_ext := none_
  first_global := 0#usize
  local_frames := none
  relas := ()
  lazy_relas := none_
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := none_
  comdat_order := none_
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := none_
  gsym_meta := none_
  sec_name_lens := none_
  sec_class := none_
  copied_bytes := 0#u64
  section_sizes := ()
  merge_bytes := 0#u64
  versioned_globals := false
  symbol_features := ()
  has_merge_symbol := false
  may_have_link_order := false
  unknown_alloc_type := false
  nonalloc_relocations := false
  link_order_sections := none_
  version_codes := none_
  place_hints := none_
  decompressed := none

private def files : Slice bald_input_types.ObjectFile := Slice.from [object] (by simp; scalar_tac)

abbrev Table := Slice (Slice bald_layout_placement.Placement)

def output : bald_layout_merge_types.OutputSection where
  «name» := Slice.from [] (by simp)
  flags := 0#u64
  sh_type := 1#u32
  script_command := none
  align := 8#u64
  size := 11#u64
  entsize := 0#u64
  addr := 0#u64
  lma := 0#u64
  offset := 0#u64
  rank := 0#u16
  mbind_node := 0#u16
  inputs := 0#u8
  script_name_primary := false
  backend_metadata := 0#u8
  script_input_policy := 0#u8

private def table : Table :=
  Slice.from [Slice.from [⟨9#u32,0#u64⟩,⟨9#u32,8#u64⟩] (by simp; scalar_tac)] (by simp; scalar_tac)

private def offsets (r : Result ((core.result.Result Unit anyhow.Error) × Table × bald_layout_merge_types.OutputSection)) : Option (List Nat × Nat) :=
  match r.match with
  | .ok (_,rows,out) => some (rows.val.flatMap fun r => r.val.map (·.offset.val),out.size.val)
  | _ => none

/-- The offsets of both sections and the size of their output section, once section 1 is first. -/
def LaidRows : Option (List Nat × Nat) :=
  offsets (lay_out files ⟨⟨[]⟩,⟨[]⟩⟩ table output (Slice.from [⟨0#u32,1#u32⟩,⟨0#u32,0#u32⟩] (by simp; scalar_tac)))

/-- The same for a list with the old offsets. -/
def LaidReordered : Option (List Nat × Nat) :=
  offsets (lay_out_reordered .alone files ⟨⟨[]⟩,⟨[]⟩⟩ table output (Slice.from [(8#u64,⟨0#u32,1#u32⟩),(0#u64,⟨0#u32,0#u32⟩)] (by simp; scalar_tac)) false)

/-- The size and the alignment of section 0. -/
def InputGeometry : Option (Nat × Nat) :=
  match (input_geometry files ⟨⟨[]⟩,⟨[]⟩⟩ ⟨0#u32,0#u32⟩ none).match with
  | .ok g => some (g.1.val,g.2.val)
  | _ => none

/-- The offset, the file and the section of each input of output section 7 in two files. -/
def TextInputs : Option (List (Nat × Nat × Nat)) :=
  let row (out : Std.U32) (offset : Std.U64) : bald_layout_placement.Placement := ⟨~~~out,offset⟩
  let file (rows : List bald_layout_placement.Placement) (few : rows.length ≤ 3 := by decide) := Slice.from rows (by scalar_tac)
  let rows := Slice.from [file [row 7#u32 32#u64,row 8#u32 0#u64,row 7#u32 0#u64],file [row 7#u32 16#u64]] (by simp; scalar_tac)
  match (inputs_of .alone rows 7#u32).match with
  | .ok list => some (list.val.map fun e => let file : Std.U32 := e.2.file; let sec : Std.U32 := e.2.section; (e.1.val,file.val,sec.val))
  | _ => none

end StoredOffsetsCases
