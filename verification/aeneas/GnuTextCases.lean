import LayoutBinOrdering

/-! The inputs of one output section, sorted by their names. -/
open Aeneas Aeneas.Std Result bald_layout_bin_ordering
namespace GnuTextCases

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

instance : ForeignCalls Unit := ⟨fun _ h => ok (Slice.from [⟨h.sh_name.bv.setWidth 8⟩] (by simp; scalar_tac))⟩

private def none_ {α : Type} : Slice α := Slice.from [] (by simp)

private def section_ (called : Std.U32) : bald_elf_abi.Shdr := ⟨called,1#u32,6#u64,0#u64,0#u64,4#u64,0#u32,0#u32,4#u64,0#u64⟩

/-- Three sections. Their names have one byte: 9, 5 and 9. -/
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
  sections := Slice.from [section_ 9#u32,section_ 5#u32,section_ 9#u32] (by simp; scalar_tac)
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

/-- The key is the first byte of the name. -/
private def first : core.ops.function.Fn Unit (Slice Std.U8) Std.U8 where
  FnMutInst := ⟨⟨fun _ s => Slice.index_usize s 0#usize⟩,fun f s => do
    let b ← Slice.index_usize s 0#usize
    ok (b,f)⟩
  call := fun _ s => Slice.index_usize s 0#usize

/-- The sections in their new order, each with its offset. -/
def SortedNames : Option (List (Nat × Nat)) :=
  let id (sec : Std.U32) : bald_input_types.InputSectionId := ⟨0#u32,sec⟩
  let list := alloc.vec.Vec.from [(0#u64,id 0#u32),(4#u64,id 1#u32),(8#u64,id 2#u32)] (by simp; scalar_tac)
  match (gnu_text.sort_by_name core.cmp.OrdU8 first .alone (Slice.from [object] (by simp; scalar_tac)) list ()).match with
  | .ok out => some (out.val.map fun e => let sec : Std.U32 := e.2.section; (sec.val,e.1.val))
  | _ => none

end GnuTextCases
