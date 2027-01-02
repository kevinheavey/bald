import InputMaterialize

/-! A nonzero archive prefix, rank and extraction order distinguish forwarding
the parsed file from constructing a fresh origin. -/
open Aeneas Aeneas.Std Result bald_input_materialize
namespace MaterializeExtractCases

local instance : Foreign Unit := { SharedTypes.units Unit with type0 := Unit, type1 := Unit, type2 := Unit }
local instance : Calls Unit := ⟨fun _ => ok (), fun _ _ _ _ => fail .undef⟩

private def empty {α : Type} : Slice α := Slice.from [] (by simp)

private def file : bald_input_types.ObjectFile (σ := Unit) where
  «name» := toStr "lib.a(foo.o)"
  cache_record := none
  data := empty
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ⟨5#u32,7#u32,11#u32⟩
  name_flags := ()
  section_features := ()
  common_storage := none
  has_deplibs := false
  attributes_section := none
  sections := empty
  shstrtab := empty
  symbols := empty
  strtab := empty
  shndx_ext := empty
  first_global := 0#usize
  local_frames := none
  relas := ⟨empty,empty,false,empty⟩
  lazy_relas := empty
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := empty
  comdat_order := empty
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := empty
  gsym_meta := empty
  sec_name_lens := empty
  sec_class := empty
  copied_bytes := 0#u64
  section_sizes := ()
  merge_bytes := 0#u64
  versioned_globals := false
  symbol_features := ()
  has_merge_symbol := false
  may_have_link_order := false
  unknown_alloc_type := false
  nonalloc_relocations := false
  link_order_sections := empty
  version_codes := empty
  place_hints := empty
  decompressed := none

def DirectEager : Option (List Nat) :=
  match (materialize_one .alone () (.Object file) false).match with
  | .ok (.Ok (.Eager obj)) => some [obj.origin.archive_name_len.val, obj.origin.rank.val, obj.origin.extraction_order.val]
  | _ => none

def DirectBatch : Option Nat :=
  let raw := alloc.vec.Vec.from [bald_input_types.RawInput.Object file] (by simp; scalar_tac)
  match (materialize_partial .alone () raw true true).match with
  | .ok (.Ok (out, none)) => some out.val.length
  | _ => none

end MaterializeExtractCases
