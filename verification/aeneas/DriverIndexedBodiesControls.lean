import DriverIndexedBodiesRust

/-! Execute the generated body on repeated occurrences. The two objects
have distinct origins, and a gap in the mask must leave index 2 intact. -/
open Aeneas Aeneas.Std Result indexed_rust
namespace DriverIndexedBodiesControls

local instance : Foreign Unit := { SharedTypes.units Unit with type0 := Unit, type1 := Unit, type2 := Unit }

private def empty {α : Type} : Slice α := Slice.from [] (by simp)

private def file (rank : Std.U32) : bald_input_types.ObjectFile (σ := Unit) where
  «name» := toStr "lib.a(foo.o)"
  cache_record := none
  data := empty
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ⟨5#u32,rank,11#u32⟩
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

private def observe (middle : Bool) : Option (List Nat × List Nat × Nat × List Nat) :=
  let loaded := alloc.vec.Vec.from [bald_input_types.LoadedFile.Eager (file 7#u32),
    .Eager (file 9#u32), .Eager (file 7#u32)] (by simp; scalar_tac)
  let live := Slice.from [true,middle,true] (by simp; scalar_tac)
  match (materialize_pre_indexed .alone () loaded live none).match with
  | .ok (.Ok out) =>
    some (out.file_indices.val.map (·.val), out.files.val.map (·.origin.rank.val),
      out.dsos.val.length, out.dso_indices.val.map (·.val))
  | _ => none

def results := (observe true, observe false)

end DriverIndexedBodiesControls
