import ScriptGcRoots

/-! An alias of symbol 1 in section 1. Toggle only its discard bit. -/
open Aeneas Aeneas.Std Result bald_script_gc_roots
namespace DriverAliasStateControls
open bald_input_types bald_elf_abi bald_resolve_types

scoped instance : Foreign Unit := by constructor <;> exact Unit

def global : Global (σ := Unit) :=
  ⟨(),0#u32,.Section ⟨0#u32,1#u32⟩,3#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

def text : Shdr :=
  ⟨1#u32,1#u32,6#u64,0#u64,0#u64,8#u64,0#u32,0#u32,16#u64,0#u64⟩

def symbol : Sym :=
  ⟨1#u32,0x10#u8,0#u8,1#u16,0#u64,0#u64⟩

def obj : ObjectFile (σ := Unit) where
  «name» := toStr ""
  cache_record := none
  data := Slice.new _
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
  sections := Slice.from [
    ⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,text] (by scalar_tac)
  symbols := Slice.from [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,symbol] (by scalar_tac)
  strtab := Slice.from [0#u8,120#u8,0#u8] (by scalar_tac)
  shstrtab := Slice.from [0#u8,46#u8,116#u8,101#u8,120#u8,116#u8,0#u8] (by scalar_tac)
  shndx_ext := Slice.new _
  first_global := 1#usize
  local_frames := none
  relas := ()
  lazy_relas := Slice.new _
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := Slice.new _
  comdat_order := Slice.new _
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := Slice.new _
  gsym_meta := Slice.new _
  sec_name_lens := Slice.new _
  sec_class := Slice.new _
  copied_bytes := 0#u64
  section_sizes := ()
  merge_bytes := 0#u64
  versioned_globals := false
  symbol_features := ()
  has_merge_symbol := false
  may_have_link_order := false
  unknown_alloc_type := false
  nonalloc_relocations := false
  link_order_sections := Slice.new _
  version_codes := Slice.new _
  place_hints := Slice.new _
  decompressed := none

def mask (dead : Bool) := alloc.vec.Vec.from [false,dead] (by scalar_tac)

def names : Slice GlobalId := Slice.from [0#u32] (by scalar_tac)

def resolution : bald_resolve_types.Resolution (σ := Unit) where
  lld_symbol_ranks := alloc.vec.Vec.new _
  lazy_definitions := alloc.vec.Vec.new _
  lazy_default_versions := alloc.vec.Vec.new _
  name_hash_keys := ()
  globals := alloc.vec.Vec.from [global] (by scalar_tac)
  values := alloc.vec.Vec.new _
  file_globals := alloc.vec.Vec.from [names] (by scalar_tac)
  shards := ⟨alloc.vec.Vec.new _,none⟩
  start_stop_defined := alloc.vec.Vec.new _
  start_stop_renamed := alloc.vec.Vec.new _
  linker_aliases := alloc.vec.Vec.new _
  defsym_aliases := alloc.vec.Vec.from [0#u32] (by scalar_tac)
  has_common := false
  mixed_tls := false
  undefined := alloc.vec.Vec.new _
  undefined_tail := 0#usize
  positional_history := alloc.vec.Vec.new _
  strong_dynamic_references := alloc.vec.Vec.new _
  absolute_assigned := alloc.vec.Vec.new _
  fixed_assigned := alloc.vec.Vec.new _
  moving_absolute_assigned := alloc.vec.Vec.new _
  script_symbols := alloc.vec.Vec.new _
  dso_name_globals := alloc.vec.Vec.new _
  rejected_symbols := alloc.vec.Vec.new _
  active_script_provides := .Resolved
  script_locals := ⟨[]⟩
  inherited_version_nodes := none
  original_script_defs := ⟨[]⟩
  discarded_dynamic_sizes := ⟨[]⟩
  excluded_visibility := none
  gc_parents := none
  gc_dead_globals := alloc.vec.Vec.new _
  undefined_assigned := alloc.vec.Vec.new _
  script_sections := none
  cross_ref_sections := none
  debug_unwraps := alloc.vec.Vec.new _

def AliasSection : Option Nat :=
  match (obj.sym_real_section 1#usize).match with
  | .ok (some n) => some n.val
  | _ => none

end DriverAliasStateControls
