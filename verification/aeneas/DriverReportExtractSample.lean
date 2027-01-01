import ResolveWalk

/-! A strict GNU collision on x, at (0,1) and (1,2). Both symbols have value
seven. Making both absolute therefore suppresses the error. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
open bald_input_types bald_resolve_types region
namespace DriverReportExtractSample

instance : Foreign Unit := by
  constructor
  case type0 => exact fun _ => Unit
  case type1 => exact fun _ _ => Unit
  case type2 => exact Slice Std.U8
  all_goals exact Unit

/-- Only ShortBytes.get and symbol_name are needed on this path. -/
instance : Calls Unit where
  function0 := ok
  function1 _ _ _ := fail .undef
  function2 _ _ _ _ := fail .undef
  function3 _ _ _ _ := fail .undef
  function4 _ _ _ := fail .undef
  function5 _ _ _ _ _ _ _ _ := fail .undef
  function6 _ _ := fail .undef
  function7 _ _ _ := ok (.Borrowed (toStr "x"))
  function8 := ok
  function9 _ _ _ _ _ := fail .undef
  function10 _ _ := fail .undef
  function11 _ := fail .undef
  function12 _ _ := fail .undef
  function13 _ := fail .undef

def bytes : Slice Std.U8 := Slice.from [120#u8] (by scalar_tac)
def sym (index : Std.U16) : bald_elf_abi.Sym := ⟨1#u32,16#u8,0#u8,index,7#u64,0#u64⟩
def zero : bald_elf_abi.Sym := ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩

def list {α : Type} (xs : List α) (h : xs.length ≤ 100 := by simp) : Slice α := Slice.from xs (by scalar_tac)

def object (second : Bool) (index : Std.U16) (flags : Std.U32) : ObjectFile (σ := Unit) where
  «name» := toStr ""
  cache_record := none
  data := list []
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
  sections := list [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
    ⟨0#u32,1#u32,2#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩]
  shstrtab := list []
  symbols := if second then list [zero,zero,sym index] else list [zero,sym index]
  strtab := list [0#u8,120#u8,0#u8]
  shndx_ext := list []
  first_global := if second then 2#usize else 1#usize
  local_frames := none
  relas := ()
  lazy_relas := list []
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := list []
  comdat_order := list []
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := list []
  gsym_meta := list [⟨1#u32,flags,0#u64,0#u64⟩]
  sec_name_lens := list []
  sec_class := list []
  copied_bytes := 0#u64
  section_sizes := ()
  merge_bytes := 0#u64
  versioned_globals := false
  symbol_features := ()
  has_merge_symbol := false
  may_have_link_order := false
  unknown_alloc_type := false
  nonalloc_relocations := false
  link_order_sections := list []
  version_codes := list []
  place_hints := list []
  decompressed := none

def previous : InputSymbolId := ⟨0#u32,1#u32⟩
def globalX : Global (σ := Unit) :=
  ⟨bytes,0#u32,.Section previous,3#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

def sink (a b : ObjectFile (σ := Unit)) : Clashes (σ := Unit) :=
  let files := list [a,b]
  { inputs := ⟨files,list [none,none],⟨false,false⟩⟩
    names := ⟨files,list [],list [],list [],list [],list []⟩
    shard := 0#usize
    real_bindings := ⟨[]⟩
    demangle := false
    unique_sources := none
    errors := alloc.vec.Vec.from [] (by scalar_tac)
    places := alloc.vec.Vec.from [] (by scalar_tac) }

end DriverReportExtractSample
