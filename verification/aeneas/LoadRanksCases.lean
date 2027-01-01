import ResolveLoadOrder

/-! An object, two members of an archive that is scanned in a second pass
too, and an object that the archive's group reads between the passes. -/
open Aeneas Aeneas.Std Result bald_resolve_load_order
namespace LoadRanksCases

def list {T : Type} (l : List T) (h : l.length ≤ Usize.max := by scalar_tac) : Slice T := Slice.from l h

def visits : Slice bald_resolve_scan_order.Visit :=
  list [⟨2#u32,0#u32,0#u32⟩,⟨4#u32,1#u32,1#u32⟩,⟨4#u32,0#u32,1#u32⟩,⟨4#u32,0#u32,3#u32⟩,⟨4#u32,0#u32,1#u32⟩]

def shown (live : List Bool) (extracted : List Std.Usize) (h : live.length ≤ Usize.max) (g : extracted.length ≤ Usize.max) :
    Option (List Nat) :=
  match (ranks (Slice.from live h) (Slice.from extracted g) (some visits) none).match with
  | .ok (.Ok v) => some (v.val.map (·.val))
  | _ => none

/-- Input 1 is found in the second pass. Inputs 4 and 2 load in one visit, 4 first. -/
def RankPlace := shown [true,true,true,true,true] [4#usize,2#usize,1#usize] (by scalar_tac) (by scalar_tac)
def RankClear := shown [true,false,true,true,false] [2#usize] (by scalar_tac) (by scalar_tac)

def RankPass := RankPlace

/-- Three files with groups, of which the command's first was loaded last. -/
def GroupPlace : Option (List Nat) :=
  match (groups.read_order (R := List (Option Std.U32)) ⟨fun l i => ok (l[i.val]?.getD none)⟩ [some 3#u32,none,some 1#u32,some 2#u32] 4#usize).match with
  | .ok (some v) => some (v.val.map (·.val))
  | _ => none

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
  function0 _ := ok false

def file (origin : Std.U32) (groups : List bald_input_types.ComdatGroup) (h : groups.length ≤ 100 := by decide) : bald_input_types.ObjectFile (σ := Unit) where
  «name» := toStr ""
  cache_record := none
  data := list []
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ⟨0#u32,0#u32,origin⟩
  name_flags := ()
  section_features := ()
  common_storage := none
  has_deplibs := false
  attributes_section := none
  sections := list []
  shstrtab := list []
  symbols := list []
  strtab := list []
  shndx_ext := list []
  first_global := 0#usize
  local_frames := none
  relas := ()
  lazy_relas := list []
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := Slice.from groups (by scalar_tac)
  comdat_order := list []
  comdat_offsets := Array.repeat 17#usize 0#u32
  comdat_bytes := list []
  gsym_meta := list []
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

def group : bald_input_types.ComdatGroup := ⟨7#u64,list [],3#u32,0#u8,true⟩

/-- An object, and two members of an archive. The second was extracted first. -/
def GroupExtracted : Option (List Nat) :=
  match (group_files (list [file 0#u32 [],file 2147483651#u32 [group],file 2147483649#u32 [group]])).match with
  | .ok (some v) => some (v.val.map (·.val))
  | _ => none

end LoadRanksCases
