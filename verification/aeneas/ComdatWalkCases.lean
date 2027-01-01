import ResolveComdat

/-! Two files with a group of one signature, and a file that loses two groups. -/
open Aeneas Aeneas.Std Result bald_resolve_comdat
open bald_input_types (ObjectFile ComdatGroup)
namespace ComdatWalkCases

instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit

def list {α : Type} (xs : List α) (h : xs.length ≤ 100 := by decide) : Slice α := Slice.from xs (by scalar_tac)

/-- A file with one COMDAT group in shard 0 and one ordinary group with the same signature. -/
def file : ObjectFile (σ := Unit) where
  «name» := toStr ""
  cache_record := none
  data := list []
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ⟨0#u32,0#u32,0#u32⟩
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
  comdat_groups := list [⟨7#u64,list [1#u32],3#u32,0#u8,false⟩,⟨7#u64,list [2#u32],3#u32,0#u8,true⟩]
  comdat_order := list [0#u32,1#u32]
  comdat_offsets := Array.make 17#usize [0#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32,2#u32]
  comdat_bytes := list [5#u32,6#u32]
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

/-- File, group and bytes of each loser when the second of three files is visited first. -/
def LaterCopies : Option (List (Nat × Nat × Nat)) :=
  match (walk_shard (list [file,file,file]) (list [1#usize,0#usize,2#usize]) 0#usize [] () (alloc.vec.Vec.new _)).match with
  | .ok (_,_,lost) => some (lost.val.map fun l =>
      (let f : Std.U32 := l.file; f.val,let g : Std.U32 := l.group; g.val,l.bytes.val))
  | _ => none

/-- The mask of file 1 and its bytes. It lost a group in each of two shards. -/
def LostMembers : Option (Option (Option (List Bool) × Option Nat)) :=
  let groups : Slice (ComdatGroup) := list [⟨7#u64,list [1#u32,3#u32],3#u32,0#u8,true⟩,⟨8#u64,list [2#u32],3#u32,1#u8,true⟩]
  match (file_mask (list [⟨list [⟨0#u32,1#u32,0#u32⟩,⟨1#u32,5#u32,0#u32⟩]⟩,⟨list [⟨1#u32,7#u32,1#u32⟩]⟩]) 1#u32 groups 5#usize (list [0#usize,0#usize]) true).match with
  | .ok (out,_) => some (out.map fun (mask,bytes) => (mask.map (·.val),bytes.map (·.val)))
  | _ => none

/-- Continue with file 1 after consuming file 0, including an untouched shard. -/
def LostAdvance : Option (Nat × List Nat) := do
  let groups : Slice ComdatGroup := list [⟨7#u64,list [1#u32,3#u32],3#u32,0#u8,true⟩,⟨8#u64,list [2#u32],3#u32,1#u8,true⟩]
  let rows : Slice (alloc.vec.Vec LostGroup) :=
    list [⟨list [⟨0#u32,1#u32,0#u32⟩,⟨1#u32,5#u32,0#u32⟩]⟩,⟨list [⟨1#u32,7#u32,1#u32⟩]⟩]
  let .ok (some _,pos) := (file_mask rows 0#u32 groups 5#usize (list [1#usize,1#usize]) true).match | none
  let .ok (some (_,some bytes),final) := (file_mask rows 1#u32 groups 5#usize pos false).match | none
  some (bytes.val,final.val.map (·.val))

/-- Section 1 follows section 2, which follows section 3, which is lost. They have 5, 6 and 7 bytes. -/
def LostFollowers : Option (List Bool × Option Nat) :=
  let header (size : Std.U64) (flags : Std.U64) (link : Std.U32) : bald_elf_abi.Shdr := ⟨0#u32,1#u32,flags,0#u64,0#u64,size,link,0#u32,1#u64,0#u64⟩
  match (drop_followers (list [1#u32,2#u32]) (list [header 0#u64 0#u64 0#u32,header 5#u64 130#u64 2#u32,header 6#u64 130#u64 3#u32,header 7#u64 2#u64 0#u32])
      (list [0#u8,2#u8,2#u8,2#u8]) (list [false,false,false,true]) (some 7#u64)).match with
  | .ok (mask,dropped) => some (mask.val,dropped.map (·.val))
  | _ => none

/-- The same, for an edit that starts from the owners that stay. -/
def WaitingOwners := LostFollowers

end ComdatWalkCases
