import UndefinedCollect

/-! Three globals: one that is defined, one with a strong reference and one with a weak reference. -/
open Aeneas Aeneas.Std Result bald_undefined_collect.candidates bald_undefined_collect
namespace UndefinedCandidatesCases

instance : Foreign Unit := by constructor <;> exact Unit

/-- A file whose only section has these relocations, and nothing that is discarded. -/
instance : Calls Unit where
  function0 _ _ := ok none
  function1 _ _ _ _ _ := ok (alloc.vec.Vec.new _)
  function2 _ _ _ _ _ := ok (alloc.vec.Vec.new _)
  function3 _ _ := ok false
  function4 _ _ _ _ _ := ok none
  function5 _ _ _ _ _ _ _ _ := ok false
  function6 r := ok (UScalar.cast .U32 r.r_info)
  function7 _ := ok 1#u32
  function8 := ok 40#u16
  function9 := ok 2#u64
  function10 := ok 0x80000000#u64
  function11 _ := ok (Slice.new Std.U8)
  function12 _ _ := ok ()
  function13 _ _ := ok (Slice.new Std.U8)
  function14 _ _ := ok (.Ok (Slice.new Std.U8))
  function15 _ _ := ok (.Ok (.Full (Slice.from [⟨16#u64,1#u64,0#i64⟩,⟨24#u64,2#u64,0#i64⟩] (by scalar_tac))))
  function16 _ _ _ _ := ok .Dropped
  function17 _ := ok false
  function18 _ _ _ _ := ok false
  function19
    | .Full it => do let (r,it) ← core.slice.iter.IteratorSliceIter.next it; ok (r,.Full it)
    | it => ok (none,it)
  function20
    | .Full s => ok (.Full ⟨s,0⟩)
    | .Compact s => ok (.Compact ⟨s,0⟩)

def global (rank : Std.U8) (strong : Std.U32) : bald_resolve_types.Global (σ := Unit) :=
  ⟨(),strong,.WeakUndef,rank,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

/-- The numbers of the candidates, for a static executable. -/
def StrongOnly : Option (List Nat) :=
  match (undefined_candidates (σ := Unit) (Slice.from [global 3#u8 1#u32,global 0#u8 1#u32,global 0#u8 0#u32] (by scalar_tac))
      (Slice.from [0#u32,1#u32,2#u32] (by scalar_tac),3#usize) (Slice.new _) ⟨false,false,false,false⟩).match with
  | .ok cs => some (cs.val.map fun c => (show Std.U32 from c.1).val)
  | _ => none

def object : bald_input_types.ObjectFile (σ := Unit) where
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
  sections := Slice.from [⟨0#u32,1#u32,6#u64,0#u64,0#u64,32#u64,0#u32,0#u32,16#u64,0#u64⟩] (by scalar_tac)
  shstrtab := Slice.new _
  symbols := Slice.new _
  strtab := Slice.new _
  shndx_ext := Slice.new _
  first_global := 1#usize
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

/-- Symbol 1 has global 0, symbol 2 has global 1, and only the second one is a candidate. The numbers of the global, of the
section and the offset of each use. -/
def FoundUses : Option (List (Nat × Nat × Nat)) :=
  match (file_references (σ := Unit) ⟨Slice.new _,Slice.from [Slice.from [0#u32,1#u32] (by scalar_tac)] (by scalar_tac),Slice.new _,Slice.new _,
      Slice.from [false,true] (by scalar_tac),none,false,false,.Keep⟩ (false,none) 0#usize object).match with
  | .ok (live,_) => some (live.val.map fun u => ((show Std.U32 from u.1).val,u.2.1.val,u.2.2.val))
  | _ => none

/-- The second file uses global 7 twice and global 5 once, and the first uses global 5. The result has the first file of
global 7, the number of its uses and the file of each. -/
def JoinedUses : Option (Option Nat × Nat × List Nat) :=
  let file (xs : List (Std.U32 × Std.Usize × Std.U64)) (few : xs.length ≤ 100 := by decide) :
      alloc.vec.Vec (Std.U32 × Std.Usize × Std.U64) × alloc.vec.Vec Std.U32 := (alloc.vec.Vec.from xs (by scalar_tac),alloc.vec.Vec.new _)
  match (join (alloc.vec.Vec.from [file [(5#u32,1#usize,8#u64)],file [(7#u32,2#usize,0#u64),(5#u32,2#usize,4#u64),(7#u32,3#usize,8#u64)]] (by scalar_tac)) true).match with
  | .ok (referenced,_,locations) =>
    let l := locations.entries.find? fun e => e.1 = (7#u32 : Std.U32)
    some ((referenced.entries.find? fun e => e.1 = (7#u32 : Std.U32)).map (·.2.val),(l.map (·.2.count.val)).getD 0,(l.map fun e => e.2.sites.val.map (·.1.val)).getD [])
  | _ => none

end UndefinedCandidatesCases
