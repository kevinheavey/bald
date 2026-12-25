import ResolveWalk

/-! The files of one name, in two orders of a walk. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
open bald_input_types (ObjectFile)
namespace SymbolStepCases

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

def list {α : Type} (xs : List α) (h : xs.length ≤ 100 := by decide) : Slice α := Slice.from xs (by scalar_tac)

/-- A file whose first symbol is `sym`, in section 1. It is the member of an archive that was
loaded as number `turn`. -/
def file (turn : Std.U32) (sym : bald_elf_abi.Sym) : ObjectFile (σ := Unit) where
  «name» := toStr ""
  cache_record := none
  data := list []
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  e_flags := 0#u32
  origin := ⟨1#u32,1#u32,turn ||| 0x80000000#u32⟩
  name_flags := ()
  section_features := ()
  common_storage := none
  has_deplibs := false
  attributes_section := none
  sections := list [⟨0#u32,0#u32,0#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩,
    ⟨0#u32,1#u32,0x80000000#u64,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩]
  shstrtab := list []
  symbols := Slice.from [sym] (by scalar_tac)
  strtab := list []
  shndx_ext := list []
  first_global := 0#usize
  relas := ()
  lazy_relas := list []
  storage := ()
  alloc_rela_count := 0#usize
  comdat_groups := list []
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

def symbol (info : Std.U8) : bald_elf_abi.Sym := ⟨1#u32,info,0#u8,1#u16,0#u64,0#u64⟩

/-- Two weak definitions and two strong ones. Of each two, the member with the second one was loaded first. -/
def files : Slice (ObjectFile (σ := Unit)) := list [file 2#u32 (symbol 0x20#u8),file 1#u32 (symbol 0x20#u8),
  file 4#u32 (symbol 0x10#u8),file 3#u32 (symbol 0x10#u8)]

def fresh : bald_resolve_types.Global (σ := Unit) :=
  ⟨(),0#u32,.WeakUndef,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

/-- The rank of the name, the file that defines it and the number of collisions after a walk over some of the files. -/
def walk (excludes : Bool) (order : List Std.Usize) (many : Bool := false) : Option (Nat × Option Nat × Nat) :=
  let step (state : Option (bald_resolve_types.Global (σ := Unit) × Nat)) (at_ : Std.Usize) := do
    let (g,hits) ← state
    match (do
        let f ← Slice.index_usize files at_
        resolve_symbol files ⟨false,many⟩ (at_,f) 0#usize none excludes false g 0#u32 (list []) ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ : Result _).match with
    | .ok (hit,g,_,_) => some (g,hits + if hit.isSome then 1 else 0)
    | _ => none
  (order.foldl step (some (fresh,0))).map fun (g,hits) =>
    (g.rank.val,match g.def with | .Section s => some (let f : Std.U32 := s.file; f.val) | _ => none,hits)

/-- Of two weak definitions the one that was loaded first wins, in both orders of a walk. With --allow-multiple-definition so
does one of two strong definitions, which are reported otherwise. -/
def FirstLoaded := [walk false [0#usize,1#usize],walk false [1#usize,0#usize],
  walk false [2#usize,3#usize] true,walk false [3#usize,2#usize] true,walk false [3#usize,2#usize]]

/-- A strong definition wins, unless its section is excluded. -/
def OneStrong := [walk false [0#usize,2#usize,1#usize],walk true [0#usize,2#usize,1#usize]]

/-- A shard with one name, which every file has as its only symbol. -/
def table : Table (σ := Unit) (Option (bald_resolve_types.Global (σ := Unit))) where
  enter t _ := ok ((0#usize,1#usize),t)
  excludes _ _ := ok false
  number t _ _ := ok (⟨0#usize,0#u32,false⟩,t)
  global t _ _ _ := ok (t.getD fresh,some)

/-- The files with a second definition that was reported. -/
def reports : Report (σ := Unit) (List Nat) := ⟨fun r _ f _ _ => ok (r ++ [f.val])⟩

/-- The whole loop: the rank of the name, the file that defines it and the reports. The strong file comes twice. -/
def WholeShard : Option (Option (Nat × Option Nat) × List Nat) :=
  let files := list [file 2#u32 (symbol 0x20#u8),file 3#u32 (symbol 0x10#u8),file 1#u32 (symbol 0x20#u8),file 3#u32 (symbol 0x10#u8)]
  match (walk_shard table reports ⟨files,list [none,none,none,none],⟨false,false⟩⟩ none (list [])
      ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ []).match with
  | .ok (g,_,_,r) => some (g.map fun g => (g.rank.val,match g.def with | .Section s => some (let f : Std.U32 := s.file; f.val) | _ => none),r)
  | _ => none

end SymbolStepCases
