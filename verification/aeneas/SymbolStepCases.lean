import ResolveWalk

/-! The files of one name, in two orders of a walk. -/
open Aeneas Aeneas.Std Result bald_resolve_walk
open bald_input_types (ObjectFile)
namespace SymbolStepCases

instance : Foreign Unit := by
  constructor
  case function0 => exact fun _ _ => ok false
  case function1 => exact fun _ => ok ()
  all_goals exact Unit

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
  local_frames := none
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

/-- The visibility after a hidden reference, a protected weak definition and an internal strong one, and after a hidden definition and a second,
internal one with --allow-multiple-definition, which GNU ld ignores and LLD does not. -/
def Strictest : List (Option Nat) :=
  let seen (lld many : Bool) (symbols : List bald_elf_abi.Sym) : Option Nat :=
    ((symbols.foldl (fun (state : Option (bald_resolve_types.Global (σ := Unit))) sym => do
      let g ← state
      match (resolve_symbol (list [file 1#u32 sym] (by simp)) ⟨lld,many⟩ (0#usize,file 1#u32 sym) 0#usize none false false g 0#u32 (list [])
          ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩).match with
      | .ok (_,g,_,_) => some g
      | _ => none) (some fresh)).map fun g => g.visibility.val)
  let two := [⟨1#u32,0x10#u8,2#u8,1#u16,0#u64,0#u64⟩,⟨1#u32,0x10#u8,1#u8,1#u16,0#u64,0#u64⟩]
  [seen false false [⟨1#u32,0x10#u8,2#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,0x20#u8,3#u8,1#u16,0#u64,0#u64⟩],
    seen false false [⟨1#u32,0x10#u8,2#u8,0#u16,0#u64,0#u64⟩,⟨1#u32,0x10#u8,1#u8,1#u16,0#u64,0#u64⟩],seen false true two,seen true true two]
def SecondIgnored := Strictest

/-- The strong definition wins over a weak one that comes first. -/
def StrongWins := OneStrong

/-- COMMON storage for two files gets the larger size and the larger alignment. -/
def CommonSizes : Option (Nat × Option (Nat × Nat)) :=
  let common (align size : Std.U64) := { symbol 0x11#u8 with st_shndx := 0xfff2#u16, st_value := align, st_size := size }
  let files := list [file 1#u32 (common 4#u64 24#u64),file 2#u32 (common 16#u64 8#u64)]
  let step (state : Option (bald_resolve_types.Global (σ := Unit))) (at_ : Std.Usize) := do
    let g ← state
    match (do
        let f ← Slice.index_usize files at_
        resolve_symbol files ⟨false,false⟩ (at_,f) 0#usize none false false g 0#u32 (list []) ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ : Result _).match with
    | .ok (_,g,_,_) => some g
    | _ => none
  ([0#usize,1#usize].foldl step (some fresh)).map fun g => (g.rank.val,match g.def with | .Common size align => some (size.val,align.val) | _ => none)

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

/-- A file with two global symbols, 4 and 5, whose name `hi` is in the string table. The first got the number 3. The second
has key 2 of the archive table, which is the second marked one. The shard's names start at the global number 10. -/
def here : region.Here := ⟨list [⟨4#u32,2#u32,(0x300000000#u64,id)⟩,⟨5#u32,0x80000002#u32,(0#u64,id)⟩],
  list [(0#u32,fun _ => 13#u32),(0x80000002#u32,fun _ => 11#u32)],4#usize⟩
def names : region.Names (σ := Unit) where
  files := list [{ file 1#u32 (symbol 0x10#u8) with symbols := list (List.replicate 6 (symbol 0x10#u8)), strtab := list [0#u8,104#u8,105#u8] }]
  per_file := list [(here.occurrences,Std.Array.make 17#usize ([0#u32,1#u32] ++ List.replicate 15 2#u32) (by simp),
    Std.Array.make 17#usize (1#u32 :: List.replicate 16 2#u32) (by simp))]
  wrapped := list []
  word_bases := list [10#u32]
  word_bits := list [3#u64]
  slots := list [(here.slots,here.first)]

def got {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none

/-- The symbol, number and spelling of both. -/
def ShardNumber := [0#usize,1#usize].map fun i => (got (names.number here 10#u32 i)).map fun o => (o.symbol.val,(show Std.U32 from o.id).val,o.wrapped)
def ShardSlot := ShardNumber
def ShardSpan := [0#usize,1#usize].map fun shard => (got (names.enter 0#usize shard ⟨Slice.new _,Slice.new _,0#usize⟩)).map fun r => (r.1.1.val,r.1.2.val)
def ShardName := (got (names.name 0#usize here 0#usize)).map (·.val.map (·.val))
def ShardExclude := got (names.excludes false 7#usize false)

/-- Two uses of a new name: the second one finds the value of the first. Then all values. -/
def FirstWrite : Option (Nat × Nat) := do
  let make : core.ops.function.FnOnce Std.U8 Unit Std.U8 := ⟨fun x _ => ok x⟩
  let (t,_) ← got (bald_resolve_shard_state.first_uses.FirstUses.new (list [none]))
  let (a,back,ready) ← got (bald_resolve_shard_state.first_uses.get make t.cells t.ready 0#u32 7#u8)
  let (b,_,_) ← got (bald_resolve_shard_state.first_uses.get make (back a) ready 0#u32 8#u8)
  some (a.val,b.val)
def FirstAll : Option (List Nat) := do
  let make : core.ops.function.FnOnce Std.U8 Unit Std.U8 := ⟨fun x _ => ok x⟩
  let (t,_) ← got (bald_resolve_shard_state.first_uses.FirstUses.new (list [none]))
  let (a,back,ready) ← got (bald_resolve_shard_state.first_uses.get make t.cells t.ready 0#u32 7#u8)
  let (all,_) ← got (bald_resolve_shard_state.first_uses.FirstUses.finish ⟨back a,ready⟩)
  some (all.val.map (·.val))

end SymbolStepCases
