import PeWeak

/-! The weak defaults of one name, one after another, and which one it keeps under each way to choose. -/
open Aeneas Aeneas.Std Result bald_pe_weak
namespace PeWeakCases

instance : Foreign Unit := by constructor <;> first | exact Unit | exact Option

def bytes (l : List Std.U8) (small : l.length ≤ 9 := by decide) : Slice Std.U8 := .from l (by scalar_tac)

/-- Symbol 0 is the number 0, symbol 1 is a function, and other files see both. Symbol 2 is a function of its own file. -/
def symbol (i : Std.Usize) : bald_coff_types.Symbol :=
  { name_raw := Array.make 8#usize [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8], «at» := 0#u32, value := 0#u32
    section_number := if i.val = 0 then bald_coff_types.IMAGE_SYM_ABSOLUTE else 1#i32, sym_type := 0#u16, storage_class := if i.val = 2 then 3#u8 else 2#u8, aux_count := 0#u8 }

/-- A table of names has the same for all of them. No name is an ARM64EC one, and a file defines `s` as something else than 0. Nothing else runs. -/
instance : Calls Unit := by
  constructor <;> first
    | (intro (_ : Unit) (i : Std.Usize); exact ok (symbol i))
    | (intro (_ : Slice Std.U8); exact ok none)
    | (intro V _ (m : Option V) (_ : Slice Std.U8); exact ok m)
    | (intro (_ : Bool) s (_ : Alias); exact ok s)
    | (intro (_ : Slice bald_coff.CoffObject); exact ok ⟨[bytes [115#u8]]⟩)
    | exact ok 2#u8
    | (intro (i : Std.Usize); exact ok (UScalar.cast .U32 i))
    | (intro (_ : Unit) (i : Std.Usize); exact ok (some (symbol i)))
    | (intro (_ : bald_coff.CoffObject (σ := Unit)) (_ : bald_coff_types.SymbolId); exact ok (some (1#u32,3#u32)))
    | (intro (_ : bald_coff.CoffObject (σ := Unit)) (s : bald_coff_types.Symbol); exact ok (.from [if s.section_number = 1#i32 then 49#u8 else 48#u8] (by simp; scalar_tac)))
    | (intros; exact fail .panic)

def object : bald_coff.CoffObject (σ := Unit) :=
  { «name» := "", origin := (), data := bytes [], header := ⟨0#u16,0#u32,0#u32,0#u32,0#u32,0#u16,0#u16⟩, sections := (), selected_comdats := alloc.vec.Vec.new _
    hotpatch_padding := 0#u32, lto_generated := false, lto_summary := none, symbols := (), ahead := (), symbol_records := bytes [], symbol_format := .Regular
    defined_external_count := 0#usize, string_table_off := 0#usize, long_section_names := (), notes := (), directive_kinds := (), name_ids := ⟨none⟩, markers := ⟨none⟩, non_gnu := ⟨none⟩ }

/-- The fallback of the name after these came, each a fallback with its symbol and the way to search. -/
def keeps (last msvc prefer : Bool) (l : List (Std.U8 × Std.U32 × Std.U32)) : Option (List Nat) :=
  let start : Selection :=
    { names := ⟨[]⟩, «local» := alloc.vec.Vec.new _, ordered := alloc.vec.Vec.new _, zero := ⟨[]⟩, anti := ⟨[]⟩, nonzero := none, last, msvc, gnu_ld := false
      auto_imports_loaded := false, imports := none, strong := none }
  let all := l.foldlM (fun s x => Selection.insert false s (.from [object] (by scalar_tac)) ⟨bytes [110#u8],.from [x.1] (by simp; scalar_tac),0#usize,x.2.1,x.2.2⟩ prefer) start
  match all.match with
  | .ok s => some (s.names.entries.flatMap fun e => e.2.val.map (·.val))
  | _ => none

/-- Whether the alias of the name `x` to `y` is left out where there is a code import `f`. LINK asks as `msvc`. -/
def left (msvc : Bool) (x y : List Std.U8) (search : Std.U32) (small : x.length ≤ 9 ∧ y.length ≤ 9 := by decide) : Option Bool :=
  let start : Selection := { names := ⟨[]⟩, «local» := alloc.vec.Vec.new _, ordered := alloc.vec.Vec.new _, zero := ⟨[]⟩, anti := ⟨[]⟩, nonzero := none, last := false, msvc
                             gnu_ld := false, auto_imports_loaded := false, imports := some ⟨[(.from [102#u8] (by simp; scalar_tac),false)]⟩, strong := none }
  match (Selection.insert_imported false start (.from [object] (by scalar_tac)) ⟨bytes x small.1,bytes y small.2,0#usize,1#u32,search⟩ false (some (.from [] (by simp)))).match with
  | .ok s => some s.names.entries.isEmpty
  | _ => none

/-- A name that an import record defines, and another one. -/
def DefaultImported := [left false [102#u8] [97#u8] 1#u32,left false [103#u8] [97#u8] 1#u32]
/-- `__imp_g` as an anti-dependency on `g`, which only LINK leaves out. -/
def DefaultSlot := [left true [95#u8,95#u8,105#u8,109#u8,112#u8,95#u8,103#u8] [103#u8] 4#u32,left false [95#u8,95#u8,105#u8,109#u8,112#u8,95#u8,103#u8] [103#u8] 4#u32]

/-- An alias has its own name and then its fallback's. -/
def DefaultRead : List Nat := match (Alias.at object 0#usize 0#usize).match with | .ok (.Ok (some a)) => (a.name.val ++ a.fallback.val).map (·.val) | _ => []
/-- An alias of `n` to the symbol 1. -/
def named (x : Std.U8) : Alias := ⟨bytes [110#u8],.from [x] (by simp; scalar_tac),0#usize,1#u32,1#u32⟩
/-- Of three aliases that are the same, the one with the number 1 stays. -/
def DefaultAgain := [0#usize,1#usize,2#usize].map fun i =>
  match (distinct.unless_repeated (some ⟨1#u32,bytes [97#u8],1#u32,true⟩ : Option distinct.First) i (named 97#u8)).match with | .ok o => o.isSome | _ => false
/-- The first number in the second chunk. -/
def DefaultChunk := match (distinct.firsts.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared2SliceAliasVecPairShared4SliceU8First.call
    (.from [object] (by scalar_tac)) (1#usize,.from [named 97#u8] (by scalar_tac))).match with | .ok v => v.val.map (fun x : Slice Std.U8 × distinct.First => x.2.at.val) | _ => []
/-- The number 0 and a function. -/
def DefaultPublic := [0#u32,1#u32].map fun t => (distinct.is_public (.from [object] (by scalar_tac)) { named 97#u8 with target := t }).match matches .ok true
/-- `n`, where there is a code import of it and where there is one of `f`. -/
def DefaultChoice := [110#u8,102#u8].map fun n =>
  (is_choice (.from [object] (by scalar_tac)) (named 97#u8) true ⟨[(.from [n] (by simp; scalar_tac),false)]⟩).match matches .ok true
/-- Two files' aliases of `n`, of which LINK takes the first. -/
def DefaultSingle : Option (List Nat) :=
  let start : Selection := { names := ⟨[]⟩, «local» := alloc.vec.Vec.new _, ordered := alloc.vec.Vec.new _, zero := ⟨[]⟩, anti := ⟨[]⟩, nonzero := none, last := false, msvc := true
                             gnu_ld := false, auto_imports_loaded := false, imports := some ⟨[]⟩, strong := none }
  match (Selection.insert_groups false start default (.from [object] (by scalar_tac)) (.from [.from [named 97#u8] (by scalar_tac),.from [named 98#u8] (by scalar_tac)] (by scalar_tac))
    false (.from [] (by simp))).match with
  | .ok s => some (s.names.entries.flatMap fun e => e.2.val.map (·.val))
  | _ => none

def none_ : Selection := { names := ⟨[]⟩, «local» := alloc.vec.Vec.new _, ordered := alloc.vec.Vec.new _, zero := ⟨[]⟩, anti := ⟨[]⟩, nonzero := none, last := false, msvc := true
                           gnu_ld := false, auto_imports_loaded := false, imports := none, strong := none }
/-- An alias to a function of its own file goes into the list of those, and one to a public function doesn't. -/
def DefaultOwn := [2#u32,1#u32].map fun t =>
  match (Selection.insert false none_ (.from [object] (by scalar_tac)) { named 97#u8 with target := t } false).match with | .ok s => s.local.val.length | _ => 9
/-- `n` stands for `m`, which is an anti-dependency. Without a definition of `m`, that is nothing. -/
def DefaultStop : List (List Nat) := [true,false].map fun defined =>
  match (Selection.stop_anti_chains_and_report (T1 := Unit) (T2 := Unit) ⟨⟨⟨fun _ _ => ok defined⟩,fun _ _ => ok (defined,())⟩,fun _ _ => ok defined⟩ ⟨⟨fun _ _ => ok ()⟩,fun _ _ => ok ((),())⟩
    { none_ with names := ⟨[(bytes [110#u8],bytes [109#u8])]⟩, anti := ⟨[(bytes [109#u8],named 97#u8,0#usize,0#usize)]⟩ } (alloc.vec.Vec.new _) () ()).match with
  | .ok (s,_) => s.names.entries.flatMap fun e => e.2.val.map (·.val) | _ => []

/-- `lld-link` takes the last one. -/
def DefaultLast := keeps true false false [(97#u8,1#u32,1#u32),(98#u8,1#u32,1#u32)]
/-- LINK only takes an alias (3) in the place of an anti-dependency (4). -/
def DefaultSearch := keeps false true false [(97#u8,1#u32,4#u32),(98#u8,1#u32,1#u32),(99#u8,1#u32,3#u32)]
/-- MinGW's `ld.lld` prefers anything to the number 0, but not one 0 to another. -/
def DefaultZero := keeps false false true [(97#u8,0#u32,1#u32),(98#u8,0#u32,1#u32)]
/-- A 0 stays if a file defines its name as something else. -/
def DefaultStrong := keeps false false true [(115#u8,0#u32,1#u32),(98#u8,1#u32,1#u32)]
/-- An anti-dependency gives way to any other. -/
def DefaultFirst := keeps true false false [(97#u8,1#u32,4#u32),(98#u8,1#u32,1#u32)]
end PeWeakCases
