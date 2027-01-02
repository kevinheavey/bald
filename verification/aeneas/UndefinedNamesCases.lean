import ResolveBindUndefined

/-! Which of a few names are still without a definition, and what Bald binds them to. -/
open Aeneas Aeneas.Std Result bald_resolve_bind_undefined
namespace UndefinedNamesCases

/-- A short name is its text. Nothing else has a content. -/
instance kinds : Foreign Unit := ⟨Unit,Unit,Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

/-- A definition of this size. -/
def symbol (size : Std.U64) : bald_dso_definitions.DsoSym := ⟨0#u8,false,false,false,1#u8,false,1#u16,size,0#u64,none⟩

/-- A name is its text, and the libraries define each one with a size that is its length. Nothing else returns. -/
instance : Calls Unit := by
  constructor <;> intros <;>
    first
    | exact ok (some (0#usize,symbol (UScalar.cast .U64 (Slice.len ‹Slice Std.U8›))))
    | exact ok ‹Slice Std.U8›
    | exact ok ()
    | exact fail .panic

def list {α : Type} (xs : List α) (h : xs.length ≤ 100 := by decide) : Slice α := Slice.from xs (by scalar_tac)

/-- A name with this rank. The last flag marks a second spelling of another name. -/
def named (rank : Std.U8) (alias_ : Bool) : bald_resolve_types.Global (σ := Unit) :=
  ⟨list [],0#u32,.WeakUndef,rank,0#u8,0#u8,0#u8,.None,alias_,false,0#u8⟩

/-- Names that nothing defines, that a weak and a strong symbol define, and a second spelling. -/
def Pending : Option (List Nat) :=
  match (bind.pending (list [named 0#u8 false,named 1#u8 false,named 0#u8 true,named 3#u8 false])
      (list [3#u32,2#u32,1#u32,0#u32])).match with
  | .ok v => some (v.val.map (·.val))
  | _ => none

/-- A link without sections, scripts and libraries. -/
def alone : bind.Surroundings (σ := Unit) Unit where
  has_section _ _ := ok (false,())
  has_input_section _ _ := ok (false,())
  has_output_section _ _ := ok (false,())
  renamed _ _ := ok (false,())
  spelled _ _ := ok (none,())
  assigned _ _ := ok (false,())
  library_needs _ _ := ok (false,())
  provided _ _ _ := ok (none,())

/-- GNU ld's rules for a static x86-64 link. -/
def rules : bind.Rules where
  reserved := ⟨some .X86_64,false,true,false⟩
  header_start := true
  scripted := false
  shared := false
  magic := false
  dynamic := false
  pic := false
  relocatable := false
  no_undefined := false
  unresolved := .Default
  undef_action := .Fail
  symbols := ⟨none,none,false,false,false,false⟩
  phys_start_stop := false
  standard_symbols := true

/-- A strong reference to a name that nothing defines. -/
def wanted (text : List Std.U8) (h : text.length ≤ 100 := by decide) : bald_resolve_types.Global (σ := Unit) :=
  {named 0#u8 false with «name» := list text h, strong := 1#u32}

def code : bald_resolve_types.Definition → Nat
  | .WeakUndef => 0
  | .DeferredUndef => 1
  | .LinkerDefined => 2
  | _ => 3

/-- What becomes of _end, x and __tls_get_addr. -/
def Bindings : Option (List Nat) :=
  let globals := list [wanted [95#u8,101#u8,110#u8,100#u8],wanted [120#u8],
    wanted [95#u8,95#u8,116#u8,108#u8,115#u8,95#u8,103#u8,101#u8,116#u8,95#u8,97#u8,100#u8,100#u8,114#u8]]
  match (bind.bind_all alone rules () globals (list [0#usize,1#usize,2#usize])
      ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩).match with
  | .ok (gs,_,_) => some (gs.val.map fun g => code g.def)
  | _ => none

/-- The same, for an edit that binds only the first name. -/
def EachName := Bindings

/-- The same, for an edit that spells `_end` wrong. -/
def OwnName := Bindings

/-- Libraries that offer each name of the list, as something whose size is its place in the list. -/
def offered : bind.Surroundings (σ := Unit) Unit where
  __ := alone
  provided _ at_ _ := ok (some (.Dynamic bald_resolve_types.DynamicSource.UNRESOLVED 0#u8 (UScalar.cast .U64 at_) false),())

/-- The sizes that a visible, a hidden and another visible name get, or 9 without a definition. -/
def LinkedName : Option (List Nat) :=
  let globals := list [wanted [120#u8],{wanted [121#u8] with visibility := 2#u8},wanted [122#u8]]
  match (bind.bind_all offered rules () globals (list [0#usize,1#usize,2#usize])
      ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩).match with
  | .ok (gs,_,_) => some (gs.val.map fun g => match g.def with | .Dynamic _ _ size _ => size.val | _ => 9)
  | _ => none

/-- The same, for an edit that asks for a hidden name too. -/
def HiddenName := LinkedName

/-- A library. Only that there is one matters. -/
def library : bald_resolve_bind_undefined.bald_dynamic.SharedObject (σ := Unit) where
  dynsym_base := 0#usize
  rank := 0#u32
  grouped := false
  has_variant_cc := false
  has_tls_definitions := false
  has_ifunc_definitions := false
  has_version_definitions := false
  «name» := ""
  soname := alloc.vec.Vec.new _
  defs := ()
  strong_undefs := alloc.vec.Vec.new _
  extraction_resolved := ⟨[]⟩
  needed := alloc.vec.Vec.new _
  audit := alloc.vec.Vec.new _
  runpath := alloc.vec.Vec.new _
  refs := alloc.vec.Vec.new _
  as_needed := false
  common_checked := false
  indirect := false
  archive_mode := none
  copy_needed := false
  copied_dependency := false
  is_pie := false
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  sections := ⟨0#u8,false,list [],list [],list []⟩
  e_flags := 0#u32
  aarch64_features := 0#u32

/-- A link with that library and nothing else. -/
def input : Inputs (σ := Unit) where
  script_layout := none
  explicit_undefined := ⟨Unit,⟨⟨⟨fun _ _ => ok false⟩,fun _ _ => ok (false,())⟩,fun _ _ => ok false⟩,()⟩
  script_symbols := list []
  files := list []
  discarded := list []
  dsos := list [library]
  shared := false
  magic := false
  dynamic := true
  pic := false
  relocatable := false
  no_undefined := false
  unresolved := .Default
  undef_action := .Fail
  symbols := rules.symbols
  phys_start_stop := false
  standard_symbols := true

/-- The sizes of the definitions that a real link binds to names of one, two and three letters. -/
def LibraryPlace : Option (List Nat) :=
  let names := [list [120#u8],list [120#u8,121#u8],list [120#u8,121#u8,122#u8]]
  match (do
    let link ← around.Around.new default input (list names) (list [])
    bind.bind_all around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings rules link (list (names.map fun n => {named 0#u8 false with «name» := n, strong := 1#u32}))
      (list [0#usize,1#usize,2#usize]) ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩).match with
  | .ok (gs,_,_) => some (gs.val.map fun g => match g.def with | .Dynamic _ _ size _ => size.val | _ => 9)
  | _ => none

/-- The same, for an edit that looks up another name. -/
def LibraryName := LibraryPlace

/-- Whether LLD mode leaves the import of a weak definition weak although an object needs the name. -/
def ObjectNeeds : Option Bool :=
  let input := { input with symbols := { rules.symbols with ld_lld := true } }
  match (do
    let link ← around.Around.new default input (list []) (list [])
    around.Around.binds_weakly link { named 0#u8 false with strong := 3#u32 } { symbol 1#u64 with weak := true }).match with
  | .ok (weak,_) => some weak
  | _ => none

end UndefinedNamesCases
