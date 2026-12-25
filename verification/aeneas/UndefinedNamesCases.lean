import ResolveBindUndefined

/-! Which of a few names are still without a definition, and what Bald binds them to. -/
open Aeneas Aeneas.Std Result bald_resolve_bind_undefined
namespace UndefinedNamesCases

instance : Foreign Unit where
  type0 := Slice Std.U8
  function0 n := ok n
  function1 _ _ := fail .panic
  function2 _ := fail .panic
  function3 _ := fail .panic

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

end UndefinedNamesCases
