import LayoutDynSelect

/-! Small links that show what Bald knows of a name after some events. A library is the list of the names that it defines, each with whether the definition is weak. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_select bald_layout_dyn_select.bald_layout_dyn_demand
namespace WantedNamesCases

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

instance shapes : Foreign Unit := ⟨List (Slice Std.U8 × Bool),Unit⟩

/-- A definition of data. -/
def data (weak : Bool) : bald_dso_definitions.DsoSym := ⟨0#u8,weak,false,false,1#u8,false,1#u16,4#u64,0#u64,none⟩

/-- What a library's list has for the name. -/
def lists (l : bald_dynamic.SharedObject (σ := Unit)) (n : Slice Std.U8) : Option bald_dso_definitions.DsoSym :=
  (l.defs.find? fun x => decide (x.1.val = n.val)).map fun x => data x.2

instance calls : ForeignCalls Unit where
  function0 l n := ok (lists l n)
  function1 _ d := ok !d.weak
  function2 s dsos n := ok (s.used_dsos.keys.any fun id => dsos.val[id.val]?.any fun l => (lists l n).isSome)

def a : Slice Std.U8 := .from [97#u8] (by simp; scalar_tac)
def b : Slice Std.U8 := .from [98#u8] (by simp; scalar_tac)
/-- The name `c@@V`. -/
def c : Slice Std.U8 := .from [99#u8,64#u8,64#u8,86#u8] (by simp; scalar_tac)

/-- A library that defines `b`. -/
def library (weak : Bool) : bald_dynamic.SharedObject (σ := Unit) where
  dynsym_base := 0#usize
  rank := 0#u32
  grouped := false
  has_variant_cc := false
  has_tls_definitions := false
  has_ifunc_definitions := false
  has_version_definitions := false
  «name» := "libb.so"
  soname := .new _
  defs := [(b,weak)]
  strong_undefs := .new _
  extraction_resolved := ⟨[]⟩
  needed := .new _
  audit := .new _
  runpath := .new _
  refs := .new _
  as_needed := true
  common_checked := false
  indirect := false
  archive_mode := none
  copy_needed := false
  copied_dependency := false
  is_pie := false
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  sections := ⟨0#u8,false,.new _,.new _,.new _⟩
  e_flags := 0#u32
  aarch64_features := 0#u32

def libraries : Slice (bald_dynamic.SharedObject (σ := Unit)) := .from [library false,library true] (by simp; scalar_tac)

/-- Bald has kept these libraries, and knows of no name yet. -/
def start (kept : alloc.vec.Vec bald_input_types.DsoId) : DemandState (σ := Unit) where
  dso_undefined_generation := 0#usize
  used_dsos := ⟨kept.val⟩
  kept
  direct_identities := none
  available_dsos := ⟨[]⟩
  unresolved := ⟨[]⟩
  strong_regular_defs := some ⟨[]⟩
  available_regular_defs := ⟨[]⟩
  replaced_commons := ⟨[]⟩
  common_providers := ⟨[]⟩
  archive_order := none
  provided := ()
  default_versions := some (.new _)

/-- The library with data for `b`. -/
def one : alloc.vec.Vec bald_input_types.DsoId := .from [0#u32] (by simp; scalar_tac)
/-- The library with a weak `b`, and then the one with data. -/
def two : alloc.vec.Vec bald_input_types.DsoId := .from [1#u32,0#u32] (by simp; scalar_tac)

/-- The state after some events. -/
def after (events : List RegularEvent) (kept := one) : Option (DemandState (σ := Unit)) :=
  events.foldlM (fun s e => value (selection.apply_regular_event e libraries s none)) (start kept)

/-- Whether anything still asks for the name. -/
def asked (n : Slice Std.U8) (events : List RegularEvent) (kept := one) : Option Bool :=
  (after events kept).map fun s => s.unresolved.entries.any fun e => decide (e.1.val = n.val)

/-- One of two demands wants to be reported. -/
def DeferredDemand : Option Bool := (after [.Demand a true,.Demand a false]).map fun s => s.unresolved.entries.any (·.2.regular_diagnostic)
def DemandAfterDefinition : Option Bool := asked a [.Definition a,.Demand a true]
def DemandForKept : Option Bool := asked b [.Demand b true]
def DefinitionAfterDemand : Option Bool := asked a [.Demand a true,.Definition a]
def CommonAfterWeak : Option Bool := asked a [.WeakDefinition a,.CommonDefinition a]
def CommonWithData : Option Bool := asked b [.CommonDefinition b]
def SecondWithData : Option Bool := asked b [.CommonDefinition b] two
def WeakThenCommon : Option Bool := asked b [.WeakDefinition b,.CommonDefinition b]
def CommonTwice : Option Bool := asked b [.CommonDefinition b,.CommonDefinition b]
def WeakAfterReplaced : Option Bool := asked b [.CommonDefinition b,.WeakDefinition b,.CommonDefinition b]
def ListedVersions : Option Nat := (after [.Demand c true]).bind fun s => s.default_versions.map (·.val.length)

end WantedNamesCases
