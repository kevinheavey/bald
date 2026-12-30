import LayoutDynSelect

/-! Small links that show what Bald knows of a name after some events. A library is the list of the names that it defines. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_select bald_layout_dyn_select.bald_layout_dyn_demand
namespace WantedNamesCases

def value {α : Type} (r : Result α) : Option α := match r.match with | .ok a => some a | _ => none

instance shapes : Foreign Unit := ⟨List (Slice Std.U8),Unit⟩

/-- Whether a library's list has the name. -/
def lists (l : bald_dynamic.SharedObject (σ := Unit)) (n : Slice Std.U8) : Bool := l.defs.any fun x => decide (x.val = n.val)

/-- Each definition of a library is strong data. -/
def data : bald_dso_definitions.DsoSym := ⟨0#u8,false,false,false,1#u8,false,1#u16,4#u64,0#u64,none⟩

instance calls : ForeignCalls Unit where
  function0 l n := ok (if lists l n then some data else none)
  function1 _ d := ok !d.weak
  function2 s dsos n := ok (s.used_dsos.keys.any fun id => dsos.val[id.val]?.any fun l => lists l n)

def a : Slice Std.U8 := .from [97#u8] (by simp; scalar_tac)
def b : Slice Std.U8 := .from [98#u8] (by simp; scalar_tac)
/-- The name `c@@V`. -/
def c : Slice Std.U8 := .from [99#u8,64#u8,64#u8,86#u8] (by simp; scalar_tac)

/-- A library that defines `b`. -/
def library : bald_dynamic.SharedObject (σ := Unit) where
  dynsym_base := 0#usize
  rank := 0#u32
  grouped := false
  has_variant_cc := false
  has_tls_definitions := false
  has_ifunc_definitions := false
  has_version_definitions := false
  «name» := "libb.so"
  soname := .new _
  defs := [b]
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

def libraries : Slice (bald_dynamic.SharedObject (σ := Unit)) := .from [library] (by simp; scalar_tac)

/-- Bald has kept the library, and knows of no name yet. -/
def start : DemandState (σ := Unit) where
  dso_undefined_generation := 0#usize
  used_dsos := ⟨[0#u32]⟩
  kept := .from [0#u32] (by simp; scalar_tac)
  direct_identities := none
  available_dsos := ⟨[]⟩
  unresolved := ⟨[]⟩
  strong_regular_defs := some ⟨[]⟩
  available_regular_defs := ⟨[]⟩
  common_providers := ⟨[]⟩
  archive_order := none
  provided := ()
  default_versions := some (.new _)

/-- The state after some events. -/
def after (events : List RegularEvent) : Option (DemandState (σ := Unit)) :=
  events.foldlM (fun s e => value (selection.apply_regular_event e libraries s none)) start

/-- Whether anything still asks for the name. -/
def asked (n : Slice Std.U8) (events : List RegularEvent) : Option Bool :=
  (after events).map fun s => s.unresolved.entries.any fun e => decide (e.1.val = n.val)

/-- One of two demands wants to be reported. -/
def DeferredDemand : Option Bool := (after [.Demand a true,.Demand a false]).map fun s => s.unresolved.entries.any (·.2.regular_diagnostic)
def DemandAfterDefinition : Option Bool := asked a [.Definition a,.Demand a true]
def DemandForKept : Option Bool := asked b [.Demand b true]
def DefinitionAfterDemand : Option Bool := asked a [.Demand a true,.Definition a]
def CommonAfterWeak : Option Bool := asked a [.WeakDefinition a,.CommonDefinition a]
def CommonWithData : Option Bool := asked b [.CommonDefinition b]
def ListedVersions : Option Nat := (after [.Demand c true]).bind fun s => s.default_versions.map (·.val.length)

end WantedNamesCases
