import DsoSelectionPolicy

/-! Three required names, of which only the second is defined. Names are told apart by their length. -/
open Aeneas Aeneas.Std Result
open bald_dso_selection_policy
namespace RequiredNamesCases

private def text (n : Nat) : Str := .from (List.replicate (min n 3) 97#u8) (by simp; scalar_tac)

private def names : core.iter.traits.double_ended.DoubleEndedIterator (List Str) Str where
  iteratorInst := { next := fun xs => ok (xs.head?,xs.tail) }
  next_back := fun xs => ok (xs.getLast?,xs.dropLast)

private def test : core.ops.function.FnMut Unit Str Bool where
  FnOnceInst := { call_once := fun _ s => ok (s.val.length == 2) }
  call_mut := fun _ s => ok (s.val.length == 2,())

private def tell : core.ops.function.FnMut (List Nat) Str Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut := fun w s => ok ((),w ++ [s.val.length])

instance kinds : Foreign Unit := ⟨Unit,Slice Std.U8⟩

/-- A short name is its text, and a search takes the first library that it is given. -/
instance : Calls Unit where
  function0 into dsos _ := do
    let it ← into.into_iter dsos
    let (first,_) ← into.iteratorInst.next it
    ok (first.map fun x => (x.1,⟨0#u8,false,false,false,1#u8,false,1#u16,0#u64,0#u64,none⟩))
  function1 n := ok n

/-- Whether the link succeeds, and the lengths of the reported names. -/
def RequiredOrder : Option (Bool × List Nat) :=
  match (required.visit_missing names test tell [text 1,text 2,text 3] () false []).match with
  | .ok (accepted,w) => some (accepted,w)
  | _ => none

/-- A definition in a library that is not kept. -/
def RequiredProvider : Option Bool :=
  match (required.satisfied (T0 := Unit) ⟨fun _ _ => ok false⟩ (some (.Dynamic bald_resolve_types.DynamicSource.UNRESOLVED 0#u8 0#u64 false)) ()).match with
  | .ok b => some b
  | _ => none

/-- A library. Its content does not matter. -/
def library : bald_dynamic.SharedObject (σ := Unit) where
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
  sections := ⟨0#u8,false,.from [] (by simp),.from [] (by simp),.from [] (by simp)⟩
  e_flags := 0#u32
  aarch64_features := 0#u32

/-- Which of three libraries an import has afterwards, plus one, if it was bound to the one with this number and only the last two are left. -/
def after (source : Std.U32) : Option Nat :=
  let import_ : bald_resolve_types.Global (σ := Unit) :=
    ⟨Slice.from [] (by simp),0#u32,.Dynamic source 1#u8 0#u64 false,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩
  match (selected_metadata (.from [library,library,library] (by simp; scalar_tac)) import_ (.from [1#u32,2#u32] (by simp; scalar_tac)) false).match with
  | .ok (now,_,_) => some (show Std.U32 from now).val
  | _ => none

/-- The last library stays. -/
def KeptLibrary : Option Nat := after 3#u32

/-- The first one is gone. -/
def NextLibrary : Option Nat := after 1#u32

/-- The same if the libraries that are left are the second and then the first, and Bald has found that the search may skip `n` of them. -/
def loaded (source : Std.U32) (reordered : Bool) (n : Std.Usize) : Option Nat :=
  let import_ : bald_resolve_types.Global (σ := Unit) :=
    ⟨Slice.from [] (by simp),0#u32,.Dynamic source 1#u8 0#u64 false,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩
  match (settled_metadata (.from [library,library] (by simp; scalar_tac)) import_ (.from [1#u32,0#u32] (by simp; scalar_tac),reordered) n false).match with
  | .ok (now,_,_) => some (show Std.U32 from now).val
  | _ => none

/-- The import stays with its library, although that one is skipped. -/
def SkippedLibrary : Option Nat := loaded 2#u32 false 1#usize

/-- The import goes to the library that is loaded first. -/
def LoadedLibrary : Option Nat := loaded 1#u32 true 0#usize

end RequiredNamesCases
