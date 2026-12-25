import LayoutDynStrings

/-! Two names after a table of three bytes, two versions of one library, and three nodes of a version script. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
namespace LoaderNamesCases

private def table : alloc.vec.Vec Std.U8 := .from [0#u8,88#u8,0#u8] (by simp; scalar_tac)

/-- The offsets of the names, and the bytes of the table. -/
def LoaderOffsets : Option (List Nat × List Nat) :=
  match (base.append_each table (.from ["ab","c"] (by simp; scalar_tac))).match with
  | .ok (offsets,table) => some (offsets.val.map (·.val),table.val.map (·.val))
  | _ => none

private def lengths : core.iter.traits.collect.IntoIterator (List Std.Usize) Std.Usize (List Std.Usize) where
  iteratorInst := { next := fun xs => ok (xs.head?,xs.tail) }
  into_iter := fun xs => ok xs

/-- The size that is checked before anything is written. -/
def LoaderSize : Option (Option Nat) :=
  match (base.grown lengths 3#usize [2#usize,1#usize]).match with
  | .ok n => some (n.map (·.val))
  | _ => none

inductive World : Type
instance kinds : Foreign World := by constructor <;> exact Unit

private def text (l : List Std.U8) (h : l.length ≤ 4) : Slice Std.U8 := .from l (by scalar_tac)

private def library : bald_dynamic.SharedObject (σ := World) := by
  repeat' first
    | exact (none : Option _) | exact false | exact (0#u8) | exact (0#u16) | exact (0#u32) | exact (0#usize) | exact () | exact ""
    | exact (Slice.from [] (by simp)) | exact (alloc.vec.Vec.from [] (by simp)) | exact (⟨[]⟩ : std.collections.hash.set.HashSet _) | constructor!

private def versions : needs.Uses (σ := World) (Slice Std.U8) where
  lld := false
  provided := .from [] (by simp)
  dynsyms := .from [] (by simp)
  globals := .from [] (by simp)
  aliases := .from [some (0#u32,text [97#u8] (by simp)),none,some (0#u32,text [98#u8] (by simp))] (by simp; scalar_tac)
  features := .from [] (by simp)

/-- The numbers of the symbols, and those in the records of each library. -/
def NeededVersions : Option (List Nat × List (List Nat)) :=
  match (needs.assign Shared0SliceU8.Insts.Bald_layout_dyn_stringsNeedsName table (.from [library] (by simp; scalar_tac)) (.from [] (by simp)) 0#u16 versions).match with
  | .ok (.Ok (symbols,records),_) => some (symbols.val.map (·.val),records.val.map fun need => need.auxes.val.map (·.index.val))
  | _ => none

/-- The numbers of three nodes of a version script, the second without a name, and those of the records. -/
def NodeNumbers : Option (List Nat × List Nat) :=
  match (own.Own.define_nodes (T1 := List (Option (Slice Std.U8))) Shared0SliceU8.Insts.Bald_layout_dyn_stringsNeedsName
    { next := fun xs => ok (xs.head?,xs.tail) } ⟨.from [] (by simp),⟨[]⟩⟩ table [some (text [97#u8] (by simp)),none,some (text [98#u8] (by simp))] none).match with
  | .ok (.Ok numbers,own,_) => some (numbers.val.map (·.val),own.records.val.map (·.ndx.val))
  | _ => none

/-- What `.symver` gives `foo@`, `foo@@`, `foo@a` and `foo@@a`, if the version `a` has the number 2. -/
def ExplicitNumbers : Option (List (Option Nat)) :=
  let has : own.Own (Slice Std.U8) := ⟨.from [] (by simp),⟨[(text [97#u8] (by simp),2#u16)]⟩⟩
  [([],false),([],true),([97#u8],false),([97#u8],true)].mapM fun (name_,default) =>
    if h : name_.length ≤ 4 then match (own.Own.explicit Shared0SliceU8.Insts.Bald_layout_dyn_stringsNeedsName has (text name_ h) default).match with
      | .ok o => some (o.map (·.val))
      | _ => none
    else none

macro "blank" : tactic => `(tactic| repeat' first
  | exact (none : Option _) | exact false | exact (0#u8) | exact (0#u16) | exact (0#u32) | exact (0#u64) | exact (0#usize) | exact () | exact ""
  | exact (Slice.from [] (by simp)) | exact (alloc.vec.Vec.from [] (by simp)) | exact (⟨[]⟩ : std.collections.hash.set.HashSet _)
  | exact (⟨[]⟩ : std.collections.hash.map.HashMap _ _) | constructor!)

private def anySymbol : bald_dso_definitions.DsoSym := by blank
private def anyGlobal : bald_resolve_types.Global (σ := World) := by blank
private def anyResolution : bald_resolve_types.Resolution (σ := World) := by blank
private def anyInputs : versions.RequirementInputs := by blank

/-- A library gives every name the version `a`. -/
instance answers : Calls World where
  function0 _ _ := ok (some { anySymbol with version := some (text [97#u8] (by simp)) })
  function1 _ := ok (text [98#u8] (by simp))
  function2 := ok
  function3 _ _ := ok (.from [] (by simp))

/-- The numbers with a symbol of a library, first one that the link names and then one that only another library names. -/
def ProvidedNumbers : Option (List (List Nat)) :=
  [false,true].mapM fun indirect =>
    match (versions.build_requirements .alone table (.from [{ library with indirect := indirect }] (by simp; scalar_tac))
      { anyResolution with globals := .from [{ anyGlobal with «def» := .Dynamic 1#u32 0#u8 0#u64 false }] (by simp; scalar_tac) } ⟨[]⟩
      { anyInputs with dynsyms := .from [0#u32] (by simp; scalar_tac) }).match with
    | .ok (.Ok out,_) => some (out.symbols.val.map (·.val))
    | _ => none

end LoaderNamesCases
