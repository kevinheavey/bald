import DefinedVersions
import SymbolVersions

/-! An example for the theorem about `build_requirements`: a library that gives `x` the version `V1`, and two dynamic symbols. The first is the library's `x`,
and the second belongs to the file. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open PartialLoop (Gives)
open SymbolVersions (Finds required symbolsOf)
open ProvidedVersions (Provided)
namespace SymbolVersionsWitness

inductive World : Type
instance kinds : Foreign World := by constructor <;> exact Unit

macro "blank" : tactic => `(tactic| repeat' first
  | exact (none : Option _) | exact false | exact (0#u8) | exact (0#u16) | exact (0#u32) | exact (0#u64) | exact (0#usize) | exact () | exact ""
  | exact (Slice.from [] (by simp)) | exact (alloc.vec.Vec.from [] (by simp)) | exact (⟨[]⟩ : std.collections.hash.set.HashSet _)
  | exact (⟨[]⟩ : std.collections.hash.map.HashMap _ _) | constructor!)

def bytes (l : List Std.U8) (h : l.length ≤ 4) : Slice Std.U8 := .from l (by scalar_tac)
def version : Slice Std.U8 := bytes [86#u8,49#u8] (by simp)
def anySymbol : bald_dso_definitions.DsoSym := by blank
def symbol : bald_dso_definitions.DsoSym := { anySymbol with version := some version }

/-- Every symbol is called `x`, and the library defines it. -/
instance answers : Calls World where
  function0 _ _ _ _ _ _ m _ := ok (none,m)
  function1 _ _ := ok (some symbol)
  function2 _ := ok (bytes [120#u8] (by simp))
  function3 := ok
  function4 _ := ok none
  function5 _ _ _ := ok (.from [] (by simp))
  function6 _ := ok (.from [] (by simp))

def anyLibrary : bald_dynamic.SharedObject (σ := World) := by blank
def library : bald_dynamic.SharedObject (σ := World) := { anyLibrary with soname := ⟨bytes [99#u8] (by simp)⟩ }
def libraries : Slice (bald_dynamic.SharedObject (σ := World)) := .from [library] (by simp; scalar_tac)
def anyGlobal : bald_resolve_types.Global (σ := World) := by blank
def imported : bald_resolve_types.Global (σ := World) := { anyGlobal with «def» := .Dynamic 1#u32 0#u8 0#u64 false }
def exported : bald_resolve_types.Global (σ := World) := { anyGlobal with «def» := .LinkerDefined }
def anyResolution : bald_resolve_types.Resolution (σ := World) := by blank
def resolution : bald_resolve_types.Resolution (σ := World) := { anyResolution with globals := .from [imported,exported] (by simp; scalar_tac) }
def table : alloc.vec.Vec Std.U8 := .from [0#u8] (by simp; scalar_tac)
def anyInputs : versions.RequirementInputs := by blank
def inputs : versions.RequirementInputs := { anyInputs with dynsyms := .from [0#u32,1#u32] (by simp; scalar_tac) }

/-- The numbers, then for each library the place of its name and the numbers and places of its versions, and the strings. -/
def observed : Option (List Nat × List (Nat × List (Nat × Nat)) × List Nat) :=
  match (versions.build_requirements .alone table libraries resolution ⟨[]⟩ inputs).match with
  | .ok (.Ok out,table) => some (out.symbols.val.map (·.val),
      out.needed.val.map fun need => (need.soname_off.val,need.auxes.val.map fun r => (r.index.val,r.«name».val)),table.val.map (·.val))
  | _ => none

#guard observed == some ([0,2,1],[(4,[(2,1)])],[0,86,49,0,99,0])

theorem given : Provided (symbolsOf libraries resolution ⟨[]⟩ inputs) 0#u32 0#u32 version :=
  ⟨⟨1#u32,rfl,rfl⟩,library,imported,_,symbol,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩

/-- The number of the first symbol leads to the version. -/
theorem leads (par : bald_par.Par) : Gives (versions.build_requirements par table libraries resolution ⟨[]⟩ inputs)
    fun r => ∀ out, r.1 = .Ok out → ∃ n, out.symbols.val[1]? = some n ∧ Finds r.2.val libraries.val out.needed.val n 0#u32 version := by
  refine Gives.imp (required par table libraries resolution ⟨[]⟩ inputs (by simp [inputs,anyInputs])) fun r good out eq => ?_
  obtain ⟨n,at_,-,finds,-⟩ := (good out eq).2.provided 0 _ _ _ rfl given
  exact ⟨n,at_,finds⟩

/-- Without a script, `x@@V1` for the first symbol and `x@` for the second: the numbers of the records, and those of the two symbols. -/
def definitions : Option (List Nat × List (Option Nat)) :=
  match (versions.build_definitions (σ := World) table none (toStr "l") (.from [] (by simp)) ⟨[(0#u32,(⟨version⟩,true)),(1#u32,(.from [] (by simp),false))]⟩ true).match with
  | .ok (.Ok out,_) => some (out.records.val.map (·.ndx.val),[0#u32,1#u32].map fun g => (MapLooks.look out.explicit_versions g).map (·.val))
  | _ => none

#guard definitions == some ([1,2],[some 2,some 32769])

#print axioms leads
end SymbolVersionsWitness
