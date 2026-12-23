import MachoDylibPlan

/-! Three libraries, of which one goes. -/
open Aeneas Aeneas.Std Result
open bald_macho_dylib_plan
namespace MachoDylibCases

def flags (l : List Bool) (h : l.length ≤ 3 := by simp) : Slice Bool := .from l (by scalar_tac)

/-- Whether an unused library that the link re-exports goes. -/
def DylibReexport : Option Bool :=
  match (drops true ⟨false,false,true,false,false,false,none⟩).match with
  | .ok r => some r
  | _ => none

def DylibSwap : Option (List Nat) :=
  match (keep ⟨.from [1#u8,2#u8,3#u8] (by simp; scalar_tac)⟩ (flags [true,false,false])).match with
  | .ok r => some (r.val.map (·.val))
  | _ => none

def DylibPlaces : Option (List (Option Nat)) :=
  match (renumber (flags [false,true,false])).match with
  | .ok r => some (r.val.map (·.map (·.val)))
  | _ => none

end MachoDylibCases
