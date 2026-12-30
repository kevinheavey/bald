import DriverGlobalsViewCases

/-! Observations of sets of names, next to those of the view of names. -/
open Aeneas Aeneas.Std Result bald_layout_types
open bald_layout_types.bald_input_types (GlobalId)
namespace GlobalSetsCases
export DriverGlobalsViewCases (GlobalsPrefix GlobalsCount)

/-- What the set says about these names. -/
def asked (made : Result GlobalSet) (names : List GlobalId) : Option (List Bool) := match made.match with
  | .ok s => some (names.map fun g => match (s.contains g).match with | .ok b => b | _ => false)
  | _ => none

/-- A list with 1 and 3. -/
def SetShort : Option (List Bool) := asked (GlobalSet.from_slice (.from [1#u32,3#u32] (by scalar_tac)) 100#usize) [1#u32,2#u32,3#u32]

/-- The names from 0 to 63, and 98. -/
def names : List GlobalId := (List.range 64).map (fun n => ⟨BitVec.ofNat 32 n⟩) ++ [98#u32]

/-- The last name of the first and of the last group, the name after the groups, and two that aren't in the list. -/
def SetGroup : Option (List Bool) := asked (GlobalSet.from_indices (.from names (by simp [names]; scalar_tac)) 100#usize) [0#u32,7#u32,63#u32,98#u32,64#u32,99#u32]
def SetTail := SetGroup
def SetTest := SetGroup
def SetFill := SetGroup
def SetRoom := SetGroup

end GlobalSetsCases
