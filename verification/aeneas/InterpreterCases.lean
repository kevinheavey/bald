import LayoutScriptPhdrMembers

/-! A loaded section of 8 bytes, then the same section without a place in memory. Both are what Bald made for the name of the loader. -/
open Aeneas Aeneas.Std Result bald_layout_script_phdr_members
namespace InterpreterCases
instance : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit

instance : Calls Unit where
  function0 := fun _ _ _ _ _ h => ok h
  function1 := fun _ x => ok x
  function2 x := ok x
  function3 _ _ := ok true
  function4 := fun _ _ _ _ => ok true
  function5 := fun _ _ _ _ _ _ _ _ => ok none
  function6 _ := ok true

def outsec (flags : Std.U64) : bald_layout_merge_types.OutputSection :=
  { «name» := .from [] (by scalar_tac), flags, sh_type := 1#u32, script_command := none, align := 1#u64, size := 8#u64, entsize := 0#u64, addr := 0#u64
    lma := default, offset := default, rank := 0#u16, mbind_node := 0#u16, inputs := default, script_name_primary := false, backend_metadata := default
    script_input_policy := default }

def InterpreterChosen : List (Option Nat) := [2#u64,0#u64].map fun flags =>
  match (interpreter_section (σ := Unit) (.from [outsec flags] (by scalar_tac)) [] (.from [] (by scalar_tac)) (some 0#u32)).match with
  | .ok found => found.map (·.val)
  | _ => none

end InterpreterCases
