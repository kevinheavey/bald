import LayoutAssignFinish

/-! The start of a program for a few kinds of definitions. -/
open Aeneas Aeneas.Std Result
open bald_layout_assign_finish bald_layout_assign_finish.bald_resolve_types
namespace FinishEntryCases

-- Which foreign types there are depends on the rest of the workspace.
set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

set_option linter.unusedTactic false in
/-- Numbers that no case needs. -/
instance : Calls Unit := by
  constructor
  all_goals intros
  all_goals exact fail .panic

macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u32 | exact 0#u8 | exact LostCopy.None | exact Definition.WeakUndef | constructor!)

/-- The start that a global with the value 7 gives, if the last argument says how strongly its name is used. -/
def start (d : Definition) (strong : Std.U32) : Option (Option Nat) :=
  let g : Global (σ := Unit) := { (by blank : Global (σ := Unit)) with «def» := d, strong }
  match (entry.defined ⟨fun _ _ => ok (some 9#u64)⟩ g 7#u64 false ()).match with
  | .ok x => some (x.map (·.val))
  | _ => none

/-- A linker-defined name, weak names with and without the mark of the entry, and one from a shared library. -/
def EntryStart : List (Option (Option Nat)) :=
  [start .LinkerDefined 1#u32,start .WeakUndef 0#u32,start .WeakUndef 1#u32,start (.Dynamic 1#u32 0#u8 0#u64 false) 1#u32]

end FinishEntryCases
