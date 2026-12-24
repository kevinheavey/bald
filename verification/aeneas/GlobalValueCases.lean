import LayoutAssignValues

/-! Values of a few definitions in a context whose tables are all empty. -/
open Aeneas Aeneas.Std Result
open bald_layout_assign_values bald_layout_assign_values.bald_resolve_types
namespace GlobalValueCases

-- Which foreign types there are, and whether they have parameters, depends on the rest of the workspace.
set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

set_option linter.unusedTactic false in
/-- No table has an entry and no test holds. -/
instance : Calls Unit := by
  constructor
  all_goals intros
  all_goals first | exact ok false | exact ok none | exact ok () | exact ok (Slice.from [] (by simp)) | exact fail .panic

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact Array.repeat _ (0#u64) | exact Array.repeat _ none
  | exact bald_elf_types.Arch.X86_64 | exact id | constructor!)

def context : GlobalResolveContext (σ := Unit) := by
  blank

/-- What the call makes of an old value of 7. -/
def value (d : Definition) : Option Nat :=
  let g : Global (σ := Unit) := { (by blank : Global (σ := Unit)) with «def» := d }
  match (GlobalResolveContext.resolve_general context 0#usize (g,7#u64)).match with
  | .ok (.Ok _,_,v) => some v.val
  | _ => none

/-- COMMON and absolute definitions. -/
def GlobalKept : List (Option Nat) := [value (.Common 8#u64 8#u64),value (.Absolute 5#u64 0#u64 0#u8 false)]

/-- Weak undefined, deferred and discarded definitions. -/
def GlobalZero : List (Option Nat) := [value .WeakUndef,value .DeferredUndef,value (.DiscardedCommon 8#u64)]

/-- The section of a definition in unwind records, and in another output section. -/
def GlobalUnwind : List (Option Bool) :=
  [1#u32,5#u32].map fun out => match (unwind_section (some (4#u32,{ (by blank : bald_layout_placement.Placement) with
      out_sec := out }))).match with
    | .ok r => some r.isSome
    | _ => none

end GlobalValueCases
