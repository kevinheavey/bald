import LayoutSymbolRange

/-! The ends of sections that exist and of ones that do not. -/
open Aeneas Aeneas.Std Result
open bald_layout_symbol_range
namespace NamedBoundsCases

-- Which foreign types there are, and whether they have parameters, depends on the rest of the workspace.
set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

/-- The table has its first section under every name, and an empty table has none. -/
instance : Calls Unit where
  function0 := by intros; exact fail .panic
  function1 := fun _ x => ok x
  function2 := by intros; exact fail .panic
  function3 := fun _ _ _ _ _ _ m _ => ok (m.head?.map Prod.snd)
  function4 := fun _ _ _ _ _ _ m _ => ok (!m.isEmpty)
  function5 := fun _ _ stop _ => ok stop

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact id | constructor!)

def letter : Slice Std.U8 := Slice.from [120#u8] (by scalar_tac)

/-- A section of 24 bytes at 4096, loaded from 512. -/
def ends (present : Bool) (gnu : Option (Std.U64 × Std.U64)) : Option (Nat × Nat) :=
  let output := { (by blank : bald_layout_merge_types.OutputSection (σ := Unit)) with addr := 4096#u64, size := 24#u64, lma := 512#u64 }
  match (array_bounds (σ := Unit) (Slice.from [output] (by scalar_tac)) (if present then [(letter,0#u32)] else []) letter 7#u64 gnu).match with
  | .ok r => some (r.1.val,r.2.val)
  | _ => none

/-- A section that exists, one that does not, and one in GNU mode. -/
def NamedEnds : List (Option (Nat × Nat)) := [ends true none,ends false none,ends false (some (9#u64,8#u64))]

end NamedBoundsCases
