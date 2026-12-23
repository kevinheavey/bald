import GcUnwind

/-! One record says that section 1 keeps section 2, and another that 3 keeps 4. -/
open Aeneas Aeneas.Std Result
open bald_gc_unwind
open bald_input_types (InputSectionId)
namespace UnwindPassCases

private def marks : Marks (List Nat) where
  live := fun m a => ok (m.contains a.section.val)
  mark := fun m _ b => ok (!m.contains b.section.val,if m.contains b.section.val then m else m ++ [b.section.val])
  expand := fun m _ found => ok (m,found)

private def group : ArmedFdeGroup :=
  ⟨.from [⟨⟨0#u32,1#u32⟩,0#u32,1#u32⟩,⟨⟨0#u32,3#u32⟩,1#u32,1#u32⟩] (by simp; scalar_tac),
    .from [⟨0#u32,2#u32⟩,⟨0#u32,4#u32⟩] (by simp; scalar_tac)⟩

/-- Whether a pass reports a change, and the live sections after it. -/
def pass (live : List Nat) : Option (Bool × List Nat) :=
  match (expand_live_dependents marks group live).match with
  | .ok ((_,changed),m) => some (changed,m)
  | _ => none

def RES7 := pass [1]
def RES7.dead := pass [3]

end UnwindPassCases
