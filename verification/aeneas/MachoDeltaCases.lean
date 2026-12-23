import MachoIncrNext

/-! One object whose only selector changes from 5 to 7. -/
open Aeneas Aeneas.Std Result bald_macho_incr_next
namespace MachoDeltaCases

/-- A run of the one address `a`. -/
def row (a : Std.U8) : Std.Array Std.U8 16#usize := Std.Array.make 16#usize
  [a,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]

def recorded : core.ops.function.Fn Unit Std.Usize bald_macho_incr_slots_state.selector_refs.Runs :=
  ⟨⟨⟨fun _ _ => fail .undef⟩,fun _ _ => fail .undef⟩,fun _ _ => ok (.from [row 5#u8] (by simp; scalar_tac))⟩

def selectors : core.ops.function.Fn Unit Std.Usize bald_macho_incr_slots_state.selector_refs.SelectorRefs :=
  ⟨⟨⟨fun _ _ => fail .undef⟩,fun _ _ => fail .undef⟩,fun _ _ => ok (.from (row 7#u8).val (by simp; scalar_tac))⟩

/-- It fails at the first edit. -/
def refuse : core.ops.function.FnMut Unit (Std.U64 × Std.I64) Unit := ⟨⟨fun _ _ => fail .undef⟩,fun _ _ => fail .undef⟩

/-- Whether there are no edits. -/
def SelectorMoved : Option Bool :=
  match (selector_edits (core.iter.traits.iterator.IteratorVecIntoIter (Option Std.Usize)) recorded selectors refuse
    (.from [some 0#usize] (by simp; scalar_tac)) (.from [] (by simp)) () () ()).match with
  | .ok _ => some true
  | _ => some false

end MachoDeltaCases
