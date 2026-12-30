import MachoSelectorDelta

/-! Three objects whose uses of selector stubs change, for which the assumptions of `MachoSelectorDelta.edits_exact` hold. -/
open Aeneas Aeneas.Std Result bald_macho_incr_next
open MachoSelectorDelta
namespace SelectorDeltaExample

/-- A run of the one address `a`. -/
def row (a : Std.U8) : Std.Array Std.U8 16#usize := Std.Array.make 16#usize
  [a,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
def old : Slice (Std.Array Std.U8 16#usize) := .from [row 5#u8] (by scalar_tac)
def new : bald_macho_incr_slots_state.selector_refs.SelectorRefs := ⟨.from (row 7#u8).val (by scalar_tac)⟩

def recorded : core.ops.function.Fn Unit Std.Usize bald_macho_incr_slots_state.selector_refs.Runs :=
  ⟨⟨⟨fun _ _ => fail .undef⟩,fun _ _ => fail .undef⟩,fun _ _ => ok old⟩
def selectors : core.ops.function.Fn Unit Std.Usize bald_macho_incr_slots_state.selector_refs.SelectorRefs :=
  ⟨⟨⟨fun _ _ => fail .undef⟩,fun _ _ => fail .undef⟩,fun _ _ => ok new⟩
/-- It keeps the edits. -/
def sink : core.ops.function.FnMut (List (Std.U64 × Std.I64)) (Std.U64 × Std.I64) Unit := ⟨⟨fun _ _ => ok ()⟩,fun l e => ok ((),l ++ [e])⟩

def objects : alloc.vec.Vec (Option Std.Usize) := ⟨.from [some 0#usize,none] (by scalar_tac)⟩

/-- Object 0 changes, a new one comes, and object 1 goes. All old ones use stub 5 and all new ones stub 7. **So stub 7 gains two uses, and stub 5 loses two.** -/
theorem changed : ∃ es, selector_edits (core.iter.traits.iterator.IteratorVecIntoIter (Option Std.Usize)) recorded selectors sink objects
      (.from [1#usize] (by scalar_tac)) () () [] = (do let _ ← play sink [] es; ok ()) ∧ net 7#u64 es = 2 ∧ net 5#u64 es = -2 := by
  obtain ⟨es,run,is⟩ := edits_exact (sink := sink) (core.iter.traits.iterator.IteratorVecIntoIter (Option Std.Usize)) recorded selectors objects () () rfl
    (.from [1#usize] (by scalar_tac)) objects.val (core.iter.traits.iterator.Iterator.Yields.ofVec objects) (by change 2 ≤ _; scalar_tac)
    (fun _ => old) (fun _ => new) (fun _ => rfl) (fun _ => rfl) (fun _ => by change 16 ≤ _; scalar_tac)
    (by
      intro _ x h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨by decide,by decide⟩)
    (by
      intro _ x h
      change x ∈ MachoSlotRuns.rows (row 7#u8).val at h
      rw [MachoSlotRuns.rows_one rfl] at h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨by decide,by decide⟩) []
  exact ⟨es,run,(is _).trans (by decide +kernel),(is _).trans (by decide +kernel)⟩

#print axioms changed
end SelectorDeltaExample
