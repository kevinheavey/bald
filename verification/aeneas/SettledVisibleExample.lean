import SettledVisible
import AssignedNamesCases
import RunForward

/-! An example for `settled_visible`: an object defines a protected name, and nothing defines another one, which the step for undefined names hides. The command has `-u` and GNU ld's bounds. -/
open Aeneas Aeneas.Std Result bald_resolve_assign AssignedNamesCases
namespace SettledVisibleExample

abbrev Name := bald_resolve_types.Global (σ := Unit)
/-- The names that nothing defines become hidden. -/
def hide (g : Name) : Name := if g.rank = 0#u8 then {g with visibility := 2#u8} else g
theorem room (gs : alloc.vec.Vec Name) : (gs.val.map hide).length ≤ Usize.max := by simp
def hides : order.Others (σ := Unit) Unit := {alone with bind := fun s sh gs v => ok (sh,.from (gs.val.map hide) (room gs),s,v)}

def nothing : Name := ⟨(),0#u32,.WeakUndef,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩
def first : Name := {nothing with «def» := .Absolute 5#u64 0#u64 0#u8 false, rank := 3#u8, visibility := 3#u8}
def names : alloc.vec.Vec Name := .from [first,nothing] (by simp; scalar_tac)
def plan : order.Plan := ⟨true,Slice.new _,Slice.from [alloc.vec.Vec.new Std.U8] (by scalar_tac)⟩

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem idle : Idle hides where
  target h := by rw [← same h]; exact ⟨rfl,rfl,rfl⟩
  numbers h := by rw [← same h]; exact ⟨rfl,rfl⟩
  forced h := by rw [← same h]; exact ⟨rfl,rfl⟩
  after h := by rw [← same h]; exact ⟨rfl,rfl⟩
  aliases h := by rw [← same h]; exact ⟨rfl,rfl⟩

theorem runs : ∃ r, order.settle hides () ⟨alloc.vec.Vec.new _,none⟩ names (alloc.vec.Vec.new _) () plan () = ok r ∧ (r.2.2.1.val[1]?).map (·.visibility) = some 2#u8 ∧
    (r.2.2.1.val[0]?).map (·.rank) = some 3#u8 := by
  refine ⟨?_,?_,?_⟩
  rotate_left
  · forward [order.settle, bald_resolve_types.NSHARDS, bald_resolve_names.NameIndex.find, bald_resolve_names.NameIndex.insert_new, Calls.function0, Calls.function1, Calls.function2, Calls.function3, Calls.function4, Calls.function5, Calls.function6, order.take_bounds, plan, hides, alone, names, first, nothing, hide, DATA_END, BSS_START, IMAGE_END, U32.rMax, Usize.rMax]
    exact rfl
  · exact ⟨rfl,rfl⟩

/-- **The protected name stays protected.** -/
theorem kept : ∃ r g, order.settle hides () ⟨alloc.vec.Vec.new _,none⟩ names (alloc.vec.Vec.new _) () plan () = ok r ∧ r.2.2.1.val[0]? = some g ∧ g.visibility = 3#u8 ∧
    (r.2.2.1.val[1]?).map (·.visibility) = some 2#u8 := by
  obtain ⟨r,ran,hidden,strong⟩ := runs
  obtain ⟨g,at_,rank⟩ := Option.map_eq_some_iff.mp strong
  refine ⟨r,g,ran,at_,settled_visible idle (fun {s sh gs v r} h i g at_ => ?_) ran (g := first) (by simp [names]) at_ (by rw [rank]; decide),hidden⟩
  rw [← same h]
  refine ⟨hide g,by simp [at_],by unfold hide; split <;> rfl,fun defined => by simp [hide,defined]⟩

#print axioms kept
end SettledVisibleExample
