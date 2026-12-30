import DynSteps
import LayoutWitness

/-! The assumptions of `DynSteps.makes` and `DynSteps.copy_rooms` hold together, for the small programs of `LayoutWitness`. Both start without sections. -/
open Aeneas Aeneas.Std Result
namespace DynStepsExample
open bald_layout_dyn bald_layout_dyn.bald_layout_dyn_got bald_layout_dyn.bald_layout_dyn_copies LayoutWitness LayoutWitness.Example
open DynSteps (secs bytes)
open LayoutSeats (text)

/-- A `.got` of 8 bytes is a step. -/
theorem example_words (r : bald_resolve_types.Resolution) : ∃ k out, configure_got_section nothing Example.got r (true,true) false = ok (some k,out) ∧
    SectionCourse.Step (secs nothing) (secs out) (fun _ => 0) [bytes (text ".got")] := by
  obtain ⟨k,out,dot,run,named,table⟩ := got_holds r
  exact ⟨k,out,run,DynSteps.makes (LayoutSeats.got named table (by simp)) names fun _ _ k s f => by simp [nothing] at f⟩

/-- So is a room of 8 bytes for the copy of a variable. -/
theorem example_copy : ∃ out, make_rooms (.from [slot] (by simp; scalar_tac)) (.from [] (by simp)) nothing false = ok out ∧
    SectionCourse.Step (secs nothing) (secs out.2.2) (fun _ => 0) [bytes (CopyPlaces.title false slot)] := by
  obtain ⟨a,out,run,-,ks,placed⟩ := rooms_hold
  exact ⟨out,run,DynSteps.copy_rooms placed (by simp [nothing]) (fun k _ lt => by simp [nothing] at lt) fun k _ s f => by simp [nothing] at f⟩

#print axioms example_words
#print axioms example_copy
end DynStepsExample
