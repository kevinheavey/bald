import WantedNames
import WantedNamesCases

/-! Two events of a small link: a file asks for `a`, which the kept library does not have, and a file has a common `b`, for which it has data. -/
open Aeneas Aeneas.Std Result
open WantedNamesCases
namespace bald_layout_dyn_select
open bald_layout_dyn_demand

private theorem listed : Listed start := by
  intro l _ n _ asked; cases asked

private theorem room : ∀ l, start.default_versions = some l → l.val.length < Std.Usize.max := by
  rintro _ ⟨⟩; simp [alloc.vec.Vec.new]; scalar_tac

/-- The demand for `a` stays, and the one for the common `b` goes with the library's data. -/
theorem Example.applies :
    (∃ s, selection.apply_regular_event (.Demand a true) libraries start none = ok s ∧ Listed s ∧
      (known s a).asks = some ⟨false,true,true,false,false⟩ ∧ (known s b).asks = none) ∧
    ∃ s, selection.apply_regular_event (.CommonDefinition b) libraries start none = ok s ∧ Listed s ∧
      (known s b).defined = true ∧ (known s b).asks = none ∧ (known s a).defined = false := by
  have other : a ≠ b := fun h => absurd (congrArg (·.val) h) (by decide)
  have replaces : ∀ id ∈ start.used_dsos.keys, Replaces libraries b id true := by
    intro id there
    rw [List.mem_singleton.mp there]
    exact ⟨library,some data,rfl,rfl,rfl⟩
  constructor
  · obtain ⟨m,t,q,v,run,known_,keeps⟩ := applied (.Demand a true) libraries start none false (fun _ => false) (fun _ => by rfl) room
    refine ⟨_,run,keeps listed,?_,?_⟩
    · rw [known_,ite_eq_left (show a = about (.Demand a true) from rfl)]; simp [Known.after,known,about,start,MapLooks.look,Demand.nothing]
    · rw [known_,ite_eq_right (show b ≠ about (.Demand a true) from Ne.symm other)]; simp [known,start,MapLooks.look]
  · obtain ⟨m,t,q,v,run,known_,keeps⟩ := applied (.CommonDefinition b) libraries start none false (fun _ => true) (fun _ => replaces) room
    have after_ := known_ b
    rw [ite_eq_left (show b = about (.CommonDefinition b) from rfl)] at after_
    refine ⟨_,run,keeps listed,?_,?_,?_⟩
    · rw [after_]; simp [Known.after,known,about,start]
    · rw [after_]; simp [Known.after,known,about,start]
    · rw [known_,ite_eq_right (show a ≠ about (.CommonDefinition b) from other)]; simp [known,start]

#print axioms Example.applies

end bald_layout_dyn_select
