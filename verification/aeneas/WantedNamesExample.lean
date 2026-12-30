import WantedNames
import WantedNamesCases

/-! Events of a small link: a file asks for `a`, which no library has, and a file has a common `b`. The library with data for `b` replaces that,
but not if a library with a weak `b` was kept before it. -/
open Aeneas Aeneas.Std Result
open WantedNamesCases
namespace bald_layout_dyn_select
open bald_layout_dyn_demand

private theorem listed (kept) : Listed (start kept) := by
  intro l _ n _ asked; cases asked

private theorem room (kept) : ∀ l, (start kept).default_versions = some l → l.val.length < Std.Usize.max := by
  rintro _ ⟨⟩; simp [alloc.vec.Vec.new]; scalar_tac

/-- What the two libraries have for `b`. -/
private def has_b (id : bald_input_types.DsoId) : Option Bool := if id = 0#u32 then some true else some false

private theorem supplies {kept : alloc.vec.Vec bald_input_types.DsoId} (few : ∀ id ∈ kept.val, id = 0#u32 ∨ id = 1#u32) : ∀ id ∈ (start kept).kept.val, Supplies libraries b id (has_b id) := by
  intro id there
  rcases few id there with rfl | rfl
  · exact ⟨library false,some (data false),rfl,rfl,true,rfl,rfl⟩
  · exact ⟨library true,some (data true),rfl,rfl,false,rfl,rfl⟩

/-- The demand for `a` stays, the one for the common `b` goes with the first library's data, and stays if the first library only has a weak one. -/
theorem Example.applies :
    (∃ s, selection.apply_regular_event (.Demand a true) libraries (start one) none = ok s ∧ Listed s ∧
      (known s a).asks = some ⟨false,true,true,false,false⟩ ∧ (known s b).asks = none) ∧
    (∃ s, selection.apply_regular_event (.CommonDefinition b) libraries (start one) none = ok s ∧ Listed s ∧
      (known s b).replaced = true ∧ (known s b).asks = none ∧ (known s a).defined = false) ∧
    ∃ s, selection.apply_regular_event (.CommonDefinition b) libraries (start two) none = ok s ∧ Listed s ∧
      (known s b).replaced = false ∧ (known s b).asks = some ⟨false,false,false,false,true⟩ := by
  have other : a ≠ b := fun h => absurd (congrArg (·.val) h) (by decide)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨m,t,q,c,v,run,known_,keeps⟩ := applied (.Demand a true) libraries (start one) none false (fun _ => none) (fun _ => by rfl) (room _)
    refine ⟨_,run,keeps (listed _),?_,?_⟩
    · rw [known_,ite_eq_left (show a = about (.Demand a true) from rfl)]; simp [Known.after,known,about,start,MapLooks.look,Demand.nothing]
    · rw [known_,ite_eq_right (show b ≠ about (.Demand a true) from Ne.symm other)]; simp [known,start,MapLooks.look]
  · obtain ⟨m,t,q,c,v,run,known_,keeps⟩ := applied (.CommonDefinition b) libraries (start one) none false has_b (fun _ => supplies (by simp [one])) (room _)
    have after_ := known_ b
    rw [ite_eq_left (show b = about (.CommonDefinition b) from rfl)] at after_
    have : (start one).kept.val.findSome? has_b = some true := by simp [start,one,has_b]
    refine ⟨_,run,keeps (listed _),?_,?_,?_⟩
    · rw [after_,this]; simp [Known.after,known,about,start]
    · rw [after_,this]; simp [Known.after,known,about,start]
    · rw [known_,ite_eq_right (show a ≠ about (.CommonDefinition b) from other)]; simp [known,start]
  · obtain ⟨m,t,q,c,v,run,known_,keeps⟩ := applied (.CommonDefinition b) libraries (start two) none false has_b (fun _ => supplies (by simp [two])) (room _)
    have after_ := known_ b
    rw [ite_eq_left (show b = about (.CommonDefinition b) from rfl)] at after_
    have : (start two).kept.val.findSome? has_b = some false := by simp [start,two,has_b]
    refine ⟨_,run,keeps (listed _),?_,?_⟩
    · rw [after_,this]; simp [Known.after,known,about,start]
    · rw [after_,this]; simp [Known.after,known,about,start,MapLooks.look,Demand.nothing]

#print axioms Example.applies

end bald_layout_dyn_select
