import ReadTags

/-! The assumptions of `tags_right` can hold together: the small program of `DynamicTags`, and a command line without options. -/
open Aeneas Aeneas.Std
open DynamicTags ClaimedTags
open SystemLink.Stages (LoadedTables Wanted Rows foreign)
namespace TagsWitness

theorem nobody : names bare.dynamic.metadata = [] := by
  simp [names,bare,nothing]
theorem nowhere : places one none none bare = [] := by
  simp [places,hooks,relocations,pool,plt,perhaps,bare,nothing]

/-- The command line asks for nothing. -/
theorem told (read : Nat → Option (List Nat)) : Tells one none none bare default read where
  needed := by simp [bare,nothing]; rfl
  soname := rfl
  paths := rfl
  texts := fun _ _ mem => by cases mem
  only_ := by rw [nobody]; simp
  now := rfl
  symbolic := rfl
  origin := rfl
  flags1 := by decide
  pie := fun _ => rfl
  settings := by rw [nowhere]; decide
  relative_ := Nat.le_refl 0
  lone := rfl

/-- So the conditions hold for any file whose loader finds the entries. -/
theorem holds (t : LoadedTables) (found : Read one false none none bare t) (q : Rows) : ("known tags",true) ∈ (default : Wanted).parts q t :=
  tags_right found rfl q (told _) _ (by simp)

#print axioms told
#print axioms holds
end TagsWitness
