import SystemExampleView

/-! The places of the sections, and the case that the conditions are about. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
open SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
noncomputable def direct_ : Std.HashSet Nat := .ofList (System.named inputs fate.link)
attribute [cbv_opaque] direct_
theorem program_is : program = ⟨fate.options,fate.link,atoms.toArray,direct_,[]⟩ := rfl
evaluated places : Places := ofLayout image ⟨fate.options,fate.link,atoms.toArray,direct_,[]⟩ view file
-- The program with all unwind records of its files, of which there are none.
evaluated grownAtoms : Array SystemLink.Atom := (Selection.grown ⟨fate.options,fate.link,atoms.toArray,direct_,[]⟩ []).atoms
noncomputable def case : Case := ⟨⟨fate.options,fate.link,grownAtoms,direct_,[]⟩,places,opened⟩
theorem case_is : (⟨program.grown [],places,opened⟩ : Case) = case := by
  have a : (program.grown []).atoms = grownAtoms := grownAtoms_is
  have : program.grown [] = ⟨fate.options,fate.link,grownAtoms,direct_,[]⟩ := by rw [← a]; rfl
  rw [this]; rfl
end SystemExample
