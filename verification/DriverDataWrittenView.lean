import DriverDataWrittenImage

/-! Read back the sparse output through the reference loader. -/
namespace LinkReference.Equivalence.DriverGnuDomain.DataWritten
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DataSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

open SparseFile
numbered_file own 8544

evaluated viewed : ResultOf SystemLink.View := SystemLink.View.read file .x86 image.startup
noncomputable def viewOf : ResultOf SystemLink.View → SystemLink.View | .ok v => v | .error _ => {machine := .x86,kind := 0,start := 0,segments := [],access := [],physical := [],tags := [],interp := none,entries := [],sites := {},versions := [],optional := [],own := []}
evaluated view : SystemLink.View := viewOf viewed
theorem views : SystemLink.View.read file .x86 image.startup = .ok view := by rw [viewed_is,← view_is]; rfl
noncomputable def opened : File := ⟨file,view,(SystemLink.View.read_sound views).1,view.spans file,rfl⟩
theorem opensFile : File.open file image.startup = .ok opened := by
  unfold File.open
  split
  · rename_i v h
    cases views.symm.trans h; rfl
  · rename_i e h; cases views.symm.trans h
noncomputable def direct_ : Std.HashSet Nat := .ofList (System.named inputs fate.link)
attribute [cbv_opaque] direct_
theorem program_is : program = ⟨fate.options,fate.link,atoms.toArray,direct_,[]⟩ := rfl
evaluated places : SystemLink.Meaning.Places := ofLayout image ⟨fate.options,fate.link,atoms.toArray,direct_,[]⟩ view file
-- The program with all unwind records of its files, of which there are none.
evaluated grownAtoms : Array SystemLink.Atom := (Selection.grown ⟨fate.options,fate.link,atoms.toArray,direct_,[]⟩ []).atoms
noncomputable def case : Case := ⟨⟨fate.options,fate.link,grownAtoms,direct_,[]⟩,places,opened⟩
theorem case_is : (⟨program.grown [],places,opened⟩ : Case) = case := by
  have a : (program.grown []).atoms = grownAtoms := grownAtoms_is
  have : program.grown [] = ⟨fate.options,fate.link,grownAtoms,direct_,[]⟩ := by rw [← a]; rfl
  rw [this]; rfl

theorem opens_own : File.open own image.startup = .ok opened := by
  rw [← file_is]; exact opensFile

#print axioms opens_own

end LinkReference.Equivalence.DriverGnuDomain.DataWritten
