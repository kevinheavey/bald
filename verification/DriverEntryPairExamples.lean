import DriverEntryPair
import DriverPositiveExampleView

/-! Exercise the original GNU pair and the pair with a live PC32 relocation.
Use the writer and reader directly, before the reference meaning audit. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open SystemLink.Meaning DriverEntryPair
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

both_examples
theorem selectedStart : Start case.program 0 0 1 1 0 := by
  refine ⟨by kernel_rfl,by decide_cbv,by kernel_rfl,by kernel_rfl,by kernel_rfl,?_,
    by kernel_rfl,by kernel_rfl⟩
  unfold DriverEntrySymbol.Strong
  decide +kernel

/-- The layout slot belongs to the same nonempty code contribution
as the selected definition. -/
theorem startAtom :
    0 < image.plan.atoms.size ∧
    (image.plan.atoms[0]!.file,image.plan.atoms[0]!.data.index) = (0,1) ∧
    image.plan.atoms[0]!.data.code = true ∧
    0 < image.plan.atoms[0]!.data.size := by
  decide +kernel

theorem startPlacement :
    image.layout.atoms[0]? = some 0x401000 ∧
    places.base[(0,1)]? = image.layout.atoms[0]? := by
  exact ⟨by kernel_rfl,by decide_cbv⟩

theorem startOpen : File.open own places.startup = .ok opened := by
  rw [← file_is,show places.startup = image.startup by decide_cbv]
  exact opensFile

/-- The written byte array itself supplies the field. The comparison
uses the placement of a.o's first section in the grown case. -/
theorem entryAgreement :
    image.write = .ok own ∧ File.open own places.startup = .ok opened ∧
    case.program.link.place 0 = .inside 0 1 0 ∧
    Relr.Elf.number own 24 8 = 0x401000 ∧ opened.view.start = 0x401000 ∧
    case.enters = true := by
  have start : opened.view.start = 0x401000 := by kernel_rfl
  have num := (DriverEntrySymbol.opened startOpen).2.symm.trans start
  have base := startPlacement.2.trans startPlacement.1
  exact ⟨writes,startOpen,selectedStart.place,num,start,
    (placed selectedStart startOpen base).mpr num⟩

/-- Keep the very same open file and change only the start section's base. -/
theorem shiftedStart :
    (Case.mk case.program {places with base := places.base.insert (0,1) 0x401001} opened).enters =
      false := by
  let w := {places with base := places.base.insert (0,1) 0x401001}
  have base : w.base[(0,1)]? = some 0x401001 := by simp [w]
  apply Bool.eq_false_iff.mpr
  intro yes
  have bad := (placed selectedStart (w := w) (b := own) startOpen base).mp yes
  rw [entryAgreement.2.2.2.1] at bad
  contradiction

#print axioms entryAgreement
#print axioms shiftedStart
end_examples

end LinkReference.Equivalence.DriverPositiveExample
