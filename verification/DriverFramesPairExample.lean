import DriverFramesPair
import DriverGnuDomainExamples
import DriverStaticOpenFinishExample
import DriverAuditExcused

/-! Close the input and output obligations for the PC32 command. The replay
uses the reference layout and image as its driver fixture. -/
namespace LinkReference.Equivalence.DriverFramesPair.Example
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample DriverGnuDomain
open DriverRouteEvidence.Witness (args)
open DriverStaticOpenFinish (disabled)
open DriverStaticOpenFinish.Example (calls meaning written staticWrite headers rows_is)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem regularPair : RegularInputs PC.program := by
  intro o mem
  have inPair : o.bytes ∈ PC.program.link.source.files.toList.map (·.bytes) :=
    List.mem_map.mpr ⟨o,Array.mem_toList_iff.mpr mem,rfl⟩
  rw [PC.selected,PC.one_is,LinkShared.Run.two_is] at inPair
  rcases List.mem_cons.mp inPair with eq | tail
  · rw [eq]; exact caller
  · rw [List.mem_singleton.mp tail]; exact callee

theorem noRecords {extra} (allowed : PC.program.allows extra = true) (kept : Section → Bool) :
    described (PC.program.grown extra) kept = .ok [] := by
  have h := absent PC.bfd.1 regularPair allowed
  apply DriverFileNoFrames.described_empty
  intro i lt named
  rw [h i lt] at named
  contradiction

/-- For the actual command, lookup is off. Even a different writer and
different places need no table premise for this owner. This alone says
nothing about the physical absence of a program header. -/
theorem anyOutput {extra} (allowed : PC.program.allows extra = true)
    (w : SystemLink.Meaning.Places) (f : File) : Delivers .unwinding ⟨PC.program.grown extra,w,f⟩ := by
  apply DriverFileNoFrames.delivers_absent (absent PC.bfd.1 regularPair allowed)
  intro asks
  have off : PC.program.options.frameHeader = false := by kernel_rfl
  exact absurd asks (by change PC.program.options.frameHeader ≠ true; simp [off])

theorem noHeader : NoHeader PC.file := by
  unfold NoHeader LinkReference.segments
  rw [rows_is]
  rfl

/-- The proof of the owner for every ready write uses neither the combined
meaning check nor the identity of the file returned by File.open. -/
theorem replayOwes : Owes (driven (disabled calls)) meaning .unwinding := by
  apply DriverFramesPair.owes rfl staticWrite
  · intro disk argv p linked
    obtain ⟨⟨rfl,rfl⟩,ask,_⟩ := linked
    rw [DriverAuditExcused.uniqueSelection ask PC.bfd.1]
    exact regularPair
  · intro disk argv p extra kept x t l b r wrote
    obtain rfl := r.chose.knows.1
    rw [← Option.some.inj ((written t l).symm.trans wrote)]
    exact noHeader

/-- The actual opened ET_EXEC has a patched displacement and present
sections, but no table and no registration starts. -/
theorem pair :
    referenceFor inv PC.files args = some PC.own ∧
    File.open PC.own PC.places.startup = .ok PC.opened ∧
    Relr.Elf.number PC.own 4099 4 = 1 ∧
    (0,0x401000) ∈ PC.case.present ∧ PC.opened.view.unwind PC.opened.bytes = none ∧
    (∀ x ∈ PC.case.present, Frames.named (PC.case.data x.1) = false) ∧
    Delivers .unwinding PC.case := by
  have read : File.open PC.file PC.places.startup = .ok PC.opened := by
    rw [PC.file_is]; exact PC.opens_own
  have start : ∃ a, PC.places.startup = some (a,a) := by
    refine ⟨(PC.places.startup.getD (0,0)).1,?_⟩
    decide_cbv
  have h := opened (w := PC.places) (absent PC.bfd.1 regularPair (extra := []) rfl)
    headers start noHeader read
  rw [PC.case_is] at h
  refine ⟨PC.bfd.2.1,PC.opens_own,?_,?_,h⟩
  · rw [← PC.file_is]; decide_cbv
  · rw [← List.contains_iff_mem]; decide_cbv

#print axioms noRecords
#print axioms anyOutput
#print axioms replayOwes
#print axioms pair
end LinkReference.Equivalence.DriverFramesPair.Example
