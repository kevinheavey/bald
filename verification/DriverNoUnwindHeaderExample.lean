import DriverDomainByteControls
import DriverNoUnwindHeader
import DriverFramesPairExample
import DriverLoadPairExamples

/-! The GNU two-object PC32 command. The replay uses the Lean system
image as its fixture. It does not establish a Rust writer refinement. -/
namespace DriverNoUnwindHeader.Example
open LinkReference.Equivalence SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args)
open DriverStaticOpenFinish (disabled)
open DriverStaticOpenFinish.Example (calls meaning staticWrite written ready run)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 100000000

/-- Check the planned segments, before any bytes have been read back. -/
theorem plan : Ordinary image := by
  refine ⟨image_machine,?_,⟨{lld := false,stack := true},3,rfl,rfl,?_⟩⟩
  · decide_cbv
  · decide_cbv

theorem output : Emitted image file := by
  rw [file_is]
  exact emitted writes

theorem replayOwes : Owes (driven (disabled calls)) meaning .unwinding := by
  apply DriverNoUnwindHeader.owes rfl staticWrite
  · intro disk argv p linked
    obtain ⟨⟨rfl,rfl⟩,ask,_⟩ := linked
    rw [DriverAuditExcused.uniqueSelection ask bfd.1]
    exact DriverFramesPair.Example.regularPair
  · intro disk argv p extra kept x t l r
    obtain rfl := r.chose.knows.1
    refine ⟨image,plan,fun b wrote => ?_⟩
    rw [← Option.some.inj ((written t l).symm.trans wrote)]
    exact output

/-- Use the actual Ready and successful write witnesses at the same file
as the live field and the layout owner. -/
theorem pair :
    DriverGnuDomain.Domain files args ∧
    referenceFor DriverGnuDomain.inv files args = some file ∧
    image.write = .ok file ∧ File.open file places.startup = .ok opened ∧
    case.near 0x401003 4 = some 4099 ∧ Relr.Elf.number file 4099 4 = 1 ∧
    DriverFramesPair.NoHeader file ∧ Delivers .layout case ∧ Delivers .unwinding case := by
  obtain ⟨write,read,_,_,layout⟩ := LoadPair.delivered
  obtain ⟨mapped,patched,_⟩ := LoadPair.displacement
  refine ⟨DriverGnuDomain.pc,by rw [file_is]; exact bfd.2.1,write,read,mapped,patched,
    noHeader plan output,layout,?_⟩
  rw [← case_is]
  exact replayOwes _ _ _ _ _ _ run _ file opened ready (written _ _) rfl read

/-- Change just the low byte of the final GNU_STACK type to GNU_EH_FRAME.
The physical test must detect the tag even with an empty payload. -/
theorem changed : ¬ DriverFramesPair.NoHeader (file.set! 232 0x50) := by
  let bad := file.set! 232 0x50
  have edit := funext (fun j => DriverDomainByteControls.setByte file 232 j 0x50)
  have count : 3 < Relr.Elf.number bad 56 2 := by
    simp only [bad,Relr.Elf.number,edit]
    decide_cbv
  have kind : (LinkReference.readProgram bad 3).segment.kind = 0x6474e550 := by
    simp only [bad,LinkReference.readProgram,Relr.Elf.header,Relr.Elf.number,edit]
    decide_cbv
  have mem : (LinkReference.readProgram bad 3).segment ∈ LinkReference.segments bad :=
    List.mem_map_of_mem (List.mem_map_of_mem (List.mem_range.mpr count))
  intro none
  have miss := List.find?_eq_none.mp none _ mem
  simp [kind] at miss

#print axioms replayOwes
#print axioms pair
#print axioms changed
end DriverNoUnwindHeader.Example
