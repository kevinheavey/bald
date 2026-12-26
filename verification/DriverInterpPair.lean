import DriverGnuDomainPositive
import DriverNoInterpreterSettings
import DriverNoInterpreterLoader

/-! Static GNU launch on both written images. Check the raw program headers
independently of the linker's own directory and meaning checks. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open LinkReference CoreLink LinkEvaluate Relr.Elf SystemLink.Meaning DriverNoInterpreter
open DriverRouteEvidence.Witness (args stateOf j1 job_)
open DriverGnuDomain (inv)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- Keep the interpreter test tied to the exact result of the raw invocation. -/
structure StaticOutput (disk : Files) (p : Selection) (b : ByteArray) (c : Case) : Prop where
  parsed : (inv.interpret args : Snapshot _).run disk = .ok stateOf
  executable : stateOf.job.kind = .executable
  selected : (System.program stateOf.job : Snapshot _).run disk = .ok p
  asked : AsksSystemFor inv disk args p
  required : ¬ Excused p
  result : referenceFor inv disk args = some b
  grown : c.program = p.grown []
  opened : File.open b c.places.startup = .ok c.file
  machine : number b 18 2 = 62
  exec : number b 16 2 = 2
  table : 1 < number b 56 2 ∧ number b 32 8 + 56 * number b 56 2 ≤ b.size
  absent : NoInterp b
  launch : Launch c
  emptyTags : c.view.tags = []
  directory : c.directory = true

private theorem absent_of_scan {b : ByteArray}
    (scan : ((List.range (number b 56 2)).all fun i =>
      number b (number b 32 8 + 56*i) 4 != 3) = true) : NoInterp b := by
  intro i hi
  exact bne_iff_ne.mp (List.all_eq_true.mp scan i (List.mem_range.mpr hi))

both_examples
theorem staticOutput : StaticOutput files program own case := by
  have kind : stateOf.job.kind = .executable := by rw [job_]; kernel_rfl
  have chosen : (System.program stateOf.job : Snapshot _).run files = .ok program := by
    rw [job_]
    exact (go_is _ _).symm.trans programs
  have exec : number own 16 2 = 2 := by rw [← file_is]; decide_cbv
  have absent : NoInterp own := by
    rw [← file_is]
    apply absent_of_scan
    decide_cbv
  have launch : Launch case := by
    rw [← case_is]
    exact program_launch [] places kind chosen opens_own exec absent
  have tags : case.view.tags = [] := by
    change view.tags = []
    decide_cbv
  exact ⟨by kernel_rfl,kind,chosen,bfd.1,bfd.2.2,bfd.2.1,by rw [← case_is],opens_own,
    by rw [← file_is]; decide_cbv,exec,by rw [← file_is]; constructor <;> decide_cbv,absent,launch,tags,by
      rw [launch.directory_eq,tags]; rfl⟩

#print axioms staticOutput
end_examples

end LinkReference.Equivalence.DriverPositiveExample
