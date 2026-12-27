import DriverFirstScanCount
import DriverScanJoinCaller

/-! Exercise the materialized count theorem on the actual eight-section
caller, including the six positions outside the selected pair. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverFirstScanSample
open DriverPositiveExample DriverReadJoin DriverFirstScanCount
open DriverProductionRoot.Bald (stamp)
open Relr.Elf.Objects (readInfoAs)
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

theorem checkCaller :
    (readInfoAs 8 1 PC.first).toOption.any (targets PC.first) = true := by decide +kernel

theorem callerBounds (wide : System.Platform.numBits = 64) (par origin n) :
    let reader := sampleReader par origin
    ∃ f u, Eligible "a.o" PC.first f ∧ parse reader "a.o" PC.first = some u ∧
      let v := stamp origin n u
      Delivered reader n "a.o" PC.first f v ∧ f.sections.size = 8 ∧
      ∀ k < 8, (v.rows k).length < 2^32 := by
  have := bald_input_parse.Sample.quiet
  have := bald_input_parse.Sample.quiet_tables
  have := bald_input_parse.Sample.quiet_classes
  obtain ⟨f,good⟩ := checked (path := "a.o") (by rw [Std.U32.max_eq]; decide +kernel) caller
  obtain ⟨u,call,got⟩ := direct (sampleReader par origin) (contracts wide par origin) n good
  have test := checkCaller
  rw [good.2.1] at test
  have size := (DriverScanJoinCaller.observed good.2.1 got.1).1
  have few := bound _ (contracts wide par origin) good got test
  rw [size] at few
  exact ⟨f,u,good,call,got,size,few⟩

#print axioms checkCaller
#print axioms callerBounds
end LinkReference.Equivalence.DriverFirstScanSample
