import DriverTraceOwes
import DriverFramesPairExample
import DriverProtectPair
import DriverLatePairReplay

/-! The ld.bfd PC32 fixture replays stores of the computed image. This
instantiates the model, without asserting a production Rust execution. -/
namespace LinkReference.Equivalence.DriverTraceOwes.Pair
open SystemLink.Meaning DriverPositiveExample DriverGnuDomain
open DriverRouteEvidence.Witness (args)
open DriverStaticOpenFinish (disabled)
open DriverStaticOpenFinish.Example (calls meaning run ready written staticWrite)
open DriverFramesPair.Example (regularPair)

theorem missing : noHeader PC.own = true := by
  rw [noHeader,PC.headers]
  rfl

theorem startup : PC.places.startup.isSome = true := by
  obtain ⟨_,h⟩ := DriverLatePair.empty
  change PC.places.startup = _ at h
  rw [h]
  rfl

/-- Use selection uniqueness on the raw invocation and identify the
header bytes by the writer equation for every ready run. -/
theorem replayOwes : Owes (driven (disabled calls)) meaning .traces := by
  apply owes rfl
  · intro disk argv p linked
    obtain ⟨⟨rfl,rfl⟩,ask,_⟩ := linked
    rw [DriverAuditExcused.uniqueSelection ask PC.bfd.1]
    exact regularPair
  · intro disk argv p extra kept x t l b r wrote
    obtain rfl := r.chose.knows.1
    have scan : run = t := Option.some.inj r.scanned
    rw [← Option.some.inj ((written t l).symm.trans wrote),PC.file_is,← scan]
    exact ⟨startup,missing⟩

theorem pair :
    PC.case.traced = some ([],[]) ∧ PC.case.traces = none ∧ Delivers .traces PC.case := by
  have h := delivers PC.bfd.1 regularPair [] (w := PC.places) startup missing PC.opens_own
  rw [PC.case_is] at h
  exact h

/-- Supply this owner separately. The other stages use the existing
late pair proofs. The actual writer result still carries the live patch. -/
theorem replay :
    Domain PC.files args ∧ AsksSystemFor inv PC.files args PC.program ∧
    referenceFor inv PC.files args = some PC.own ∧
    LinkRoutes.Stage.link (disabled calls) PC.files args = some PC.own ∧
    File.open PC.own PC.places.startup = .ok PC.opened ∧
    Relr.Elf.number PC.own 4099 4 = 1 ∧ Shows PC.program PC.own := by
  have all : DriverStaticOpenFinish.OutputOwes (disabled calls) meaning := by
    intro stage _ _
    by_cases eq : stage = .traces
    · subst stage
      exact replayOwes
    · exact DriverLatePair.owes stage
  obtain ⟨result,right⟩ := DriverStaticOpenFinish.link staticWrite all rfl ready (written _ _)
  rw [PC.file_is] at result right
  have patch := PC.patched.2
  rw [PC.refers] at patch
  exact ⟨pc,PC.bfd.1,PC.bfd.2.1,result,PC.opens_own,
    congrArg (fun x => x.2.2) (Option.some.inj patch),right⟩

#print axioms pair
#print axioms replayOwes
#print axioms replay
end LinkReference.Equivalence.DriverTraceOwes.Pair
