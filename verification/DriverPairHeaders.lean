import DriverPairHeadersCore
import DriverProtectPair
import DriverInterpPairAgreement
import DriverOwesJoinStatic

/-! Supply ClaimStages layout obligations on the written GNU pair. -/
namespace LinkReference.Equivalence.DriverPositiveExample.PC
open SystemLink.Meaning Relr.Elf DriverPairHeaders DriverNoInterpreter
open DriverRouteEvidence.Witness (args)
open DriverGnuDomain (inv Domain)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- Only the offset and count come from the ELF header here. The
mapped extent, flags and alignments come from the four decoded rows. -/
theorem pairHeaders : case.headers = true ∧ case.stepped = true ∧ case.pages = true := by
  have read : File.open own (some (0,0)) = .ok case.file := by
    rw [← show case.places.startup = some (0,0) by decide_cbv]
    exact openedPair
  have table : number own 32 8 = 64 ∧ number own 56 2 = 4 := by
    rw [← file_is]; decide_cbv
  have both := ofRows (c := case) read permissions staticOutput.absent staticOutput.exec
    (by decide_cbv) (by rw [headers,table.1,table.2]; simp)
    (by rw [headers]; simp) (by rw [headers]; simp [Ordinary])
  refine ⟨both.1,both.2,?_⟩
  rw [Case.pages,DriverPairHeaders.segments read,headers]
  decide

/-- Supply the two final layout conditions alongside the independent
placement and entry checks. -/
theorem pairLayout : Delivers .layout case := by
  obtain ⟨head,step,page⟩ := pairHeaders
  exact DriverOwesJoin.Layout.delivers ⟨ok_listed,ok_apart,ok_required,
    ok_enters,ok_ranges,ok_walked,head,step,page⟩

theorem writtenLayout :
    image.write = .ok own ∧ File.open own places.startup = .ok opened ∧
    opened.view.interp = none ∧ Delivers .layout ⟨program.grown [],places,opened⟩ := by
  rw [case_is]
  exact ⟨writes,opens_own,(noInterp_iff opens_own).mpr staticOutput.absent,pairLayout⟩

/-- Agreement may choose different addresses. On its pre-finish bytes,
the same raw absence test discharges the interpreter alternative of
Case.headers on the witnessed read, independently of e_type. -/
theorem agreedInterpreter {bald} (eqv : SystemEquivalentIfFor inv Domain bald) :
    ∃ out b, bald files args = some out ∧ LinkFinish.Extends b out ∧ NoInterp b ∧
      ∃ range f, File.open b range = .ok f ∧ f.view.interp = none := by
  obtain ⟨out,b,result,ext,⟨_,w,f,_,read,_⟩,absent⟩ := mustExtendStatic eqv
  exact ⟨out,b,result,ext,absent,w.startup,f,read,(noInterp_iff read).mpr absent⟩

#print axioms pairHeaders
#print axioms writtenLayout
#print axioms agreedInterpreter
end LinkReference.Equivalence.DriverPositiveExample.PC
