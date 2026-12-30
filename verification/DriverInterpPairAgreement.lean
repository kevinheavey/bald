import DriverInterpPair

/-! What agreement forces even when the implementation chooses different
places. Shows applies Means to the image before LinkFinish.Extends. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open SystemLink SystemLink.Meaning DriverNoInterpreter
open DriverRouteEvidence.Witness (args)
open DriverGnuDomain (inv Domain)

private theorem directory_absent {c : Case} (static : c.options.static = true)
    (directory : c.directory = true) : c.view.interp = none := by
  have loader := Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp static).2
  unfold Case.directory at directory
  have allowed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp directory).1).1).2
  cases h : c.view.interp with
  | none => rfl
  | some name => simp [h,loader] at allowed

theorem staticMeans {p : Selection} {b : ByteArray}
    (static : p.options.static = true) (means : Means p b) : NoInterp b := by
  obtain ⟨extra,w,f,_,read,checks⟩ := means
  let c : Case := ⟨p.grown extra,w,f⟩
  have directory : c.directory = true :=
    checks ("dynamic section",c.directory) (List.mem_of_getElem? (i := 15) rfl)
  exact (noInterp_iff read).mp (directory_absent (c := c) static directory)

/-- Even a different output must extend an interpreter-free image.
No assumption about the implementation's chosen addresses or tags is needed. -/
theorem PC.mustExtendStatic {bald} (eqv : SystemEquivalentIfFor inv Domain bald) :
    ∃ out b, bald PC.files args = some out ∧ LinkFinish.Extends b out ∧
      Means PC.program b ∧ NoInterp b := by
  obtain ⟨out,returned,b,extended,means⟩ := DriverGnuDomain.mustLink eqv
  have static := program_static PC.staticOutput.executable PC.staticOutput.selected
  exact ⟨out,b,returned,extended,means.means,staticMeans static means.means⟩

#print axioms PC.mustExtendStatic
end LinkReference.Equivalence.DriverPositiveExample
