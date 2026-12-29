import DriverMissingRefusal

namespace LinkReference.Equivalence.DriverMissingRefusal.Controls
open DriverProductionRoot
open DriverGnuDomain hiding argv
open DriverProductionObserve (paths)
open DriverScopeDisk (overlay overlayReads)
open DriverFreshExits (argv)
variable {T : LinkRoutes.Types} (f : Front T) (s : T.Settings)

theorem extraFiles (base : CoreLink.Files) :
    expand f (overlay base .renamed) s paths = expand f MissingPair.files s paths ∧
    (ClashesFor inv (overlay base .renamed) argv ↔
      System.beyond MissingPair.inputs MissingPair.program = none) :=
  ⟨sameBatch (overlayReads _ _) f s,boundary (overlayReads _ _)⟩

/-- Restoring the original spelling prevents reuse of a successful batch,
even if the eager worker returns identical parsed objects for both files. -/
theorem restored {batch : Inputs T.Object}
    (ok : expand f MissingPair.files s paths = some batch) (base : CoreLink.Files) :
    expand f (overlay base .caller) s paths ≠ some batch := by
  intro changed
  obtain ⟨a,u,ha,_,one⟩ := (expand_iff.mp ok).2 0 (by decide)
  obtain ⟨b,v,hb,_,two⟩ := (expand_iff.mp changed).2 0 (by decide)
  have eq : a = b := congrArg Raw.bytes (Option.some.inj (one.symm.trans two))
  have left : MissingPair.first = a := Option.some.inj ha
  have right : DriverPositiveExample.PC.first = b := Option.some.inj hb
  have diff := MissingPair.rename.2
  rw [left,eq,← right,MissingPair.rename.1] at diff
  contradiction

#print axioms extraFiles
#print axioms restored
end LinkReference.Equivalence.DriverMissingRefusal.Controls
