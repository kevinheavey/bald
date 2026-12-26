import DriverFreshExits
import LinkSharedFiles

/-! Check all section names and types against the two literal ELF files. -/
namespace LinkReference.Equivalence.DriverFreshExits.Cases
open LinkShared (first second)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem left : eager first = some (.object 0 false) := by
  rw [← LinkShared.Run.one_is]
  decide_cbv

theorem right : eager second = some (.object 0 false) := by
  rw [← LinkShared.Run.two_is]
  decide_cbv

#print axioms left
#print axioms right
end LinkReference.Equivalence.DriverFreshExits.Cases
