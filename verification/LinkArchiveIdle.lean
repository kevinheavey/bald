import LinkArchiveInputs

/-! The finishing stage has nothing to do. -/
namespace LinkArchive
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem quiet : (known.stage j1.finish).idle = true := by decide +kernel

end LinkArchive
