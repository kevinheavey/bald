import DriverPositiveExampleImage

/-! Give cbv random access to the bytes of the written file. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words src o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
open SparseFile
both_examples
numbered_file own 8544
end_examples

end LinkReference.Equivalence.DriverPositiveExample
