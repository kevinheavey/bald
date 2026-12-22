import PerformancePolicy

/-! The smallest input count that can still be a small dynamic link. -/
open Aeneas Aeneas.Std Result bald_performance_policy
namespace EstimateCases

def EstimateFloor : Option Bool :=
  match (estimate.PRODUCTION >>= fun p => p.may_be_small_dynamic 10#usize).match with
  | .ok x => some x
  | _ => none

end EstimateCases
