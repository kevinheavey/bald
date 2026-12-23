import Join

/-! Two jobs that return numbers. -/
open Aeneas Aeneas.Std Result bald_join
namespace PhaseJoinCases

def job : core.ops.function.FnOnce Nat bald_par.Par Nat := ⟨fun n _ => ok n⟩

/-- The results on several workers and on one. -/
def JoinBoth : List (Option (Nat × Nat)) := [false,true].map fun serial =>
  match (join job job .alone serial 1 2).match with
  | .ok pair => some pair
  | _ => none

end PhaseJoinCases
