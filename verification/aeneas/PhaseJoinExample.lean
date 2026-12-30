import PhaseJoin
import PhaseJoinCases

/-! Two jobs that return 1 and 2 however many workers there are. -/
open Aeneas Aeneas.Std Result bald_join
namespace PhaseJoinExample

theorem both (par : bald_par.Par) (serial : Bool) : join PhaseJoinCases.job PhaseJoinCases.job par serial 1 2 = ok (1,2) :=
  PhaseJoin.same_results _ _ par serial 1 2 1 2 (fun _ => rfl) fun _ => rfl

theorem alone : join PhaseJoinCases.job PhaseJoinCases.job .alone true 1 2 = ok (1,2) := both _ _

#print axioms alone
end PhaseJoinExample
