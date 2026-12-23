import Join
import ParLaws

/-! Two jobs give the same results in order on one worker as at once on several. -/
open Aeneas Aeneas.Std Result bald_join
namespace PhaseJoin

/-- `serial` does not matter for jobs whose own results do not depend on the schedule. -/
theorem same_results {A B X Y : Type} (first : core.ops.function.FnOnce A bald_par.Par X)
    (second : core.ops.function.FnOnce B bald_par.Par Y) (par : bald_par.Par) (serial : Bool) (f : A) (g : B) (x : X) (y : Y)
    (hf : ∀ par, first.call_once f par = ok x) (hg : ∀ par, second.call_once g par = ok y) :
    join first second par serial f g = ok (x,y) := by
  unfold join
  cases serial
  · simp [bald_par.Par.join,hf,hg]
  · simp [serial_with,join.closure.Insts.CoreOpsFunctionFnOnceTupleMut2TupleX.call_once,
      join.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut2TupleY.call_once,hf,hg]

#print axioms same_results
end PhaseJoin
