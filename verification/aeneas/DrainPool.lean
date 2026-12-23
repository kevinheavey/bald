import ResolveExtractSpeculate
import ParLaws

/-! Work on the drain's own pool gives what it gives on the caller's. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_speculate
namespace DrainPool

/-- For work whose result does not depend on the schedule. -/
theorem same_result {R F : Type} (inst : core.ops.function.FnOnce F bald_par.Par R) (work : F) (result : Result R)
    (steady : ∀ par, inst.call_once work par = result) (par : bald_par.Par)
    (pool : Option rayon_core.thread_pool.ThreadPool) : on_drain_pool inst par pool work = result := by
  unfold on_drain_pool
  cases pool with
  | none => exact steady par
  | some pool => exact steady _

#print axioms same_result
end DrainPool
