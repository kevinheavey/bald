import DrainPool
import DrainPoolCases

/-! Work that gives seven gives seven on the drain's own pool. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_speculate
namespace DrainPoolCases

theorem gives_seven (par : bald_par.Par) (pool : Option rayon_core.thread_pool.ThreadPool) : on_drain_pool seven par pool () = ok 7 :=
  DrainPool.same_result seven () (ok 7) (fun _ => rfl) par pool

#print axioms gives_seven
end DrainPoolCases
