import Control_bald_resolve_walk
import Control_bald_resolve_shards
import Control_bald_resolve_run

/-! Normal control flow for the COMMON field. Keep both error returns of
resolve_finish. No choice of branches inside any of these bodies. -/
namespace bald_undefined_diagnose.DriverBinderResult
open Aeneas.Control Control_bald_resolve_walk Control_bald_resolve_shards Control_bald_resolve_run
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000

def watch (sites : List Nat) : View Nat where
  emit pc _ := if pc ∈ sites then [pc] else []

theorem freshTrace : traces fn_fresh (watch [3,4]) 10 = some [[3,4]] := by rfl

theorem shardTrace : traces fn_shard (watch [7,13,21,27,33]) 90 =
    some [[7,13,21,27,33]] := by rfl

theorem mergeTrace : traces fn_merge (watch [15,16,17,22]) 80 =
    some [[15,16,17,22]] := by rfl

def finishView := watch [57,58,160,167,199,353,473]


theorem finishTrace : traces fn_finish finishView 450 =
    some [[473],[57,58,353],[57,58,160,167,199]] := by rfl

/-- A normal return that used the Ok constructor must have read the
merged flag. Neither error path can witness this projection. -/
theorem success (word : List Nat) (ran : Returns fn_finish finishView word)
    (successSite : 199 ∈ word) : word = [57,58,160,167,199] := by
  have h := (traces_exact finishTrace word).mp ran
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | h
  · simp at successSite
  · simp at successSite
  · exact h

#print axioms freshTrace
#print axioms shardTrace
#print axioms mergeTrace
#print axioms finishTrace
#print axioms success
end bald_undefined_diagnose.DriverBinderResult
