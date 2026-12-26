import PoolPolicy

/-! Routes at the edges of the shipped thresholds. -/
open Aeneas Aeneas.Std Result bald_pool_policy
namespace PoolRouteCases

def run {α : Type} (f : RoutingPolicy → Result α) : Option α :=
  match (do let p ← PRODUCTION; f p : Result α).match with
  | .ok x => some x
  | _ => none

def PoolCapacity := run fun p => do
  let route ← RoutingPolicy.automatic_route p ⟨16#usize,some 25165824#u64⟩ 12#usize
  ok (route.map fun r => (r.bootstrap_workers.val,r.post_workers.val))

def PoolLate := run fun p => do
  let route ← RoutingPolicy.automatic_route p ⟨336#usize,none⟩ 16#usize
  match route.bind (·.late_post) with
  | some late => LatePostRoute.applies late 336#usize 1024#usize 67108864#u64
  | none => ok false

def PoolBudget := run fun p => do
  let wider ← RoutingPolicy.expanded_refinement p 1#usize ⟨96#usize,512#usize,67108864#u64⟩ 4#usize
  ok (wider.map (·.val))

def PoolExplicit := run fun p => do
  let route ← RoutingPolicy.explicit_wide_route p (some 32#usize) ⟨512#usize,none⟩
  ok route.isSome

def PoolPair := run fun p => do
  let workers ← RoutingPolicy.single_workers p ⟨⟨2#usize,some 1#u64⟩,true,false⟩ 1#usize
  ok workers.val

def PoolPlacement := run fun p => RoutingPolicy.small_elf_cache_domain p 8#usize 16#usize

end PoolRouteCases
