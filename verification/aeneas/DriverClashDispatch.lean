import DriverClashDispatchSerial
import DriverIndexedClash

/-! A winner projection from scan and worker inputs. The original
Bindings supplies suffix metadata and the continuation. The reached
vector is computed before either the suffix or the finish check. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverClashDispatch
open DriverIndexedClash DriverClashJoin DriverProductionDuplicate DriverNumberedOrigins
open bald_resolve_shard_state (ShardOut)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {ω τ ρ H A : Type} [bald_resolve_walk.Foreign ω] [reporter_walk.Foreign τ]
  [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ]

structure Inputs (ω τ ρ H A : Type) [bald_resolve_walk.Foreign ω] [reporter_walk.Foreign τ]
    [reporter_walk.Calls τ] [bald_resolve_shard_state.Foreign ρ] where
  scan : Scan H A
  order : Order
  enabled : Bool
  alloc : Nat → Option (List (DriverIndexedClash.Cell ω))
  captures : Captures ω τ ρ

variable (x : Inputs ω τ ρ H A)

noncomputable def output : Option (alloc.vec.Vec (ShardOut (σ := ρ))) := do
  let rs ← x.scan.run
  let xs := rows x.order rs
  if h : xs.length ≤ Std.Usize.max then
    let ns := Slice.from xs h
    let t ← DriverBindRegions.resolveMid ns [] x.enabled x.alloc
    collect x.captures ns t
  else none

/-- Only the raw vector is replaced. The fallback is unreachable at a
winner with the proved projection. In particular there is no equality
hypothesis about the errors or the externally supplied vector. -/
noncomputable def attach (suffix : Collection ρ) : Collection ρ :=
  { suffix with v := (output x).getD (alloc.vec.Vec.new _) }

variable {i : Between}

noncomputable def binder (b : Bindings i ρ) (args : i.Winners → Inputs ω τ ρ H A) :
    Bindings i ρ :=
  { b with collected := fun w => attach (args w) (b.collected w) }

structure Guards (s : Nat) (ns : Slice DriverBindRegions.Row)
    (t : DriverBindRegions.Trace (DriverIndexedClash.Cell ω)) : Prop where
  fresh : ∀ n xs, x.alloc n = some xs → ∀ c ∈ xs, c = none
  matched : DriverClashesBridge.Production.view x.captures.receiver.inputs =
    DriverClashesBridge.Walk.view (strict x.captures.inputs)
  regular : Regular (strict x.captures.inputs) ((setup x.captures).whereAt ns s).walk
  arrays : Arrays x.captures.storage (strict x.captures.inputs)
  reads : ∀ j < 16, ∀ q, (items ns t).val[j]? = some q → Active x.captures ns q

variable {x} {s : Nat} {ns : Slice DriverBindRegions.Row}
    {t : DriverBindRegions.Trace (DriverIndexedClash.Cell ω)} {rs : List (DriverBindNumbering.Row H)}

/-- One successful partition determines every request in Dispatch. -/
theorem dispatch (run : x.scan.run = some rs) (same : ns.val = rows x.order rs)
    (mid : DriverBindRegions.resolveMid ns [] x.enabled x.alloc = some t)
    (guards : Guards x s ns t) (suffix : Collection ρ) :
    let a := attach x suffix
    output x = some a.v ∧
    Serial ns t (setup x.captures) a s ∧
    a.v.val.length = 16 ∧ (∀ j < 16, At x.captures ns t a j) ∧
    Dispatch (setup x.captures) a s x.scan x.order x.enabled x.alloc := by
  have size : ns.val.length = 16 := by
    rw [same]; simp [rows,DriverBindRegions.number,Scan.length run]
  have part := partition guards.fresh mid
  have visits : ∀ j < 16, ∀ q, (items ns t).val[j]? = some q → CanVisit x.captures ns q := by
    intro j lt q hit
    exact canVisit _ _ guards.arrays ((atIndex part hit).1.trans_lt lt) (guards.reads j lt q hit)
  obtain ⟨v,collected,ran⟩ := serial part size guards.matched guards.regular visits suffix
  have out : output x = some v := by
    unfold output
    simp only [run,Option.bind_eq_bind,Option.bind_some,← same,dite_eq_left ns.property]
    rw [show Slice.from ns.val ns.property = ns from Slice.ext _ _ (Slice.from_val ..)]
    rw [mid]
    exact collected
  have eq : attach x suffix = { suffix with v := v } := by simp [attach,out]
  dsimp only
  rw [eq]
  obtain ⟨count,all⟩ := allRows part size ran
  refine ⟨out,ran,count,all,?_⟩
  intro rs' run' ns' same' t' mid'
  obtain rfl := Option.some.inj (run'.symm.trans run)
  have e := Slice.ext ns' ns (same'.trans same.symm)
  subst ns'
  obtain rfl := Option.some.inj (mid'.symm.trans mid)
  exact ran

#print axioms dispatch
end LinkReference.Equivalence.DriverClashDispatch
