import DriverFinishBridge
import DriverProductionDuplicate

/-! Instantiate the bind slot of the driver with the strict GNU MIR call.
The other calls, including the computation of the winner state, stay with
the caller. In particular this does not identify an arbitrary bind function
with the Rust projection. -/
namespace LinkReference.Equivalence.DriverFinishBridge

open LinkRoutes DriverProductionDuplicate DriverMergeErrorExtract
open bald_resolve_shard_state (ShardOut)
open bald_resolve_shard_state.bald_args_diagnostics (ResolveError)

variable {i : Between} {ρ σ τ : Type} [bald_resolve_shard_state.Foreign ρ]
  [bald_resolve_walk.Foreign σ] [bald_output_apply_types.Foreign τ]

variable (c : Calls i.types)
  (sort : i.Settings → List i.Object → i.Dropped → i.Winners → Permute ResolveError)
  (initial : i.Winners → List ResolveError)
  (shards : i.Winners → List (ShardOut (σ := ρ)))
  (earlier : i.Settings → List i.Object → i.Dropped → i.Winners → Option (List ResolveError))
  (later : i.Settings → List i.Object → i.Dropped → i.Winners → Option i.Binding)

def withFinish : Calls i.types :=
  { c with bind := fun x us d =>
      projectedBind (sort x us d) initial shards errors (earlier x us d) (later x us d) }

/-- The walk and the error vectors refer to the same winner. No
factorization premise about winners, reached or otherwise. -/
theorem bind_none {x : i.Settings} {us : List i.Object} {d : i.Dropped} {w : i.Winners}
    {inputs : bald_resolve_walk.Inputs (σ := σ)} {on : bald_resolve_walk.Contents} {id : Nat}
    (run : Run inputs on (shards w)) (two : 2 ≤ (strongRows inputs on id).length) :
    (withFinish c sort initial shards earlier later).bind x us d w = none :=
  DriverProductionDuplicate.bind_none (c := withFinish c sort initial shards earlier later)
    (x := x) (objs := us) (d := d) (w := w)
    (strict (sort x us d) initial shards (earlier x us d) (later x us d)) run two

/-- At the command boundary only the correspondence of the reached walks
is needed. This includes Clashes and Run.sent. Failures before resolution
and in preflight are allowed. -/
theorem refused {chosen : SystemLink.Choosing} (twice : chosen.Twice)
    (parse : i.Object → BaldStage.Parsed τ) {fs : CoreLink.Files} {args : List String}
    (walks : ∀ x paths us d w, Ideal.command c fs args = some (x,paths) →
      Ideal.objects c fs args = some us → Ideal.dropped c fs args = some d →
      Ideal.winners c fs args = some w →
      ∃ inputs : bald_resolve_walk.Inputs (σ := σ), ShardRuns (us.map parse) inputs (shards w) chosen) :
    let calls := withFinish c sort initial shards earlier later
    Ideal.binding calls fs args = none ∧ (driven calls).link fs args = none := by
  apply DriverProductionDuplicate.refused (σ := σ) (shards := shards) twice parse
  intro x paths us d w cmd objects dropped wins
  obtain ⟨inputs, ran⟩ := walks x paths us d w cmd objects dropped wins
  exact ⟨inputs, ⟨strict (sort x us d) initial shards (earlier x us d) (later x us d)⟩, ran⟩

#print axioms bind_none
#print axioms refused

end LinkReference.Equivalence.DriverFinishBridge
