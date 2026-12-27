import ShardLists

/-! Projection of the unextracted resolve_mid and resolve_finish calls.
ShardOut is the catalog type. ShardLists.gather borrows these shards and
only joins history, undefined, TLS and COMMON data. The separate loop
in bald-resolve-run::merge_mid extends the error vector. -/
namespace LinkReference.Equivalence.DriverProductionDuplicate
open bald_resolve_shard_state bald_resolve_shard_state.bald_args_diagnostics

variable {ρ : Type} [bald_resolve_shard_state.Foreign ρ]

def isDuplicate (e : ResolveError) : Bool :=
  match e.kind with
  | .Duplicate => true
  | _ => false

/-- Projection onto the Duplicate bit of each ResolveError, in order.
The message and source locations may change in add_places. -/
def kinds (shard : ShardOut (σ := ρ)) : List Bool :=
  shard.errors.val.map isDuplicate

/-- Error-vector projection of the loop over shard_out, including
diagnostics that were already in ResolveMid.errors. -/
def extend (initial : List Bool) (rows : List (List Bool)) : List Bool :=
  rows.foldl (· ++ ·) initial

theorem extended (initial : List Bool) (rows : List (List Bool)) :
    extend initial rows = initial ++ rows.flatten := by
  induction rows generalizing initial with
  | nil => simp [extend]
  | cons row rows ih =>
    change extend (initial ++ row) rows = _
    rw [ih,List.flatten_cons,List.append_assoc]

/-- resolve_mid_exclusions takes each shard's errors for warning
publication only when duplicate_warnings is Some. -/
def publish (warnings : Bool) (errors : List Bool) : List Bool :=
  if warnings then [] else errors

/-- In GNU mode the final retain under --noinhibit-exec removes
duplicates. Other kinds remain fatal. -/
def checkErrors (noinhibit : Bool) (sorted : List Bool) : Option Unit :=
  guard (if noinhibit then sorted.filter (!·) else sorted).isEmpty

variable {W B : Type}

/-- Interface to the missing resolve_finish translation, uniform over
winner states. earlier returns the errors added by the intervening calls,
or none for an earlier exit. Sorting can depend on full messages. The
continuation includes all later checks and the projection to Binding. -/
structure Finish (bind : W → Option B) (shards : W → List (ShardOut (σ := ρ)))
    (noinhibit : Bool) where
  initial : W → List Bool
  earlier : W → Option (List Bool)
  sort : W → List Bool → List Bool
  sorted : ∀ w es, (sort w es).Perm es
  later : W → Option B
  run : ∀ w, bind w = do
    let extra ← earlier w
    let merged := extend (initial w) ((shards w).map kinds)
    checkErrors noinhibit (sort w (merged ++ extra))
    later w

variable {shards : W → List (ShardOut (σ := ρ))}
  {w : W} {i : Nat} {shard : ShardOut (σ := ρ)} {es : List Bool}

theorem retained (atShard : (shards w)[i]? = some shard)
    (sent : kinds shard = publish false es) (hit : true ∈ es) (initial : List Bool) :
    true ∈ extend initial ((shards w).map kinds) := by
  rw [extended]
  exact List.mem_append_right _ (List.mem_flatten.mpr
    ⟨_,List.mem_map.mpr ⟨shard,List.mem_of_getElem? atShard,rfl⟩,sent.symm ▸ hit⟩)

theorem Finish.failed {bind : W → Option B} (h : Finish bind shards false)
    (atShard : (shards w)[i]? = some shard)
    (sent : kinds shard = publish false es) (hit : true ∈ es) : bind w = none := by
  rw [h.run]
  cases before : h.earlier w with
  | none => rfl
  | some extra =>
    have remains := (h.sorted w _).mem_iff.mpr
      (List.mem_append_left extra (retained atShard sent hit (h.initial w)))
    cases sorted : h.sort w (extend (h.initial w) ((shards w).map kinds) ++ extra) with
    | nil => rw [sorted] at remains; cases remains
    | cons e rest =>
      simp only [Option.bind_eq_bind,Option.bind_some,sorted]
      rfl

#print axioms retained
#print axioms Finish.failed
end LinkReference.Equivalence.DriverProductionDuplicate
