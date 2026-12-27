import DriverBinderResultWalk
import ShardLists
import DriverBinderResultMoves

/-! Project the COMMON field across the separately extracted types.
The other fields are parameters. Each element of the gathered vector
must be produced by a successful translated walk on the same Inputs.
Scheduling, table/report implementations and unrelated fields are open. -/
open Aeneas Aeneas.Std Result
namespace bald_undefined_diagnose.DriverBinderResult
open bald_resolve_walk (Inputs ShardNotes Table Report walk_shard)
open bald_resolve_walk.DriverBinderResult (Numbered walk_numbered)
open bald_resolve_shard_state (ShardOut ShardLists gathered)
variable {ω τ T R : Type} [bald_resolve_walk.Foreign ω] [bald_resolve_shard_state.Foreign τ]

/-- ShardNotes::default, freshMoves. The only projected scalar is
Default<bool>. Other fields can even start with nonempty lists. -/
def start (notes : ShardNotes) : Result ShardNotes := do
  let b ← core.default.DefaultBool.default
  ok { notes with saw_common := b }

/-- The fourth argument of _40 is the mutable loan of _28. The returned
notes supply _61, then _79 in the ShardOut constructor (shardMoves). -/
def shard (inst : Table (σ := ω) T) (hears : Report (σ := ω) R)
    (inputs : Inputs (σ := ω)) (t : T) (s : Slice Std.U32) (notes : ShardNotes)
    (r : R) (fields : ShardOut (σ := τ)) : Result (ShardOut (σ := τ)) := do
  let initial ← start notes
  let (_,_,final,_) ← walk_shard inst hears inputs t s initial r
  ok { fields with saw_common := final.saw_common }

abbrev Mid (τ : Type) [bald_resolve_shard_state.Foreign τ] :=
  alloc.vec.Vec (ShardOut (σ := τ))

/-- Same split of the table and sections as at the call. Different
regions can have different ranges, table values and report state. -/
def Walked (inst : Table (σ := ω) T) (hears : Report (σ := ω) R)
    (inputs : Inputs (σ := ω)) (mid : Mid τ) : Prop :=
  ∀ out ∈ mid.val, ∃ t s notes r fields, shard inst hears inputs t s notes r fields = ok out

variable {inst : Table (σ := ω) T} {hears : Report (σ := ω) R}
  {inputs : Inputs (σ := ω)} {mid : Mid τ}

theorem quiet (free : Numbered inst inputs) (walked : Walked inst hears inputs mid)
    {lists : ShardLists} (joined : ShardLists.gather (alloc.vec.Vec.deref mid) = ok lists) :
    lists.has_common = false := by
  rw [(gathered joined).2.2.2,List.any_eq_false]
  intro out mem
  obtain ⟨t,s,notes,r,fields,h⟩ := walked out (by simpa [alloc.vec.Vec.deref] using mem)
  simp only [shard,start,core.default.DefaultBool.default,bind_ok] at h
  obtain ⟨⟨_,_,final,_⟩,run,e⟩ := PartialLoop.bound h
  change ok { fields with saw_common := final.saw_common } = ok out at e
  simp only [Result.ok.injEq] at e
  subst out
  have flag : final.saw_common = false := walk_numbered free run
  simp [flag]

#print axioms quiet
end bald_undefined_diagnose.DriverBinderResult
