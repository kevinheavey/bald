import DriverUndefinedCopyRest
import DriverFinishFieldsMoves

/-! Normal resolve_finish projection. As in DriverFinishFieldsOperands,
_118 holds the settled globals and _288 moves Rest.undefined. Ignore
unrelated Resolution fields. The supplied shell has no control over
the three fields that the projection observes. -/
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open LinkReference.Equivalence.DriverFinishFields
open Control_bald_resolve_run DriverProductionEligibility
open bald_resolve_types (Resolution Global Definition)
namespace DriverUndefinedCopy
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {σ δ : Type} [bald_resolve_assign.Foreign σ] [Foreign δ]

abbrev Bytes (σ δ : Type) [bald_resolve_assign.Foreign σ] [Foreign δ] :=
  bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) =
    bald_global_name.ShortBytes (σ := δ)

def tag : bald_resolve_assign.bald_resolve_types.Definition → Definition
  | .Section s => .Section ⟨s.file,s.sym⟩
  | .Common n a => .Common n a
  | .LinkerDefined => .LinkerDefined
  | .Absolute v n t w => .Absolute v n t w
  | .WeakUndef => .WeakUndef
  | .DeferredUndef => .DeferredUndef
  | .Dynamic u t n w => .Dynamic u t n w
  | .DiscardedCommon n => .DiscardedCommon n

def row (bytes : Bytes σ δ) (g : Assigned σ) : Global (σ := δ) where
  «name» := cast bytes g.name
  strong := g.strong
  «def» := tag g.def
  rank := g.rank
  undef_type := g.undef_type
  visibility := g.visibility
  tls := g.tls
  lost_copy := match g.lost_copy with
    | .None => .None
    | .Strong => .Strong
    | .Unique => .Unique
    | .Weak => .Weak
  version_alias := g.version_alias
  variant_cc := g.variant_cc
  unique := g.unique

variable (bytes : Bytes σ δ) (shell : Resolution (σ := δ))
  (gs : alloc.vec.Vec (Assigned σ)) (v : Ids)

def publish : Resolution (σ := δ) :=
  { shell with
    globals := alloc.vec.Vec.from (gs.val.map (row bytes)) (by simp)
    undefined := v
    undefined_tail := gs.len }

/-- Check the typed Ok aggregate at globals, undefined and
undefined_tail. Reject any other source for those fields. -/
def read (args : List Source) : Option (Resolution (σ := δ)) := do
  guard (args[4]? == some (.localVar "_118"))
  guard (args[14]? == some (.localVar "_288"))
  guard (args[15]? == some .length)
  return publish bytes shell gs v

theorem returned :
    (decode data_fn_finish).bind (read bytes shell gs v) = some (publish bytes shell gs v) := by
  rw [decoded]
  rfl

/-- No restriction on the definition tag. This includes WeakUndef at
nonzero rank, rank-zero linker definitions and stale candidates. -/
theorem copied (i : Nat) g (hit : (publish bytes shell gs v).globals.val[i]? = some g) :
    ∃ a, gs.val[i]? = some a ∧ g.rank = a.rank ∧
      (g.def = .WeakUndef ↔ a.def = .WeakUndef) ∧ g.strong = a.strong := by
  simp only [publish,alloc.vec.Vec.from_val,List.getElem?_map] at hit
  obtain ⟨a,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  refine ⟨a,found,rfl,?_,rfl⟩
  change tag a.def = .WeakUndef ↔ _
  cases a.def <;> simp [tag]

theorem assembly_iff (first : Nat) (lists : bald_resolve_shard_state.ShardLists) :
    Assembly first lists gs.val (publish bytes shell gs v) ↔
    ids v = ids lists.undefined ++ List.range' first (gs.val.length - first) := by
  constructor
  · exact fun h => h.indices
  intro indices
  refine ⟨by simp [publish],?_,indices⟩
  intro i g hit
  obtain ⟨a,pos,rank,weak,_⟩ := copied bytes shell gs v i g hit
  exact ⟨a,pos,rank,weak⟩

#print axioms returned
#print axioms copied
#print axioms assembly_iff
end DriverUndefinedCopy
