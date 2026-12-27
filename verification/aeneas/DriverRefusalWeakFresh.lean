import DriverRefusalWeakWalk
import ShardTable

namespace LinkReference.Equivalence.DriverRefusalWeak
open Aeneas Aeneas.Std Result bald_resolve_walk
open PartialLoop (bound)
open private table_same at_index from ShardTable

/-- A successful access to an empty cell has to construct a new undefined
global. Even without the bitset invariant, the alternative read of an
uninitialized cell would fail. -/
theorem tableFresh {σ : Type} [bald_resolve_walk.Foreign σ] (names : region.Names (σ := σ))
    (shard : Std.Usize) (base : Std.U32) (lld exclude : Bool) :
    Fresh (table names shard base lld exclude) (contents names shard base lld exclude)
      (fun t n => (t.cells.val[n]?).join) := by
  intro t f a g back run empty
  let id := ((contents names shard base lld exclude).at_ f.val a.val).id
  change (t.cells.val[FirstWrites.place id]?).join = none at empty
  obtain ⟨⟨g',put,ready⟩,ran,run⟩ := bound run
  have eq : g' = g := congrArg Prod.fst (table_same run)
  rw [← eq]
  unfold bald_resolve_shard_state.first_uses.get at ran
  simp only [bald_resolve_shard_state.ShardGlobalId.index,bind_ok] at ran
  obtain ⟨⟨cell,set⟩,cut,ran⟩ := bound ran
  obtain ⟨x,read,cut⟩ := bound cut
  have here : t.cells.val[FirstWrites.place id]? = some x := by
    simpa [FirstWrites.place,id] using at_index read
  rw [here] at empty
  have old : cell = none := (congrArg Prod.fst (table_same cut)).symm.trans empty
  obtain ⟨missing,_,ran⟩ := bound ran
  cases missing with
  | false =>
    simp [old,bald_resolve_walk.core.mem.maybe_uninit.MaybeUninit.assume_init_mut] at ran
  | true =>
    simp only [ite_true] at ran
    obtain ⟨⟨r,v,b,k⟩,made,last⟩ := bound ran
    obtain ⟨y,init,made⟩ := bound made
    simp only [bald_resolve_walk.core.mem.maybe_uninit.MaybeUninit.write,bind_ok] at made
    obtain ⟨marked,_,made⟩ := bound made
    have e := table_same made
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl,rfl⟩ := e
    have eq : y = g' := congrArg Prod.fst (table_same last)
    rw [← eq]
    obtain ⟨text,_,init⟩ := bound init
    obtain ⟨short,_,init⟩ := bound init
    rw [← table_same init]

#print axioms tableFresh

end LinkReference.Equivalence.DriverRefusalWeak
