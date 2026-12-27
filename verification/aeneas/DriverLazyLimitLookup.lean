import DriverLazyLimit

/-! Recover a stored row from a successful by-name lookup. Neither hash
requires a distribution, collision resistance or even a totality premise. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_table bald_resolve_lazy_shard
open PartialLoop (bound)
namespace DriverLazyLimit
set_option maxHeartbeats 2500000

abbrev predicate := LazyTable.probe.closure.Insts.CoreOpsFunctionFnMutTupleShared3LazyEntryBool
def sameKey (c : Std.U64) (n : Std.Usize) (e : LazyEntry) :=
  decide (e.confirm = c ∧ e.name_len.val = n.val)

theorem compare_row (c : Std.U64) (n : Std.Usize) (e : LazyEntry) :
    LazyTable.probe.closure.Insts.CoreOpsFunctionFnMutTupleShared3LazyEntryBool.call_mut (c,n) e = ok (sameKey c n e,(c,n)) := by
  have len : UScalar.cast .Usize e.name_len = n ↔ e.name_len.val = n.val := by
    rw [← widened e]
    exact ⟨fun h => by rw [width,h],UScalar.eq_of_val_eq⟩
  simp only [LazyTable.probe.closure.Insts.CoreOpsFunctionFnMutTupleShared3LazyEntryBool.call_mut,
    LazyEntry.matches,lift,bind_ok,bald_resolve_types.same_name]
  by_cases eq : e.confirm = c <;> simp [sameKey,eq,len] <;> rfl

theorem search (c : Std.U64) (n : Std.Usize) (xs : List LazyEntry) :
    hashbrown_1.table.HashTable.find.find predicate xs (c,n) =
      ok (xs.find? (sameKey c n)) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    erw [hashbrown_1.table.HashTable.find.find.eq_def]
    simp only [compare_row]
    erw [bind_ok]
    cases h : sameKey c n e
    · simp only [List.find?,h]
      exact ih
    · simp only [List.find?,h]
      rfl

def candidates (s : Shard) (c : Std.U64) := (s.2.2 c).map Subtype.val

variable {σ : Type} [Foreign σ]
def index (t : LazyTable) (h : Std.U64) := UScalar.cast .Usize h &&& t.shard_mask

theorem probe (t : LazyTable) (h c : Std.U64) (n : Std.Usize) :
    t.probe h c n = (do
      let s ← t.shards.index_usize (index t h)
      ok ((candidates s c).find? (sameKey c n))) := by
  simp only [LazyTable.probe,lift,bind_ok,alloc.vec.Vec.index_slice_index,
    hashbrown_1.table.HashTable.find,index,candidates,search]

theorem row {t : LazyTable} {h c : Std.U64} {n : Std.Usize} {e : LazyEntry}
    (found : t.probe h c n = ok (some e)) :
    ∃ s ∈ t.shards.val, e ∈ s.2.1 ∧ e.confirm = c ∧ e.name_len.val = n.val := by
  rw [probe] at found
  obtain ⟨s,read,hit⟩ := bound found
  have atIndex : t.shards.val[(index t h).val]? = some s := by
    unfold alloc.vec.Vec.index_usize at read
    split at read
    · simp at read
    · rename_i x h
      cases YieldLoop.same_value read
      exact h
  have present := YieldLoop.same_value hit
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some present)
  have yes := List.find?_some present
  exact ⟨s,List.mem_of_getElem? atIndex,x.property,of_decide_eq_true yes⟩

variable [Calls σ]

theorem stored {t : LazyTable} {k : bald_input_name.NameHashKeys} {keyBytes : Slice Std.U8}
    {r : EntryRef} (hit : t.entry_by_name k keyBytes = ok (some r)) :
    ∃ s ∈ t.shards.val, ∃ e ∈ s.2.1,
      r.ordinal = e.ordinal ∧ e.name_len.val = keyBytes.val.length := by
  unfold LazyTable.entry_by_name at hit
  obtain ⟨h,_,hit⟩ := bound hit
  obtain ⟨b,_,hit⟩ := bound hit
  split at hit
  · obtain ⟨c,_,hit⟩ := bound hit
    obtain ⟨o,probeHit,hit⟩ := bound hit
    cases o with
    | none => simp [core.option.Option.map] at hit
    | some e =>
      obtain ⟨s,m,p,_,len⟩ := row probeHit
      simp [core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleSharedTableLazyEntryEntryRef.call_once,
        EntryRef.new] at hit
      subst r
      exact ⟨s,m,e,p,rfl,by simpa [Slice.len] using len⟩
  · simp at hit

theorem retained {t : LazyTable} {k : bald_input_name.NameHashKeys} {keyBytes : Slice Std.U8}
    {r : EntryRef} {n limit : Std.Usize} (cut : t.batch_name_limit n = ok limit)
    (hit : t.entry_by_name k keyBytes = ok (some r)) :
    keyBytes.val.length ≤ limit.val := by
  obtain ⟨s,m,e,p,_,len⟩ := stored hit
  rw [← len,← widened e]
  exact dominates cut (List.mem_map.mpr ⟨e,List.mem_flatten.mpr
    ⟨s.2.1,List.mem_map.mpr ⟨s,m,rfl⟩,p⟩,rfl⟩)

theorem longer {t : LazyTable} {k : bald_input_name.NameHashKeys} {keyBytes : Slice Std.U8}
    {o : Option EntryRef} {n limit : Std.Usize} (cut : t.batch_name_limit n = ok limit)
    (long : limit.val < keyBytes.val.length) (run : t.entry_by_name k keyBytes = ok o) : o = none := by
  cases o with
  | none => rfl
  | some _ => exact False.elim (Nat.not_le.mpr long (retained cut run))

#print axioms compare_row
#print axioms row
#print axioms stored
#print axioms retained
#print axioms longer
end DriverLazyLimit
