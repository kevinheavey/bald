import LinkArchiveOrdinal
import LinkArchiveBloom
import LinkKeyRoute

/-! Model the order of the hash table's candidate visits separately
from the Rust comparison. Other hashes may turn up in the scan. -/
open Aeneas Aeneas.Std Result ArchiveProbe ArchiveProbe.bald_resolve_lazy_shard
namespace LinkReference.Archive
open hashbrown_1.table.HashTable
set_option maxHeartbeats 3000000

abbrev Shard := hashbrown_1.table.HashTable LazyEntry allocator_api2.stable.alloc.global.Global

def matchesName (c : Std.U64) (n : Std.Usize) (e : LazyEntry) :=
  decide (e.confirm = c ∧ e.name_len.val = n.val)

abbrev compareEntry : core.ops.function.FnMut (Std.U64 × Std.Usize) LazyEntry Bool :=
  LazyTable.probe.closure.Insts.CoreOpsFunctionFnMutTupleShared3LazyEntryBool

theorem comparison (c : Std.U64) (n : Std.Usize) (e : LazyEntry) :
    compareEntry.call_mut (c,n) e = ok (matchesName c n e,(c,n)) := by
  have len : UScalar.cast .Usize e.name_len = n ↔ e.name_len.val = n.val := by
    rw [← Keys.wide e.name_len]
    exact ⟨fun h => by rw [h],UScalar.eq_of_val_eq⟩
  simp only [LazyTable.probe.closure.Insts.CoreOpsFunctionFnMutTupleShared3LazyEntryBool.call_mut,
    LazyEntry.impl.matches,lift,bind_ok,bald_resolve_types.same_name]
  by_cases eq : e.confirm = c <;> simp [matchesName,eq,len] <;> rfl

theorem scan (c : Std.U64) (n : Std.Usize) (xs : List LazyEntry) :
    search compareEntry (c,n) xs = ok (xs.find? (matchesName c n)) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    rw [search,comparison]
    cases test : matchesName c n e <;> simp [List.find?,test,ih]

def index (mask : Std.Usize) (h : Std.U64) := UScalar.cast .Usize h &&& mask

theorem partitioned (h : Std.U64) : (index 15#usize h).val = Keys.shardIndex h := by
  rw [index,UScalar.val_and]
  change (UScalar.cast .Usize h).val &&& (2^4-1) = h.val % (2^4)
  rw [Nat.and_two_pow_sub_one_eq_mod,UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,
    Nat.mod_mod_of_dvd]
  rcases System.Platform.numBits_eq with b | b <;> rw [b] <;> decide

variable {t : LazyTable} {h : Std.U64} {shard : Shard}

theorem probe (hit : t.shards.val[(index t.shard_mask h).val]? = some shard)
    (c : Std.U64) (n : Std.Usize) :
    LazyTable.impl.probe t h c n = ok ((shard.candidates c).find? (matchesName c n)) := by
  have read : t.shards.index_usize (index t.shard_mask h) = ok shard := by
    simp [alloc.vec.Vec.index_usize,hit]
  unfold index at read
  simp only [LazyTable.impl.probe,lift,bind_ok,alloc.vec.Vec.index_slice_index,read]
  exact scan c n _

def handle (e : LazyEntry) : EntryRef := ⟨e.ordinal,()⟩

theorem entry (hit : t.shards.val[(index t.shard_mask h).val]? = some shard)
    {b : Bool} (filter : LazyTable.impl.may_contain t h = ok b)
    (c : Std.U64) (n : Std.Usize) :
    LazyTable.impl.entry t h c n =
      ok (if b then ((shard.candidates c).find? (matchesName c n)).map handle else none) := by
  cases b with
  | false => simp [LazyTable.impl.entry,filter]
  | true =>
    simp only [LazyTable.impl.entry,filter,bind_ok,ite_true,probe hit]
    cases (shard.candidates c).find? (matchesName c n) <;>
      simp [core.option.Option.map,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedTableLazyEntryEntryRef.call_once,
        EntryRef.impl.new,handle]

end LinkReference.Archive
