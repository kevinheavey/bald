import LinkArchiveProbe

/-! The table may probe unrelated candidates and skip entries with
a different hash. Every entry with the requested hash must remain
reachable. Within this interface, bucket order is unrestricted. -/
open Aeneas Aeneas.Std Result ArchiveProbe ArchiveProbe.bald_resolve_lazy_shard
namespace LinkReference.Archive
set_option maxHeartbeats 3200000

structure Covers (shard : Shard) (stored : List LazyEntry) : Prop where
  sound : ∀ c, ∀ e ∈ shard.candidates c, e ∈ stored
  complete : ∀ e ∈ stored, e ∈ shard.candidates e.confirm

def exactBuckets (stored : List LazyEntry) : Shard :=
  ⟨fun c => stored.filter fun e => e.confirm == c⟩

theorem covers (stored : List LazyEntry) : Covers (exactBuckets stored) stored where
  sound _ _ mem := (List.mem_filter.mp mem).1
  complete _ mem := List.mem_filter.mpr ⟨mem,beq_self_eq_true _⟩

def number (e : LazyEntry) := Keys.saved (raw e.ordinal)

variable {t : LazyTable} {h c : Std.U64} {n : Std.Usize} {shard : Shard}
    {hs : List Std.U64} {stored : List LazyEntry} {answer : Option Std.Usize}

theorem extracted (e : Option LazyEntry) (found : LazyTable.impl.entry t h c n = ok (e.map handle)) :
    LazyTable.Insts.Bald_resolve_namesKeyProbe.key t h c n = ok (e.map number) := by
  rw [LazyTable.Insts.Bald_resolve_namesKeyProbe.key,found,bind_ok]
  cases e with
  | none => simp [core.option.Option.map]
  | some v =>
    simp [core.option.Option.map,handle,number,
      P.Insts.CoreOpsFunctionFnOnceTupleEntryRefUsize.call_once,key]

theorem bucket (data : Covers shard stored)
    (sound : ∀ e ∈ stored, matchesName c n e → answer = some (number e))
    (complete : answer ≠ none → ∃ e ∈ stored, matchesName c n e) :
    ((shard.candidates c).find? (matchesName c n)).map number = answer := by
  cases found : (shard.candidates c).find? (matchesName c n) with
  | some e =>
    exact (sound _ (data.sound c _ (List.mem_of_find?_eq_some found)) (List.find?_some found)).symm
  | none =>
    by_contra ne
    obtain ⟨e,mem,eq⟩ := complete (Ne.symm ne)
    have same : e.confirm = c := (of_decide_eq_true eq).1
    have has := data.complete e mem
    rw [same] at has
    exact List.find?_eq_none.mp found e has eq

theorem lookup (built : t.bloom = bloom hs)
    (hit : t.shards.val[(index t.shard_mask h).val]? = some shard)
    (data : Covers shard stored)
    (sound : ∀ e ∈ stored, matchesName c n e → answer = some (number e))
    (complete : answer ≠ none → ∃ e ∈ stored, matchesName c n e)
    (markedHash : answer ≠ none → h ∈ hs) :
    LazyTable.Insts.Bald_resolve_namesKeyProbe.key t h c n = ok answer := by
  obtain ⟨b,filter,bits⟩ := may_contain built h
  have call := entry hit filter c n
  cases b with
  | false =>
    have absent : answer = none := by
      by_contra ne
      have := bits.mpr ⟨h,markedHash ne,rfl⟩
      contradiction
    rw [absent]
    exact extracted none (by simpa using call)
  | true =>
    rw [← bucket data sound complete]
    exact extracted _ (by simpa using call)

/-- The occurrence callback maps an empty table or a missing entry
to zero. The retained path can skip this computation entirely. -/
def callback (table : Option LazyTable) (hash confirm : Std.U64) (len : Std.Usize) :
    Keys.Probe := fun _ => do
  match table with
  | none => ok 0#usize
  | some table =>
    let key ← LazyTable.Insts.Bald_resolve_namesKeyProbe.key table hash confirm len
    ok (key.getD 0#usize)

theorem callback_key (found : LazyTable.Insts.Bald_resolve_namesKeyProbe.key t h c n = ok answer) :
    callback (some t) h c n () = ok (answer.getD 0#usize) := by
  simp [callback,found]

end LinkReference.Archive
