import LinkArchiveBuild

/-! Compute the key from the routed records. Distinct spellings
can share a filter bit, a shard or a confirmation value. The
calculation below does not require a collision hypothesis. -/
open Aeneas Aeneas.Std Result ArchiveProbe
namespace LinkReference.Archive
set_option maxHeartbeats 3600000

def Route.shard (r : Route) := Keys.shardIndex r.hash
def Route.len (r : Route) := UScalar.cast .Usize r.stamp.length

theorem Route.small (r : Route) : r.shard < 16 := Nat.mod_lt _ (by decide)

namespace Catalog

def admits (t : Catalog) (r : Route) := t.hashes.any (fun h => bit h == bit r.hash)

def present (t : Catalog) (r : Route) : Bool :=
  t.admits r && decide (r.stamp ∈ t.names r.shard)

def result (t : Catalog) (r : Route) : Option Std.Usize :=
  if t.present r then some (Keys.hostIndex (t.position r.shard r.stamp + 1)) else none

def candidate (t : Catalog) (r : Route) := (t.result r).getD 0#usize

variable {t : Catalog} {table : LazyTable} {r : Route} {i : Nat} {s : Keys.Stamp}

theorem admission (t : Catalog) (r : Route) :
    t.admits r = true ↔ ∃ h ∈ t.hashes, bit h = bit r.hash := by simp [admits]

theorem registered (mem : r ∈ t.routes) : t.present r = true := by
  have accept := (admission t r).mpr ⟨r.hash,List.mem_map.mpr ⟨r,mem,rfl⟩,rfl⟩
  have hit : r.stamp ∈ t.names r.shard := appears.mpr ⟨r,mem,rfl,rfl⟩
  simp [present,accept,hit]

theorem compare (t : Catalog) (i : Nat) (s : Keys.Stamp) (r : Route) :
    matchesName r.stamp.confirm r.len (t.pack i s) ↔ s = r.stamp := by
  rw [matchesName,decide_eq_true_eq,Route.len,Keys.wide]
  change s.confirm = r.stamp.confirm ∧ s.length.val = r.stamp.length.val ↔ _
  constructor
  · rintro ⟨a,b⟩
    have eq : s.length = r.stamp.length := UScalar.eq_of_val_eq b
    obtain ⟨c,len⟩ := s
    obtain ⟨_,⟨_,_⟩⟩ := r
    simp_all
  · rintro rfl
    exact ⟨rfl,rfl⟩

theorem Fits.value (fit : t.Fits) (has : t.present r = true) :
    (t.candidate r).val = t.position r.shard r.stamp + 1 := by
  have mem : r.stamp ∈ t.names r.shard := of_decide_eq_true (Bool.and_eq_true_iff.mp has).2
  have bound := (fit.inside r.small mem).2.2
  have space := fit.packed
  simp only [candidate,result,has,ite_true,Option.getD_some]
  exact Keys.host_index (by omega)

theorem Fits.positive (fit : t.Fits) (r : Route) :
    0 < (t.candidate r).val ↔ t.present r = true := by
  cases eq : t.present r with
  | true => simp [fit.value eq]
  | false => simp [candidate,result,eq]

theorem Fits.read_at (fit : t.Fits) (r : Route) (h : Std.U64) (same : bit h = bit r.hash)
    (marked : table.bloom = bloom t.hashes) {shard : Shard}
    (place : table.shards.val[(index table.shard_mask h).val]? = some shard)
    (data : Covers shard (t.stored r.shard)) :
    LazyTable.Insts.Bald_resolve_namesKeyProbe.key table h r.stamp.confirm r.len =
      ok (t.result r) := by
  obtain ⟨b,filter,bits⟩ := may_contain marked h
  rw [same] at bits
  have bitEq : b = t.admits r := Bool.eq_iff_iff.mpr (bits.trans (admission t r).symm)
  have call := entry place filter r.stamp.confirm r.len
  cases b with
  | false =>
    have absent : t.result r = none := by simp [result,present,← bitEq]
    rw [absent]
    exact extracted none (by simpa using call)
  | true =>
    have ok := extracted ((shard.candidates r.stamp.confirm).find?
      (matchesName r.stamp.confirm r.len)) (by simpa using call)
    rw [ok]
    congr 1
    apply bucket data
    · intro e mem same
      obtain ⟨s,has,rfl⟩ := List.mem_map.mp mem
      have eq := (compare t _ s r).mp same
      subst s
      have full : t.present r = true := by simp [present,← bitEq,has]
      have val := (fit.allocated r.small has).2
      have sameNumber : t.candidate r = number (t.pack r.shard r.stamp) :=
        UScalar.eq_of_val_eq ((fit.value full).trans val.symm)
      rw [← sameNumber]
      simp [candidate,result,full]
    · intro ne
      have has : r.stamp ∈ t.names r.shard := by
        by_contra miss
        simp [result,present,miss] at ne
      exact ⟨_,List.mem_map.mpr ⟨_,has,rfl⟩,(compare _ _ _ _).mpr rfl⟩

theorem Fits.read (fit : t.Fits) (built : t.Built table) (r : Route) :
    LazyTable.Insts.Bald_resolve_namesKeyProbe.key table r.hash r.stamp.confirm r.len =
      ok (t.result r) := by
  obtain ⟨shard,hit,data⟩ := built.stores _ r.small
  have place : table.shards.val[(index table.shard_mask r.hash).val]? = some shard := by
    rw [built.mask,partitioned]
    exact hit
  exact fit.read_at r r.hash rfl built.bits place data

theorem Fits.callback (fit : t.Fits) (built : t.Built table) (r : Route) :
    Archive.callback (some table) r.hash r.stamp.confirm r.len () = ok (t.candidate r) :=
  callback_key (fit.read built r)

end Catalog
end LinkReference.Archive
