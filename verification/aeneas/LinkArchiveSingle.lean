import LinkArchiveState
import LinkArchiveFill
import LinkArchiveShards

/-! The direct builder uses one shard, with exactly one metadata
position per definition. Routing can discard the low four hash bits.
The Bloom filter and the physical query both see the original hash. -/
open Aeneas Aeneas.Std Result ArchiveProbe LinkResolve
namespace LinkReference.Archive
set_option maxHeartbeats 3600000

def baseHash (h : Std.U64) : Std.U64 := ⟨BitVec.ofNat 64 (h.val / 16 * 16)⟩
def Hashes.single (g : Hashes) : Hashes := { g with hash := fun bs => baseHash (g.hash bs) }

theorem base_value (h : Std.U64) : (baseHash h).val = h.val / 16 * 16 := by
  change (BitVec.ofNat 64 _).toNat = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
  have bound : h.val < 2^64 := h.hmax
  omega

theorem single_route (h : Std.U64) :
    Keys.shardIndex (baseHash h) = 0 ∧ bit (baseHash h) = bit h := by
  rw [Keys.shardIndex,bit,bit,base_value]
  omega

theorem single_query (g : Hashes) (bs : List Nat) :
    (g.single.route bs).shard = 0 ∧ bit (g.single.route bs).hash = bit (g.route bs).hash :=
  single_route (g.hash bs)

private theorem word_single (k : Nat) (hs : List Std.U64) : word k (hs.map baseHash) = word k hs := by
  induction hs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,word,(single_route x).2,ih]

variable {i : Input} {g : Hashes} {flags : Flags} {n : Std.Usize}

theorem same_filter (i : Input) (g : Hashes) (flags : Flags) :
    bloom (fromInput i g flags).hashes = bloom (fromInput i g.single flags).hashes := by
  have map : (fromInput i g.single flags).hashes = (fromInput i g flags).hashes.map baseHash := by
    simp [fromInput,Catalog.hashes,List.map_map,Function.comp_def,Hashes.query,Hashes.route,Hashes.single]
  rw [map]
  unfold bloom
  simp only [word_single]

theorem direct_fit (small : (providers i).length < 16384) (g : Hashes) (flags : Flags) :
    (fromInput i g.single flags).Fits := by
  apply Catalog.sufficient
  simp only [Catalog.Room,fromInput,List.length_map,Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega

theorem direct_slot (fit : (fromInput i g.single flags).Fits) {k : Nat}
    (hit : (fromInput i g.single flags).id g.single k = some n) :
    n.val ≤ (providers i).length := by
  let t := fromInput i g.single flags
  obtain ⟨_,present,eq⟩ := assigned hit
  have val := fit.value present
  have mem := of_decide_eq_true (Bool.and_eq_true_iff.mp present).2
  rw [← eq,val,Catalog.position]
  have shard : (g.single.query k).shard = 0 := (single_query g _).1
  have first : t.start 0 = 0 := by simp [Catalog.start,Keys.boundary,Keys.extent]
  rw [shard,first,Nat.zero_add]
  rw [shard] at mem
  have pos := List.idxOf_lt_length_of_mem mem
  have count : t.routes.length = (providers i).length := List.length_map (g.single.query)
  exact (pos.trans_le ((t.occupied 0).trans (t.records_le 0))).trans_eq count

end LinkReference.Archive
