import LinkBatchCollected

/-! State the two identity assumptions on the selected spellings. Keys
are unique among names in the partition. Unkeyed names in a shard are
distinguished by confirmation hash and full byte length. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3000000

def spellings (r : Request) (j : Job) := (activeRows r j).map fun x => x.spelling.bytes

namespace NameData

def Keyed (d : NameData) (n : Std.Usize) (bs : List Nat) :=
  0 < bs.length ∧ 0 < (d.key bs).val ∧ (d.key bs).val ≤ n.val

structure Faithful (d : NameData) (n : Std.Usize) (r : Request) (j : Job) : Prop where
  fresh : ∀ x ∈ activeRows r j, d.Fresh n x
  keys : ∀ x ∈ spellings r j, ∀ y ∈ spellings r j, d.Keyed n x → d.Keyed n y →
    d.key x = d.key y → x = y
  extras : ∀ x ∈ spellings r j, ∀ y ∈ spellings r j, ¬d.Keyed n x → ¬d.Keyed n y →
    Keys.shardIndex (d.hash x) = Keys.shardIndex (d.hash y) →
    d.confirm x = d.confirm y → x.length = y.length → x = y

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {x y : List Nat}

theorem Faithful.length (faith : d.Faithful n r j) (mem : x ∈ spellings r j) :
    x.length < 2^32 := by
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
  exact (faith.fresh a h).1

theorem Faithful.key_value (faith : d.Faithful n r j) (mem : x ∈ spellings r j) (key : d.Keyed n x) :
    (UScalar.cast .U32 (d.key x)).val = (d.key x).val := by
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨len,pos,high⟩ := key
  have small := ((faith.fresh a h).2 (by omega) len).1
  rw [UScalar.cast_val_eq,UScalarTy.U32_numBits_eq,Nat.mod_eq_of_lt (by omega)]

theorem Faithful.separates (faith : d.Faithful n r j) (a : x ∈ spellings r j)
    (b : y ∈ spellings r j) (eq : d.route n x = d.route n y) : x = y := by
  rw [route,route,Keys.Label.mk.injEq] at eq
  obtain ⟨shard,same⟩ := eq
  unfold symbol at same
  split at same <;> split at same <;> try contradiction
  · rename_i left right
    have u : ¬d.Keyed n x := by unfold Keyed; omega
    have v : ¬d.Keyed n y := by unfold Keyed; omega
    have stampEq := Keys.Name.extra.inj same
    apply faith.extras _ a _ b u v shard (congrArg Keys.Stamp.confirm stampEq)
    have len : (Keys.narrow x.length).val = (Keys.narrow y.length).val :=
      congrArg (fun s => s.length.val) stampEq
    rwa [Keys.narrow_val (faith.length a),Keys.narrow_val (faith.length b)] at len
  · have u : d.Keyed n x := by unfold Keyed; omega
    have v : d.Keyed n y := by unfold Keyed; omega
    apply faith.keys _ a _ b u v
    have keyEq := congrArg UScalar.val (Keys.Name.key.inj same)
    rw [faith.key_value a u,faith.key_value b v] at keyEq
    exact UScalar.eq_of_val_eq keyEq

theorem Faithful.permutation (faith : d.Faithful n r j) :
    (occurrenceLabels d n r j).dedup.Perm ((spellings r j).dedup.map (d.route n)) := by
  have same : occurrenceLabels d n r j = (spellings r j).map (d.route n) := by
    simp [occurrenceLabels,spellings,Function.comp_def]
  have distinct : ((spellings r j).dedup.map (d.route n)).Nodup := by
    apply List.Nodup.map_on _ (List.nodup_dedup _)
    exact fun _ a _ b => faith.separates (List.mem_dedup.mp a) (List.mem_dedup.mp b)
  rw [List.perm_ext_iff_of_nodup (List.nodup_dedup _) distinct]
  intro q
  simp [same]

theorem Faithful.count (faith : d.Faithful n r j) :
    (occurrenceLabels d n r j).dedup.length = (spellings r j).dedup.length :=
  faith.permutation.length_eq.trans (List.length_map ..)

end NameData
end LinkReference.Batch
