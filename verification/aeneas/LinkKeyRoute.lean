import LinkKeyGathered

/-! A physical row takes its shard from the route hash and its candidate
key from the retained entry or table lookup. The same calculation works
on either supported host width. -/
open Aeneas Aeneas.Std Result KeyNumbers.bald_resolve_types
namespace LinkReference.Keys
set_option maxHeartbeats 2800000

def shardIndex (h : Std.U64) := h.val % 16

theorem routed (h : Std.U64) :
    ∃ i, shard_of_hash h = ok i ∧ i.val = shardIndex h ∧ i.val < 16 := by
  obtain ⟨mask,sub,eq,_⟩ := returned (UScalar.sub_spec (x := NSHARDS) (y := 1#usize) (by simp [NSHARDS]))
  refine ⟨UScalar.cast .Usize h &&& mask,?_,?_⟩
  · rw [shard_of_hash,lift,bind_ok]
    simp only [bothIndex sub,bind_ok]
  have low : ((UScalar.cast .Usize h) &&& mask).val = shardIndex h := by
    rw [UScalar.val_and,eq]
    simp only [NSHARDS, UScalar.ofNatCore_val_eq]
    change (UScalar.cast .Usize h).val &&& (2^4-1) = h.val % (2^4)
    rw [Nat.and_two_pow_sub_one_eq_mod,UScalar.cast_val_eq,UScalarTy.Usize_numBits_eq,
      Nat.mod_mod_of_dvd]
    rcases System.Platform.numBits_eq with b | b <;> rw [b] <;> decide
  exact ⟨low,low ▸ Nat.mod_lt _ (by decide)⟩

def Retains (ks : Retained) (i k : Std.Usize) : Prop :=
  ∀ xs, ks = some xs → ∃ bits, xs.val[i.val]? = some bits ∧
    (bits.val / 4 = 0 ∨ bits.val / 4 = k.val)

theorem candidate_ok {ks : Retained} {i k : Std.Usize} {probe : Probe}
    (lookup : probe () = ok k) (same : Retains ks i k) :
    candidate ks i probe = ok k := by
  cases ks with
  | none => exact lookup
  | some xs =>
    obtain ⟨bits,hit,zero | key⟩ := same xs rfl
    · simp [candidate,hit,zero,lookup]
    · by_cases empty : k.val = 0
      · simp [candidate,hit,key,empty,lookup]
      · exact retained hit key (Nat.pos_of_ne_zero empty) probe

def hitFor (n : Std.Usize) (s : Stamp) (k : Std.Usize) : Option (Nat × Std.U32) :=
  if s.length.val = 0 ∨ k.val = 0 ∨ n.val < k.val then none
  else some (k.val-1,UScalar.cast .U32 k)

theorem hit_for (n : Std.Usize) (r : Row) (k : Std.Usize) (lookup : r.probe () = ok k)
    (valid : 0 < n.val → 0 < r.stamp.length.val → k.val < 2^31 ∧ Retains r.retained r.index k) :
    visit n r = ok (hitFor n r.stamp k) := by
  have vals : (bank n).val = List.range n.val := by simp [bank]
  rw [visit,choice,choose,wide,vals,List.length_range]
  by_cases empty : r.stamp.length.val = 0
  · simp [empty,hitFor]
  by_cases zero : n.val = 0
  · by_cases none : k.val = 0
    · simp [zero,none,hitFor]
    · simp [zero,hitFor,Nat.pos_of_ne_zero none]
  obtain ⟨small,same⟩ := valid (by omega) (by omega)
  rw [ite_eq_right (not_or_intro empty zero),candidate_ok lookup same,bind_ok,
    accept,ite_eq_left small,vals,hitFor]
  by_cases missing : k.val = 0
  · simp [missing]
  by_cases beyond : n.val < k.val
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]
    simp [beyond,missing]
  · rw [List.getElem?_range (by omega)]
    simp [empty,missing,beyond]

end LinkReference.Keys
