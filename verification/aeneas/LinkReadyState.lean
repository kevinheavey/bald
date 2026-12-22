import LinkReadyWord

/-! The initialized count is the number of distinct visits. A
first visit increments it safely, even at the host-size limit.
The final count reaches the region length exactly at coverage. -/
open Aeneas Aeneas.Std Result KeyNumbers.bald_resolve_shard_state
namespace LinkReference.Ready
set_option maxHeartbeats 3100000

structure Tracks (n : Nat) (seen : List Nat) (z : InitializedGlobals) : Prop where
  len : z.words.val.length = span n
  count : z.count.val = seen.length
  bits : ∀ i, On z i ↔ i ∈ seen
  unique : seen.Nodup
  indices : seen ⊆ List.range n

variable {n : Nat} {seen : List Nat} {z : InitializedGlobals} {id : Std.U32}

theorem start (size : Std.Usize) :
    ∃ z, InitializedGlobals.impl.new size = ok z ∧ Tracks size.val [] z := by
  obtain ⟨z,call,len,count,zero⟩ := clear size
  exact ⟨z,call,len,count,fun i => by simp [zero i],.nil,List.nil_subset _⟩

theorem Tracks.query (h : Tracks n seen z) (lt : id.val < n) :
    InitializedGlobals.impl.missing z id = ok (decide (id.val ∉ seen)) := by
  obtain ⟨b,call,iff⟩ := missing h.len lt
  rw [call]
  exact congrArg ok (Bool.eq_iff_iff.mpr (by rw [iff,h.bits,decide_eq_true_eq]))

theorem Tracks.first (h : Tracks n seen z) (space : n ≤ Std.Usize.max)
    (lt : id.val < n) (fresh : id.val ∉ seen) :
    ∃ after, InitializedGlobals.impl.mark z id = ok after ∧ Tracks n (id.val::seen) after := by
  have unique := List.nodup_cons.mpr ⟨fresh,h.unique⟩
  have indices : id.val::seen ⊆ List.range n :=
    List.cons_subset.mpr ⟨List.mem_range.mpr lt,h.indices⟩
  have room := unique.length_le_of_subset indices
  rw [List.length_cons,List.length_range] at room
  obtain ⟨after,call,len,count,bits⟩ := mark h.len lt (by rw [h.count]; omega)
  refine ⟨after,call,len,by rw [count,h.count,List.length_cons],?_,unique,indices⟩
  intro j
  rw [bits,h.bits,List.mem_cons,or_comm]

theorem Tracks.full (h : Tracks n seen z) :
    InitializedGlobals.impl.count z = ok z.count ∧
      (z.count.val = n ↔ ∀ i < n, i ∈ seen) := by
  refine ⟨rfl,?_⟩
  rw [h.count]
  constructor
  · intro eq i lt
    by_contra fresh
    have unique := List.nodup_cons.mpr ⟨fresh,h.unique⟩
    have indices : i::seen ⊆ List.range n :=
      List.cons_subset.mpr ⟨List.mem_range.mpr lt,h.indices⟩
    have := unique.length_le_of_subset indices
    rw [List.length_cons,List.length_range] at this
    omega
  · intro all
    have perm : seen.Perm (List.range n) :=
      (List.perm_ext_iff_of_nodup h.unique List.nodup_range).mpr
        (fun i => ⟨fun mem => h.indices mem,fun mem => all i (List.mem_range.mp mem)⟩)
    exact perm.length_eq.trans List.length_range

end LinkReference.Ready
