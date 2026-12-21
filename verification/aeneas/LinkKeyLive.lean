import LinkKeyItems

/-! The final global array has one slot per distinct collected label.
Its order may differ from file order, but its contents are a permutation
of the labels with duplicates removed. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 3000000

variable {ss : List Shard} {qs : List Label} {xs : List Std.U8} {is : List Nat}
    {n : Std.Usize} {ns : Widths} {rows : List Row}

theorem listed (valid : ∀ s ∈ ss, s.Representable) (start : Nat)
    {q : Label} (mem : q ∈ sequence start ss) :
    ∃ i s, ss[i]? = some s ∧ q.shard = start+i ∧ s.Occurs q.symbol := by
  induction ss generalizing start with
  | nil => contradiction
  | cons s ss ih =>
    rw [sequence] at mem
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp valid
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨x,inList,rfl⟩ := List.mem_map.mp left
      exact ⟨0,s,rfl,rfl,(s.occurs_iff ok x).mp inList⟩
    · obtain ⟨j,v,get,eq,hit⟩ := ih rest _ right
      exact ⟨j+1,v,get,by omega,hit⟩

theorem unique_sequence (valid : ∀ s ∈ ss, s.Representable) (start : Nat) :
    (sequence start ss).Nodup := by
  induction ss generalizing start with
  | nil => exact List.nodup_nil
  | cons s ss ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp valid
    rw [sequence,List.nodup_append]
    refine ⟨List.Nodup.map (fun _ _ eq => (Label.mk.inj eq).2) (Shard.distinct_items ok),
      ih rest _,?_⟩
    intro a ha b hb eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,_,shard,_⟩ := listed rest _ hb
    have same : start = b.shard := congrArg Label.shard eq
    omega

theorem in_sequence (valid : ∀ s ∈ ss, s.Representable) (q : Label) :
    q ∈ sequence 0 ss ↔ Admits ss q := by
  constructor
  · intro mem
    obtain ⟨i,s,read,eq,hit⟩ := listed valid _ mem
    exact ⟨s,by rw [eq,Nat.zero_add,read],hit⟩
  · rintro ⟨s,read,hit⟩
    have get := item read hit 0
    rw [Nat.zero_add] at get
    exact List.mem_of_getElem? get

theorem live (read : gather n rows = ok qs) (order : is.Perm (touched qs))
    (run : Marks is (List.replicate n.val 0#u8) xs) (homes : ∀ q ∈ qs, Home ns q) :
    (sequence 0 ((plan xs qs ns).map Work.shard)).Perm qs.dedup := by
  have valid : ∀ s ∈ (plan xs qs ns).map Work.shard, s.Representable :=
    fun _ mem => representable read order run mem
  rw [List.perm_ext_iff_of_nodup (unique_sequence valid _) (List.nodup_dedup _)]
  intro q
  rw [in_sequence valid,coverage read order run homes,List.mem_dedup]

theorem exact_count (read : gather n rows = ok qs) (order : is.Perm (touched qs))
    (run : Marks is (List.replicate n.val 0#u8) xs) (homes : ∀ q ∈ qs, Home ns q) :
    capacity ((plan xs qs ns).map Work.shard) = qs.dedup.length := by
  rw [← sequence_length 0]
  exact (live read order run homes).length_eq

end LinkReference.Keys
