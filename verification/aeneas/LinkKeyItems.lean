import LinkKeyRanges
import LinkKeyInverse

/-! The inverse list has exactly one entry for each live key and each
distinct unkeyed comparison. No marked position can wrap the global
key index, since it came from a successful lookup. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 3100000

theorem present_iff {bs : List Bool} {i : Nat} :
    i ∈ presentIndices bs ↔ bs[i]? = some true := by
  rw [presentIndices,List.mem_filter,List.mem_range,List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨lt,h⟩
    rw [List.getElem?_eq_getElem lt] at h ⊢
    exact congrArg some h
  · intro h
    exact ⟨(List.getElem?_eq_some_iff.mp h).1,by simp [h]⟩

def Shard.Representable (s : Shard) :=
  ∀ i ∈ presentIndices (cells s.groups.val), s.origin*64 + i + 1 < 2^31

variable {s : Shard} {qs : List Label} {xs : List Std.U8} {is : List Nat}
    {n : Std.Usize} {ns : Widths} {rows : List Row}

theorem representable (read : gather n rows = ok qs) (order : is.Perm (touched qs))
    (run : Marks is (List.replicate n.val 0#u8) xs)
    (mem : s ∈ (plan xs qs ns).map Work.shard) : s.Representable := by
  obtain ⟨w,win,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,m,_,rfl⟩ := plan_member win
  simp only [Shard.Representable,makeWork]
  intro j h
  have on := present_iff.mp h
  have bound := (List.getElem?_eq_some_iff.mp on).1
  rw [cell_length,groups_length] at bound
  have touch := (present_at order run bound).mp on
  obtain ⟨⟨idx,x⟩,row,cell⟩ := List.mem_filterMap.mp touch
  have valid := legal read _ row
  cases x with
  | extra => contradiction
  | key k =>
    have val : k.val-1 = boundary ns i*64+j := Option.some.inj cell
    have small : k.val < 2^31 := valid.2.2
    omega

theorem Shard.distinct_items (h : s.Representable) : s.items.Nodup := by
  rw [items,List.nodup_append]
  refine ⟨?_,?_,?_⟩
  · apply List.Nodup.map_on _ (List.nodup_range.filter _)
    intro i hi j hj eq
    have le := h i hi
    have ge := h j hj
    have same := congrArg UScalar.val (Name.key.inj eq)
    rw [narrow_val (by omega),narrow_val (by omega)] at same
    omega
  · exact List.Nodup.map (fun _ _ eq => Name.extra.inj eq) (Extra.unique s.extras List.nodup_nil)
  · intro x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    simp

theorem Shard.occurs_iff (h : s.Representable) (x : Name) : x ∈ s.items ↔ s.Occurs x := by
  refine ⟨?_,fun occ => List.mem_of_getElem? (Shard.at_ordinal occ)⟩
  intro mem
  rcases List.mem_append.mp mem with keyed | unkeyed
  · obtain ⟨i,active,rfl⟩ := List.mem_map.mp keyed
    have bound := h i active
    have bit := present_iff.mp active
    have lt := (List.getElem?_eq_some_iff.mp bit).1
    simp only [Occurs,Covers,slot,wide,narrow_val (show s.origin*64+i+1 < 2^32 by omega)]
    exact ⟨bound,⟨by omega,by omega⟩,by simpa using bit⟩
  · obtain ⟨stamp,hit,rfl⟩ := List.mem_map.mp unkeyed
    rw [names,Extra.names,Extra.member] at hit
    simpa [Occurs] using hit

end LinkReference.Keys
