import LinkKeyIdentity

/-! Enumerate the names at global IDs directly from the input bytes
and first occurrences. This list makes no queries to the bitmap. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 3000000

def presentIndices (bs : List Bool) :=
  (List.range bs.length).filter (fun i => bs.getD i false)

theorem present_length (bs : List Bool) : (presentIndices bs).length = pop bs := by
  rw [presentIndices,pop_indices,List.take_length]

theorem present_index {bs : List Bool} {i : Nat} (on : bs[i]? = some true) :
    (presentIndices bs)[pop (bs.take i)]? = some i := by
  have inside := (List.getElem?_eq_some_iff.mp on).1
  have split : List.range bs.length = List.range i ++
      i :: (List.range (bs.length - (i+1))).map (i+1+·) := by
    have h := List.range_add (n := i+1) (m := bs.length - (i+1))
    rw [Nat.add_sub_of_le inside,List.range_succ,List.append_assoc] at h
    exact h
  rw [presentIndices,split,List.filter_append,← pop_indices,
    List.getElem?_append_right le_rfl,Nat.sub_self]
  simp [List.getD_eq_getElem?_getD,on]

def Shard.items (s : Shard) : List Name :=
  (presentIndices (cells s.groups.val)).map (fun i => .key (narrow (s.origin*64 + i+1))) ++
    s.names.map Name.extra

theorem Shard.items_length (s : Shard) : s.items.length = s.size := by
  simp [items,present_length,size,keys]

theorem Shard.at_ordinal {s : Shard} {x : Name} (occ : s.Occurs x) :
    s.items[s.ordinal x]? = some x := by
  cases x with
  | key k =>
    let key := UScalar.cast .Usize k
    have on : (cells s.groups.val)[slot s.origin key]? = some true := occ.2.2
    have low : s.origin * 64 < key.val := occ.2.1.1
    have val : key.val = k.val := wide k
    have idx : s.origin * 64 + slot s.origin key + 1 = k.val := by unfold slot; omega
    have small := pop_bound on
    rw [items,ordinal,dense,Nat.zero_add,List.getElem?_append_left
      (by rw [List.length_map,present_length]; exact small),List.getElem?_map,
      present_index on,Option.map_some]
    change some (Name.key (narrow (s.origin * 64 + slot s.origin key + 1))) = _
    rw [idx,show narrow k.val = k from UScalar.eq_of_val_eq (narrow_val k.bv.isLt)]
  | extra q =>
    have hit : q ∈ s.names := Extra.contains occ
    have inside := List.idxOf_lt_length_of_mem hit
    rw [items,ordinal,keys,List.getElem?_append_right (by
      rw [List.length_map,present_length]; omega),List.length_map,present_length,
      Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem inside,
      List.getElem_idxOf inside]
    rfl

def sequence : Nat → List Shard → List Label
  | _, [] => []
  | i, s :: ss => s.items.map (Label.mk i) ++ sequence (i+1) ss

theorem sequence_length (start : Nat) (ss : List Shard) :
    (sequence start ss).length = capacity ss := by
  induction ss generalizing start with
  | nil => rfl
  | cons s ss ih =>
    rw [sequence,List.length_append,List.length_map,Shard.items_length,ih]
    simp [capacity]

theorem item_at {ss : List Shard} {i : Nat} {s : Shard} {x : Name}
    {k : Nat} (hit : ss[i]? = some s) (atK : s.items[k]? = some x) (start : Nat) :
    (sequence start ss)[startOf ss i + k]? = some ⟨start+i,x⟩ := by
  induction ss generalizing i start with
  | nil => simp at hit
  | cons a ss ih =>
    cases i with
    | zero =>
      simp at hit
      subst a
      have zero : startOf (s :: ss) 0 = 0 := by simp [startOf,capacity]
      rw [sequence,zero,Nat.zero_add,List.getElem?_append_left
        (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp atK).1),
        List.getElem?_map,atK]
      rfl
    | succ i =>
      have next : startOf (a :: ss) (i+1) = a.size + startOf ss i := by
        simp [startOf,capacity]
      rw [sequence,next,Nat.add_assoc,List.getElem?_append_right
        (by rw [List.length_map,Shard.items_length]; omega),
        List.length_map,Shard.items_length,Nat.add_sub_cancel_left,ih hit]
      rw [show start + 1 + i = start + (i + 1) by omega]

theorem item {ss : List Shard} {i : Nat} {s : Shard} {x : Name}
    (hit : ss[i]? = some s) (occ : s.Occurs x) (start : Nat) :
    (sequence start ss)[startOf ss i + s.ordinal x]? = some ⟨start+i,x⟩ := by
  exact item_at hit (Shard.at_ordinal occ) start

theorem Allocated.read_label {ss : List Shard} {total : Std.U32} {bs : Bases} {t : Table}
    (h : Allocated ss total bs t) {q : Label} {x : Occurrence} {id : Std.U32}
    (route : Routed ss bs q x) (num : Numbered t x id) :
    (sequence 0 ss)[id.val]? = some q := by
  obtain ⟨s,i,hit,occ,ni,eq,_⟩ := h.number route
  have same : i = id := by simpa using (agreement ni).1.symm.trans (agreement num).1
  subst i
  rw [eq,item hit occ,Nat.zero_add]

end LinkReference.Keys
