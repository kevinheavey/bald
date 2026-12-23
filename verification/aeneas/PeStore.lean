import PeBytes

/-! Stores into a buffer. A field keeps its bytes until a store overlaps it. -/
open Aeneas Aeneas.Std Result
namespace PeStore
open PeBytes (raw)

/-- The `n` elements from `k` on. -/
def part (l : List α) (k n : Nat) : List α := (l.drop k).take n

/-- Put `x` at byte `k`. -/
def store (l : List α) (k : Nat) (x : List α) : List α := l.take k ++ x ++ l.drop (k+x.length)

theorem store_length {l : List α} {k : Nat} {x : List α} (room : k+x.length ≤ l.length) :
    (store l k x).length = l.length := by simp [store]; omega

theorem store_get {l : List α} {k : Nat} {x : List α} (room : k+x.length ≤ l.length) (i : Nat) :
    (store l k x)[i]? = if k ≤ i ∧ i < k+x.length then x[i-k]? else l[i]? := by
  unfold store
  have t : (l.take k).length = k := by simp; omega
  split_ifs with h
  · rw [List.append_assoc,List.getElem?_append_right (by omega),t,List.getElem?_append_left (by omega)]
  · by_cases low : i < k
    · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt low]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega

theorem field_get (l : List α) (k n i : Nat) :
    (part l k n)[i]? = if i < n then l[k+i]? else none := by
  simp only [part,List.getElem?_take,List.getElem?_drop]

theorem field_length {l : List α} {k n : Nat} (room : k+n ≤ l.length) : (part l k n).length = n := by
  simp [part]; omega

theorem field_self {l : List α} {k : Nat} {x : List α} (room : k+x.length ≤ l.length) :
    part (store l k x) k x.length = x := by
  apply List.ext_getElem?
  intro i
  rw [field_get]
  split_ifs with h
  · rw [store_get room,ite_eq_left (by omega)]; congr 1; omega
  · exact (List.getElem?_eq_none (by omega)).symm

theorem field_apart {l : List α} {j k n : Nat} {x : List α} (room : j+x.length ≤ l.length)
    (apart : j+x.length ≤ k ∨ k+n ≤ j) : part (store l j x) k n = part l k n := by
  apply List.ext_getElem?
  intro i
  rw [field_get,field_get]
  split_ifs with h
  · rw [store_get room,ite_eq_right (by omega)]
  · rfl

theorem field_join (l : List α) (k a b : Nat) :
    part l k (a+b) = part l k a ++ part l (k+a) b := by
  simp only [part,List.take_add,List.drop_drop]

theorem field_zeros (z : α) (n k w : Nat) (room : k+w ≤ n) :
    part (List.replicate n z) k w = List.replicate w z := by
  simp only [part,List.drop_replicate,List.take_replicate]; congr 1; omega

private theorem same (l : List Std.U8) (k : Nat) (x : List Std.U8) (room : k+x.length ≤ l.length) :
    l.setSlice! k x = store l k x := by
  have fits : min x.length (l.length-k) = x.length := by omega
  simp only [List.setSlice!,fits,store,List.take_length]

theorem raw_store (l : List Std.U8) (k : Nat) (x : List Std.U8) :
    raw (store l k x) = store (raw l) k (raw x) := by
  simp [store,raw]

/-- What copying into the range from `k` to `n` does. -/
theorem copy (out x : Slice Std.U8) (k n : Std.Usize) (is : n.val = k.val+x.val.length)
    (room : k.val+x.val.length ≤ out.val.length) :
    ∃ a back r, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
        {start := k, «end» := n} = ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a x = ok x ∧
      back x = r ∧ raw r.val = store (raw out.val) k.val (raw x.val) := by
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨k,n⟩ out
      (by change k.val ≤ n.val; omega) (by change n.val ≤ out.val.length; omega))
  obtain ⟨c,copy,eq⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 a x (by
    change a.val.length = x.val.length
    have : a.val.length = n.val - k.val := len
    omega))
  subst eq
  exact ⟨a,back,_,cut,copy,rfl,by
    rw [put,Slice.setSlice!_val,same _ _ _ room,raw_store]⟩

/-- What clearing the range from `k` to `n` does. -/
theorem fill (out : Slice Std.U8) (k n : Std.Usize) (w : Nat) (is : n.val = k.val+w) (room : k.val+w ≤ out.val.length) :
    ∃ a back z r, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
        {start := k, «end» := n} = ok (a,back) ∧
      core.slice.Slice.fill core.clone.CloneU8 a 0#u8 = ok z ∧
      back z = r ∧ raw r.val = store (raw out.val) k.val (List.replicate w 0) := by
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨k,n⟩ out
      (by change k.val ≤ n.val; omega) (by change n.val ≤ out.val.length; omega))
  obtain ⟨z,clear,_,are⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 a 0#u8 (by
    simp))
  have wide : a.length = w := by
    have : a.length = n.val - k.val := len
    omega
  rw [wide] at are
  refine ⟨a,back,z,_,cut,clear,rfl,?_⟩
  rw [put,Slice.setSlice!_val,are,same _ _ _ (by simp; omega),raw_store]
  congr 1
  simp [raw]

/-- `k + w` as the checked and the wrapping translation compute it. -/
theorem after (out : Slice Std.U8) (k w : Std.Usize) (room : k.val+w.val ≤ out.val.length) :
    ∃ n, k + w = ok n ∧ Std.Usize.wrapping_add k w = n ∧ n.val = k.val+w.val :=
  Straight.plusSize k w (by have : out.val.length ≤ Std.Usize.max := out.property; omega)

end PeStore
