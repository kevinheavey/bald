import LeFields
import MachoIncrSlotsState

/-! Rows of 16 bytes, which hold the runs of slots and of selectors in a patch's record. -/
open Aeneas Aeneas.Std Result
namespace MachoSlotRuns
set_option linter.unusedSimpArgs false

abbrev Octets := List Std.U8

/-- The rows of 16 bytes. -/
def rows (l : Octets) : List Octets :=
  if l.length < 16 then [] else l.take 16 :: rows (l.drop 16)
termination_by l.length
decreasing_by simp; omega

theorem rows_short {l : Octets} (h : l.length < 16) : rows l = [] := by rw [rows,ite_eq_left h]

theorem rows_cons {a b : Octets} (h : a.length = 16) : rows (a ++ b) = a :: rows b := by
  rw [rows,ite_eq_right (by simp; omega),List.take_left' h,List.drop_left' h]

theorem rows_one {a : Octets} (h : a.length = 16) : rows a = [a] := by
  have := rows_cons (b := []) h
  rw [List.append_nil,rows_short (l := []) (by simp)] at this
  exact this

theorem rows_append {a b : Octets} : ∀ n, a.length = 16 * n → rows (a ++ b) = rows a ++ rows b
  | 0, h => by
    have : a = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [rows_short (l := [])]
  | n+1, h => by
    have first : (a.take 16).length = 16 := by rw [List.length_take]; omega
    have rest : (a.drop 16).length = 16 * n := by rw [List.length_drop]; omega
    have cut : a = a.take 16 ++ a.drop 16 := (List.take_append_drop 16 a).symm
    rw [cut,List.append_assoc,rows_cons first,rows_cons first,rows_append n rest,List.cons_append]

theorem rows_length (l : Octets) : (rows l).length = l.length / 16 := by
  induction h : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    subst h
    rw [rows]
    split_ifs with small
    · simp; omega
    · rw [List.length_cons,ih _ (by simp; omega) _ rfl,List.length_drop]; omega

theorem rows_size {l r : Octets} (h : r ∈ rows l) : r.length = 16 := by
  induction n : l.length using Nat.strongRecOn generalizing l with
  | ind n ih =>
    subst n
    rw [rows] at h
    split_ifs at h with small
    · simp at h
    · rcases List.mem_cons.mp h with rfl | h
      · simp; omega
      · exact ih _ (by simp; omega) h rfl

/-- The bytes `j..k` of a slice, copied into an array. -/
theorem piece (s : Slice Std.U8) (j k n : Std.Usize) (order : j.val + n.val = k.val) (le : k.val ≤ s.val.length) :
    ∃ (r : Slice Std.U8) (a : Std.Array Std.U8 n),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s {start := j, «end» := k} = ok r ∧
      core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 r = ok (.Ok a) ∧ a.val = Stub.field s.val j.val n.val := by
  obtain ⟨r,cut,part⟩ := Stub.middle s j k (by omega) le
  obtain ⟨a,copy,same⟩ := Stub.array (n := n) r (by rw [part,List.length_take,List.length_drop]; omega)
  exact ⟨r,a,cut,copy,by rw [same,part,Stub.field]; congr 1; omega⟩

theorem front (s : Slice Std.U8) (n : Std.Usize) (le : n.val ≤ s.val.length) :
    ∃ (r : Slice Std.U8) (a : Std.Array Std.U8 n),
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s {«end» := n} = ok r ∧
      core.array.TryFromArrayCopySlice.try_from n core.marker.CopyU8 r = ok (.Ok a) ∧ a.val = Stub.field s.val 0 n.val := by
  obtain ⟨r,cut,part⟩ := Stub.head s n le
  obtain ⟨a,copy,same⟩ := Stub.array (n := n) r (by rw [part,List.length_take]; omega)
  exact ⟨r,a,cut,copy,by rw [same,part,Stub.field,List.drop_zero]⟩

theorem field_left {a b : Octets} {i n : Nat} (h : i + n ≤ a.length) : Stub.field (a ++ b) i n = Stub.field a i n := by
  rw [Stub.field,Stub.field,List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp; omega)]

theorem field_right {a b : Octets} {i n : Nat} (h : a.length ≤ i) : Stub.field (a ++ b) i n = Stub.field b (i - a.length) n := by
  rw [Stub.field,Stub.field,List.drop_append,List.drop_eq_nil_of_le h,List.nil_append]

/-- Append the bytes of an integer to a vector. -/
theorem push (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (room : v.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ r, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok r ∧ r.val = v.val ++ s.val :=
  Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) room)

theorem bytes32 (v : Std.U32) : (Array.to_slice (core.num.U32.to_le_bytes v)).val.length = 4 ∧
    Stub.unsigned (Array.to_slice (core.num.U32.to_le_bytes v)).val = v.val :=
  ⟨by simp [Array.to_slice],by have := LeFields.value32 v; simpa [Array.to_slice] using this⟩

theorem bytes64 (v : Std.U64) : (Array.to_slice (core.num.U64.to_le_bytes v)).val.length = 8 ∧
    Stub.unsigned (Array.to_slice (core.num.U64.to_le_bytes v)).val = v.val :=
  ⟨by simp [Array.to_slice],by have := LeFields.value64 v; simpa [Array.to_slice] using this⟩

/-- Copy `data` over the bytes `j..k` of a vector. -/
theorem store (v : alloc.vec.Vec Std.U8) (data : Slice Std.U8) (j k : Std.Usize) (order : j.val + data.val.length = k.val)
    (le : k.val ≤ v.val.length) : ∃ s back,
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v {start := j, «end» := k} = ok (s,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s data = ok data ∧
      (back data).val = v.val.take j.val ++ (data.val ++ v.val.drop k.val) := by
  obtain ⟨⟨s,back⟩,cut,_,len,put⟩ := Straight.result (alloc.vec.Vec.index_mut_Range_spec v ⟨j,k⟩
    (by change j.val ≤ k.val; omega) (by change k.val ≤ v.val.length; omega))
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s data (by
    change s.val.length = data.val.length
    have : s.val.length = k.val - j.val := len
    omega))
  subst same
  refine ⟨s,back,cut,copy,?_⟩
  rw [put]
  change (Slice.setSlice! v.slice j.val c.val).val = _
  rw [Slice.setSlice!_val]
  change v.val.setSlice! j.val c.val = _
  have fits : min c.val.length (v.val.length - j.val) = c.val.length := by omega
  simp [List.setSlice!,fits,← order,List.append_assoc]

end MachoSlotRuns
