import StubBytes

/-! Write little-endian 32-bit fields into a slice and read them back. The
generated `ByteOrder::put_at` differs only in its namespace between crates, so
these lemmas speak about the standard library calls in its body. -/
open Aeneas Aeneas.Std Result
namespace LeFields

/-- The little-endian word at byte `k`. -/
def word (l : List Std.U8) (k : Nat) : Nat := Stub.unsigned ((l.drop k).take 4)

def bytes (v : Std.U32) : Slice Std.U8 := Array.to_slice (core.num.U32.to_le_bytes v)

theorem bytes_val (v : Std.U32) : (bytes v).val = v.bv.toLEBytes.map (@UScalar.mk .U8) := by
  simp [bytes,Array.to_slice,core.num.U32.to_le_bytes]

theorem bytes_length (v : Std.U32) : (bytes v).val.length = 4 := by
  rw [bytes_val]; simp

theorem bytes_value (v : Std.U32) : Stub.unsigned (bytes v).val = v.val := by
  rw [bytes_val,← Stub.little]
  have same : (v.bv.toLEBytes.map (@UScalar.mk .U8)).map Std.U8.bv = v.bv.toLEBytes := by
    rw [List.map_map]; exact List.map_id _
  rw [same,BitVec.fromLEBytes_toLEBytes (by decide)]
  simp

/-- Store the four bytes of `v` at `k`. -/
def set (l : List Std.U8) (k : Nat) (v : Std.U32) : List Std.U8 := l.setSlice! k (bytes v).val

theorem set_length (l : List Std.U8) (k : Nat) (v : Std.U32) : (set l k v).length = l.length := by
  simp [set]

private theorem split (l : List Std.U8) (k : Nat) (v : Std.U32) (room : k + 4 ≤ l.length) :
    set l k v = l.take k ++ (bytes v).val ++ l.drop (k + 4) := by
  have four := bytes_length v
  have fits : min (bytes v).val.length (l.length - k) = 4 := by omega
  simp only [set,List.setSlice!,fits]
  rw [List.take_of_length_le (l := (bytes v).val) (by omega)]

theorem word_self (l : List Std.U8) (k : Nat) (v : Std.U32) (room : k + 4 ≤ l.length) :
    word (set l k v) k = v.val := by
  have four := bytes_length v
  rw [word,split l k v room,List.append_assoc,List.drop_append_of_le_length (by simp; omega),
    List.drop_eq_nil_of_le (by simp),List.nil_append,List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega),bytes_value]

theorem word_other (l : List Std.U8) (j k : Nat) (v : Std.U32) (room : j + 4 ≤ l.length)
    (apart : k + 4 ≤ j ∨ j + 4 ≤ k) : word (set l j v) k = word l k := by
  have four := bytes_length v
  unfold word
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take,List.getElem?_drop]
  split_ifs with h
  · rw [split l j v room]
    rcases apart with a | a
    · rw [List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt (by omega)]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega
  · rfl

theorem set_other (l : List Std.U8) (j i : Nat) (v : Std.U32) (room : j + 4 ≤ l.length)
    (apart : i < j ∨ j + 4 ≤ i) : (set l j v)[i]? = l[i]? := by
  have four := bytes_length v
  rw [split l j v room]
  rcases apart with a | a
  · rw [List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt (by omega)]
  · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
    congr 1; simp; omega

/-- What `ByteOrder::put_at` does once its trait arguments are known. -/
theorem put (out : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ out.val.length) :
    ∃ n a back r, k + 4#usize = ok n ∧ Std.Usize.wrapping_add k 4#usize = n ∧
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out
        {start := k, «end» := n} = ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a (bytes v) = ok (bytes v) ∧
      back (bytes v) = r ∧ r.val = set out.val k.val v := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  obtain ⟨n,add,wadd,is⟩ := Straight.plusSize k 4#usize (by change k.val + 4 ≤ _; omega)
  have is' : n.val = k.val + 4 := is
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨k,n⟩ out
      (by change k.val ≤ n.val; omega) (by change n.val ≤ out.val.length; omega))
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 a (bytes v) (by
    change a.val.length = (bytes v).val.length
    have : a.val.length = n.val - k.val := len
    rw [bytes_length]; omega))
  subst same
  exact ⟨n,a,back,_,add,wadd,cut,copy,rfl,by rw [put,Slice.setSlice!_val]; rfl⟩

end LeFields
