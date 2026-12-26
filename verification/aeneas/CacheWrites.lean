import CacheFields

/-! What the shipped code stores in a cache, one field at a time. Each store replaces one part and leaves the others. -/
open Aeneas Aeneas.Std Result
namespace CacheWrites
open CacheImage CacheFields bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false

def le32 (v : Std.U32) : Bytes := (core.num.U32.to_le_bytes v).val
def le64 (v : Std.U64) : Bytes := (core.num.U64.to_le_bytes v).val
theorem le32_length (v : Std.U32) : (le32 v).length = 4 := by simp [le32]
theorem le64_length (v : Std.U64) : (le64 v).length = 8 := by simp [le64]
theorem le32_value (v : Std.U32) : Stub.unsigned (le32 v) = v.val := LeFields.value32 v
theorem le64_value (v : Std.U64) : Stub.unsigned (le64 v) = v.val := LeFields.value64 v

/-- Numbers of one length are equal only if their bytes are. -/
theorem unsigned_inj : ∀ {a b : Bytes}, a.length = b.length → Stub.unsigned a = Stub.unsigned b → a = b
  | [], b, len, _ => (List.length_eq_zero_iff.mp len.symm).symm
  | x :: a, [], len, _ => by simp at len
  | x :: a, y :: b, len, same => by
    have hx : x.val < 256 := x.bv.isLt
    have hy : y.val < 256 := y.bv.isLt
    simp only [Stub.unsigned] at same
    have : x = y := UScalar.eq_of_val_eq (by omega)
    rw [this,unsigned_inj (a := a) (b := b) (by simpa using len) (by omega)]

/-- `x` stored at `k`. -/
def put (d : Bytes) (k : Nat) (x : Bytes) : Bytes := d.setSlice! k x

theorem put_length (d : Bytes) (k : Nat) (x : Bytes) : (put d k x).length = d.length := by simp [put]

theorem put_get (d : Bytes) (k : Nat) (x : Bytes) (h : k + x.length ≤ d.length) (i : Nat) :
    (put d k x)[i]? = if k ≤ i ∧ i < k + x.length then x[i - k]? else d[i]? := by
  have fits : min x.length (d.length - k) = x.length := by omega
  simp only [put,List.setSlice!,fits,List.take_length]
  by_cases lo : i < k
  · rw [ite_eq_right (by omega),List.append_assoc,List.getElem?_append_left (by simp; omega),List.getElem?_take_of_lt lo]
  · by_cases hi : i < k + x.length
    · rw [ite_eq_left (by omega),List.append_assoc,List.getElem?_append_right (by simp; omega),List.getElem?_append_left (by simp; omega)]
      congr 1; simp; omega
    · rw [ite_eq_right (by omega),List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega

theorem part_other (d : Bytes) (k : Nat) (x : Bytes) (a n : Nat) (h : k + x.length ≤ d.length) (apart : a + n ≤ k ∨ k + x.length ≤ a) :
    part (put d k x) a n = part d a n := by
  apply List.ext_getElem?
  intro i
  simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop,put_get d k x h]
  split_ifs with p q <;> first | rfl | omega

theorem part_self (d : Bytes) (k : Nat) (x : Bytes) (h : k + x.length ≤ d.length) : part (put d k x) k x.length = x := by
  apply List.ext_getElem?
  intro i
  simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop,put_get d k x h]
  split_ifs with p q
  · congr 1; omega
  · omega
  · exact (List.getElem?_eq_none (by omega)).symm

/-- Storing inside of a part. -/
theorem put_part (d x : Bytes) (a n k : Nat) (inside : k + x.length ≤ n) (room : a + n ≤ d.length) : part (put d (a + k) x) a n = put (part d a n) k x := by
  have len := part_length d a n room
  apply List.ext_getElem?
  intro j
  rw [put_get _ _ _ (by omega)]
  simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop,put_get d (a + k) x (by omega)]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- A part of what is stored. -/
theorem part_inner (d : Bytes) (k : Nat) (x : Bytes) (a n : Nat) (h : k + x.length ≤ d.length) (lo : k ≤ a) (hi : a + n ≤ k + x.length) :
    part (put d k x) a n = part x (a - k) n := by
  have := part_self d k x h
  rw [← this,part_part _ _ _ _ _ (by omega),show k + (a - k) = a by omega,this]

private theorem little : (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false).ENDIAN = ok .Little := by
  simp [bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder,bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN]

/-- `Le::put_at` for a slice. -/
theorem put32 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ s.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) s k v = ok r ∧
      r.val = put s.val k.val (le32 v) := by
  obtain ⟨m,a,back,r,add,wadd,cut,copy,done,is⟩ := LeFields.store s (Array.to_slice (core.num.U32.to_le_bytes v)) k 4#usize (by simp) room
  refine ⟨r,?_,by rw [is]; simp [put,le32,Array.to_slice]⟩
  simp only [Array.to_slice] at copy done
  simp only [Bool.false_eq_true,↓reduceIte,bald_binary_read.endian.ByteOrder.put_at.default,little,global_simps,bind_ok,bind_tc_ok,add,wadd,lift,core.ops.index.IndexMutSlice,cut,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,Array.Insts.CoreConvertAsRefSlice.as_ref,copy,done,uncurry]

theorem put64 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U64) (room : k.val + 8 ≤ s.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) s k v = ok r ∧
      r.val = put s.val k.val (le64 v) := by
  obtain ⟨m,a,back,r,add,wadd,cut,copy,done,is⟩ := LeFields.store s (Array.to_slice (core.num.U64.to_le_bytes v)) k 8#usize (by simp) room
  refine ⟨r,?_,by rw [is]; simp [put,le64,Array.to_slice]⟩
  simp only [Array.to_slice] at copy done
  simp only [Bool.false_eq_true,↓reduceIte,bald_binary_read.endian.ByteOrder.put_at.default,little,global_simps,bind_ok,bind_tc_ok,add,wadd,lift,core.ops.index.IndexMutSlice,cut,
    U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.to_bytes,Array.Insts.CoreConvertAsRefSlice.as_ref,copy,done,uncurry]

/-- The number of a field that was just stored. -/
theorem num_self32 (d : Bytes) (k : Nat) (v : Std.U32) (h : k + 4 ≤ d.length) : num (put d k (le32 v)) k 4 = v.val := by
  have := part_self d k (le32 v) (by rw [le32_length]; exact h)
  rw [le32_length] at this
  rw [num,this,le32_value]
theorem num_self64 (d : Bytes) (k : Nat) (v : Std.U64) (h : k + 8 ≤ d.length) : num (put d k (le64 v)) k 8 = v.val := by
  have := part_self d k (le64 v) (by rw [le64_length]; exact h)
  rw [le64_length] at this
  rw [num,this,le64_value]
/-- The numbers of other fields stay. -/
theorem num_other32 (d : Bytes) (k : Nat) (v : Std.U32) (a n : Nat) (h : k + 4 ≤ d.length) (apart : a + n ≤ k ∨ k + 4 ≤ a) :
    num (put d k (le32 v)) a n = num d a n := by
  rw [num,part_other d k (le32 v) a n (by rw [le32_length]; exact h) (by rw [le32_length]; exact apart),num]
theorem num_other64 (d : Bytes) (k : Nat) (v : Std.U64) (a n : Nat) (h : k + 8 ≤ d.length) (apart : a + n ≤ k ∨ k + 8 ≤ a) :
    num (put d k (le64 v)) a n = num d a n := by
  rw [num,part_other d k (le64 v) a n (by rw [le64_length]; exact h) (by rw [le64_length]; exact apart),num]

/-- A byte range that a slice of its length replaces. -/
theorem copied (s x : Slice Std.U8) (a b : Std.Usize) (len : a.val + x.val.length = b.val) (room : b.val ≤ s.val.length) :
    ∃ t back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,b⟩ = ok (t,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 t x = ok x ∧ (back x).val = put s.val a.val x.val := by
  obtain ⟨⟨t,back⟩,cut,_,tl,set⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a,b⟩ s
    (by change a.val ≤ b.val; omega) (by exact room))
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t x (by
    have : t.val.length = b.val - a.val := tl
    change t.val.length = x.val.length; omega))
  subst same
  exact ⟨t,back,cut,copy,by rw [set,Slice.setSlice!_val]; rfl⟩

theorem set_byte (s : Slice Std.U8) (k : Std.Usize) (v : Std.U8) (room : k.val < s.val.length) :
    ∃ r, Slice.update s k v = ok r ∧ r.val = put s.val k.val [v] := by
  obtain ⟨r,run,is⟩ := Straight.result (Slice.update_spec s k v room)
  refine ⟨r,run,?_⟩
  rw [is]
  apply List.ext_getElem?
  intro i
  rw [put_get _ _ _ (by simpa using room)]
  simp only [Slice.set_val_eq,List.getElem?_set,List.length_singleton]
  split_ifs with p q r <;> first | rfl | omega | simp_all

end CacheWrites
