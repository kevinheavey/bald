import PeWriteHeaders
import LeFields

/-! Fields of a PE header: numbers stored one after another at fixed distances from one place, which keep their values as long as no
later one overlaps them. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_headers
namespace HeaderStore
set_option linter.unusedSimpArgs false

/-- The little-endian number of `n` bytes at `k`. -/
def num (l : List Std.U8) (k n : Nat) : Nat := Stub.unsigned ((l.drop k).take n)

/-- A field: its distance from the start, its size and its value. -/
abbrev Field := Nat × Nat × Nat

/-- Two lists of fields without a common byte. -/
def Apart (a b : List Field) : Prop := ∀ f ∈ a, ∀ g ∈ b, f.1 + f.2.1 ≤ g.1 ∨ g.1 + g.2.1 ≤ f.1

/-- `s'` is `s` with these fields from `base` on, and no other change. -/
structure Adds (base : Nat) (fields : List Field) (s s' : Slice Std.U8) : Prop where
  length : s'.val.length = s.val.length
  has : ∀ f ∈ fields, num s'.val (base + f.1) f.2.1 = f.2.2
  rest : ∀ i, (∀ f ∈ fields, i < base + f.1 ∨ base + f.1 + f.2.1 ≤ i) → s'.val[i]? = s.val[i]?

theorem Adds.refl (base : Nat) (s : Slice Std.U8) : Adds base [] s s := ⟨rfl,by simp,fun _ _ => rfl⟩

/-- A number whose bytes all stay keeps its value. -/
theorem num_same {l l' : List Std.U8} {k n : Nat} (h : ∀ i, k ≤ i → i < k + n → l'[i]? = l[i]?) : num l' k n = num l k n := by
  unfold num
  congr 1
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take,List.getElem?_drop]
  split_ifs with lt
  · exact h _ (by omega) (by omega)
  · rfl

theorem Adds.trans {base : Nat} {a b : List Field} {x y z : Slice Std.U8} (h : Adds base a x y) (g : Adds base b y z) (apart : Apart a b) :
    Adds base (a ++ b) x z := by
  refine ⟨g.length.trans h.length,fun f m => ?_,fun i out => ?_⟩
  · rcases List.mem_append.mp m with m | m
    · rw [← h.has f m]
      refine num_same fun i lo hi => g.rest i fun k mk => ?_
      have := apart f m k mk
      omega
    · exact g.has f m
  · rw [g.rest i (fun f m => out f (List.mem_append_right _ m)),h.rest i (fun f m => out f (List.mem_append_left _ m))]

/-- The same fields, counted from an earlier place. -/
theorem Adds.shift {base off : Nat} {a : List Field} {x y : Slice Std.U8} (h : Adds (base + off) a x y) :
    Adds base (a.map fun f => (off + f.1,f.2)) x y := by
  refine ⟨h.length,fun f m => ?_,fun i out => h.rest i fun f m => ?_⟩
  · obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
    have := h.has g mg
    rwa [Nat.add_assoc] at this
  · have := out _ (List.mem_map_of_mem m)
    dsimp only at this
    omega

/-- Storing `n` bytes. -/
theorem stored (file data : Slice Std.U8) (k n : Std.Usize) (base off : Nat) (at_ : k.val = base + off) (size : data.val.length = n.val)
    (room : k.val + n.val ≤ file.val.length) (r : Slice Std.U8) (are : r.val = file.val.setSlice! k.val data.val) :
    Adds base [(off,n.val,Stub.unsigned data.val)] file r := by
  have fits : min data.val.length (file.val.length - k.val) = data.val.length := by omega
  have is : r.val = file.val.take k.val ++ data.val ++ file.val.drop (k.val + data.val.length) := by
    rw [are]; simp only [List.setSlice!,fits,List.take_length]
  have head : (file.val.take k.val).length = k.val := by simp; omega
  refine ⟨by rw [are]; simp,?_,fun i out => ?_⟩
  · intro f m
    obtain rfl := List.mem_singleton.mp m
    dsimp only
    unfold num
    rw [is,← at_,List.append_assoc,List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le (by omega),List.nil_append,
      List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
  · have out := out _ (List.mem_singleton_self _)
    dsimp only at out
    rw [is]
    by_cases low : i < k.val
    · rw [List.append_assoc,List.getElem?_append_left (by omega),List.getElem?_take_of_lt low]
    · rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop]
      congr 1; simp; omega

private theorem array16 (v : Std.U16) : (Slice.from (core.num.U16.to_le_bytes v).val (by scalar_tac)) = Array.to_slice (core.num.U16.to_le_bytes v) := by
  apply Slice.ext; simp [Array.to_slice]
private theorem array32 (v : Std.U32) : (Slice.from (core.num.U32.to_le_bytes v).val (by scalar_tac)) = Array.to_slice (core.num.U32.to_le_bytes v) := by
  apply Slice.ext; simp [Array.to_slice]
private theorem array64 (v : Std.U64) : (Slice.from (core.num.U64.to_le_bytes v).val (by scalar_tac)) = Array.to_slice (core.num.U64.to_le_bytes v) := by
  apply Slice.ext; simp [Array.to_slice]

theorem put16_at (file : Slice Std.U8) (k : Std.Usize) (v : Std.U16) (base off : Nat) (at_ : k.val = base + off) (room : k.val + 2 ≤ file.val.length) :
    ∃ r, put16 file k v = ok r ∧ Adds base [(off,2,v.val)] file r := by
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,are⟩ := LeFields.store file (Array.to_slice (core.num.U16.to_le_bytes v)) k 2#usize (by simp [Array.to_slice]) room
  refine ⟨r,?_,?_⟩
  · simp only [put16,bald_binary_read.endian.ByteOrder.put_at.default,U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.SIZE,
      bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
      U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError.to_bytes,
      Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,add,wadd,lift,bind_ok,bind_tc_ok,core.ops.index.IndexMutSlice,uncurry,cut]
    rw [array16,copy]
    simp only [bind_ok,bind_tc_ok,put]
  · have := stored file _ k 2#usize base off at_ (by simp [Array.to_slice]) room r are
    rwa [show Stub.unsigned (Array.to_slice (core.num.U16.to_le_bytes v)).val = v.val by simpa [Array.to_slice] using LeFields.value16 v] at this

theorem put32_at (file : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (base off : Nat) (at_ : k.val = base + off) (room : k.val + 4 ≤ file.val.length) :
    ∃ r, put32 file k v = ok r ∧ Adds base [(off,4,v.val)] file r := by
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,are⟩ := LeFields.store file (Array.to_slice (core.num.U32.to_le_bytes v)) k 4#usize (by simp [Array.to_slice]) room
  refine ⟨r,?_,?_⟩
  · simp only [put32,bald_binary_read.endian.ByteOrder.put_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
      bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
      Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,add,wadd,lift,bind_ok,bind_tc_ok,core.ops.index.IndexMutSlice,uncurry,cut]
    rw [array32,copy]
    simp only [bind_ok,bind_tc_ok,put]
  · have := stored file _ k 4#usize base off at_ (by simp [Array.to_slice]) room r are
    rwa [show Stub.unsigned (Array.to_slice (core.num.U32.to_le_bytes v)).val = v.val by simpa [Array.to_slice] using LeFields.value32 v] at this

theorem put64_at (file : Slice Std.U8) (k : Std.Usize) (v : Std.U64) (base off : Nat) (at_ : k.val = base + off) (room : k.val + 8 ≤ file.val.length) :
    ∃ r, put64 file k v = ok r ∧ Adds base [(off,8,v.val)] file r := by
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,are⟩ := LeFields.store file (Array.to_slice (core.num.U64.to_le_bytes v)) k 8#usize (by simp [Array.to_slice]) room
  refine ⟨r,?_,?_⟩
  · simp only [put64,bald_binary_read.endian.ByteOrder.put_at.default,U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.SIZE,
      bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
      U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.to_bytes,
      Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,add,wadd,lift,bind_ok,bind_tc_ok,core.ops.index.IndexMutSlice,uncurry,cut]
    rw [array64,copy]
    simp only [bind_ok,bind_tc_ok,put]
  · have := stored file _ k 8#usize base off at_ (by simp [Array.to_slice]) room r are
    rwa [show Stub.unsigned (Array.to_slice (core.num.U64.to_le_bytes v)).val = v.val by simpa [Array.to_slice] using LeFields.value64 v] at this

theorem Adds.of {base : Nat} {a b : List Field} {x y : Slice Std.U8} (h : Adds base a x y) (e : a = b) : Adds base b x y := e ▸ h

/-- One byte. -/
theorem set_at (file : Slice Std.U8) (k : Std.Usize) (v : Std.U8) (base off : Nat) (at_ : k.val = base + off) (room : k.val < file.val.length) :
    ∃ r, Slice.update file k v = ok r ∧ Adds base [(off,1,v.val)] file r := by
  obtain ⟨r,run,is⟩ := Straight.result (Slice.update_spec file k v room)
  refine ⟨r,run,by rw [is]; simp,?_,fun i out => ?_⟩
  · intro f m
    obtain rfl := List.mem_singleton.mp m
    dsimp only
    unfold num
    rw [is,Slice.set_val_eq,← at_,List.drop_eq_getElem_cons (by simpa using room)]
    simp [Stub.unsigned]
  · have out := out _ (List.mem_singleton_self _)
    dsimp only at out
    rw [is,Slice.set_val_eq,List.getElem?_set_ne (by omega)]

/-- Copied bytes, with the steps that copy them. -/
theorem bytes_at (file data : Slice Std.U8) (k n : Std.Usize) (base off : Nat) (at_ : k.val = base + off) (size : data.val.length = n.val)
    (room : k.val + n.val ≤ file.val.length) :
    ∃ r, (∃ i s back s1, k + n = ok i ∧ Std.Usize.wrapping_add k n = i ∧
        core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := k, «end» := i} = ok (s,back) ∧
        core.slice.Slice.copy_from_slice core.marker.CopyU8 s data = ok s1 ∧ back s1 = r) ∧
      Adds base [(off,n.val,Stub.unsigned data.val)] file r := by
  obtain ⟨m,a,back,r,add,wadd,cut,copy,put,are⟩ := LeFields.store file data k n size room
  exact ⟨r,⟨m,a,back,data,add,wadd,cut,copy,put⟩,stored file data k n base off at_ size room r are⟩

end HeaderStore
