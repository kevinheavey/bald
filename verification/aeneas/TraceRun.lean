import TraceWhole
import TraceTableCases

/-! Runs of Bald's functions on small examples, which the kernel checks: a read of a number, and sums and products of small numbers. -/
open Aeneas Aeneas.Std Result bald_sframe TraceRead
namespace TraceRun

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem branch_ok {α ε : Type} (a : α) : core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok a) = ok (.Continue a) := rfl

theorem field_runs {N : Std.Usize} {r : Reader} {p : Std.Usize} (little : r.big_endian = false) (fit : p.val+N.val ≤ r.bytes.val.length) :
    ∃ a, Reader.field N r p = ok (.Ok a) := by
  have long := r.bytes.length_ineq
  obtain ⟨i,sum,wraps,at_⟩ := Straight.plusSize p N (by omega)
  unfold Reader.field
  simp only [sum,wraps,lift,bind_ok,core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
  rw [ite_eq_left ⟨by scalar_tac,by rw [Slice.length]; omega⟩]
  simp only [core.option.Option.ok_or,bind_ok,branch_ok]
  obtain ⟨b,copy,same⟩ := Stub.array (n := N) (.from (r.bytes.val.slice p i) (by scalar_tac)) (by simp [List.slice,at_]; omega)
  simp only [copy,bind_ok,core.result.Result.unwrap]
  rw [ite_eq_right (by rw [little]; decide)]
  exact ⟨_,rfl⟩

theorem u8_is {r : Reader} {p : Std.Usize} {v : Std.U8} (little : r.big_endian = false) (fit : p.val+1 ≤ r.bytes.val.length) (is : Relr.Elf.bytes (file r) p.val = v.val) :
    Reader.u8 r p = ok (.Ok v) := by
  have long := r.bytes.length_ineq
  obtain ⟨a,run⟩ := field_runs (N := 1#usize) little fit
  obtain ⟨b,item,_⟩ := Stub.at_byte a 0#usize (by decide)
  have ran : Reader.u8 r p = ok (.Ok b) := by
    unfold Reader.u8
    simp only [run,bind_ok,branch_ok,item]
  rw [ran,UScalar.eq_of_val_eq ((u8_ok (by omega) ran).2.trans is)]

theorem u16_is {r : Reader} {p : Std.Usize} {v : Std.U16} (little : r.big_endian = false) (fit : p.val+2 ≤ r.bytes.val.length) (is : num r p.val 2 = v.val) :
    Reader.u16 r p = ok (.Ok v) := by
  have long := r.bytes.length_ineq
  obtain ⟨a,run⟩ := field_runs (N := 2#usize) little fit
  obtain ⟨b,ran⟩ : ∃ b, Reader.u16 r p = ok (.Ok b) := by
    unfold Reader.u16
    simp only [run,bind_ok,branch_ok,lift]; exact ⟨_,rfl⟩
  rw [ran,UScalar.eq_of_val_eq ((u16_ok (by omega) ran).2.trans is)]

theorem u32_is {r : Reader} {p v : Std.Usize} (little : r.big_endian = false) (fit : p.val+4 ≤ r.bytes.val.length) (is : num r p.val 4 = v.val) :
    Reader.u32 r p = ok (.Ok v) := by
  have long := r.bytes.length_ineq
  obtain ⟨a,run⟩ := field_runs (N := 4#usize) little fit
  obtain ⟨b,ran⟩ : ∃ b, Reader.u32 r p = ok (.Ok b) := by
    unfold Reader.u32
    simp only [run,bind_ok,branch_ok,lift]; exact ⟨_,rfl⟩
  rw [ran,UScalar.eq_of_val_eq ((u32_ok (by omega) ran).2.trans is)]

/-- A sum of small numbers, with and without a check. -/
theorem sum_ {a b c : Std.Usize} (h : a.val+b.val = c.val) : a+b = ok c ∧ Std.Usize.wrapping_add a b = c := by
  obtain ⟨z,s,w,v⟩ := Straight.plusSize a b (by rw [h]; scalar_tac)
  cases UScalar.eq_of_val_eq (v.trans h)
  exact ⟨s,w⟩

theorem product_ {a b c : Std.Usize} (h : a.val*b.val = c.val) : a*b = ok c ∧ Std.Usize.wrapping_mul a b = c := by
  obtain ⟨z,s,w,v⟩ := Straight.timesSize a b (by rw [h]; scalar_tac)
  cases UScalar.eq_of_val_eq (v.trans h)
  exact ⟨s,w⟩

/-- A copy into a part of a slice. -/
theorem store_ {l x : Slice Std.U8} {a b : Std.Usize} (low : a.val ≤ b.val) (high : b.val ≤ l.val.length) (long : x.val.length = b.val-a.val) :
    ∃ s back t, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l ⟨a,b⟩ = ok (s,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s x = ok x ∧ back x = t ∧ t.val = TraceStore.put l.val a.val x.val := by
  obtain ⟨s,back,ran⟩ : ∃ s back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l ⟨a,b⟩ = ok (s,back) := by
    simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeUsizeSlice.index_mut]
    split
    · exact ⟨_,_,rfl⟩
    · rename_i no; exact absurd ⟨by scalar_tac,by scalar_tac⟩ no
  obtain ⟨_,_,size,after⟩ := TraceStore.borrow_ok ran
  refine ⟨s,back,_,ran,?_,rfl,after x long⟩
  unfold core.slice.Slice.copy_from_slice
  split
  · rfl
  · rename_i no; exact absurd (UScalar.eq_of_val_eq (by rw [Slice.len_val,Slice.len_val]; exact size.trans long.symm)) no

theorem store_to {l x : Slice Std.U8} {b : Std.Usize} (high : b.val ≤ l.val.length) (long : x.val.length = b.val) :
    ∃ s back t, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) l ⟨b⟩ = ok (s,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s x = ok x ∧ back x = t ∧ t.val = TraceStore.put l.val 0 x.val := by
  obtain ⟨s,back,ran⟩ : ∃ s back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) l ⟨b⟩ = ok (s,back) := by
    simp only [core.slice.index.Slice.index_mut,core.slice.index.SliceIndexRangeToUsizeSlice.index_mut]
    split
    · exact ⟨_,_,rfl⟩
    · rename_i no; exact absurd (by scalar_tac) no
  obtain ⟨_,size,after⟩ := TraceStore.borrow_to_ok ran
  refine ⟨s,back,_,ran,?_,rfl,after x long⟩
  unfold core.slice.Slice.copy_from_slice
  split
  · rfl
  · rename_i no; exact absurd (UScalar.eq_of_val_eq (by rw [Slice.len_val,Slice.len_val]; exact size.trans long.symm)) no

theorem part_ {l : Slice Std.U8} {a b : Std.Usize} (low : a.val ≤ b.val) (high : b.val ≤ l.val.length) :
    ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l ⟨a,b⟩ = ok s ∧ s.val = Stub.field l.val a.val (b.val-a.val) := by
  obtain ⟨s,ran⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l ⟨a,b⟩ = ok s := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index]
    split
    · exact ⟨_,rfl⟩
    · rename_i no; exact absurd ⟨by scalar_tac,by scalar_tac⟩ no
  exact ⟨s,ran,(TraceStore.part_ok ran).2.2⟩

/-- A new value for one byte. -/
theorem update_ {l : Slice Std.U8} {i : Std.Usize} (x : Std.U8) (h : i.val < l.val.length) : ∃ t, Slice.update l i x = ok t ∧ t.val = l.val.set i.val x := by
  obtain ⟨t,run,is⟩ := Straight.result (Slice.update_spec l i x (by simpa using h))
  exact ⟨t,run,by rw [is]; simp⟩

end TraceRun
