import CacheWrites
import CacheRows

/-! An entry as the shipped code writes it. -/
open Aeneas Aeneas.Std Result
namespace CacheEncode
open CacheImage CacheFields CacheWrites CacheRows bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false

/-- Lengths and counts have 32 bits in the file. A longer one makes the writer give up. -/
structure Small (r : CacheEntryRecord) : Prop where
  path_len : r.path_len.val ≤ Std.U32.max
  string_table_len : r.string_table_len.val ≤ Std.U32.max
  metadata_count : r.metadata_count.val ≤ Std.U32.max
  signature_count : r.signature_count.val ≤ Std.U32.max
  section_lengths_count : r.section_lengths_count.val ≤ Std.U32.max
  gc_precompute_len : r.gc_precompute_len.val ≤ Std.U32.max
  merge_scan_len : r.merge_scan_len.val ≤ Std.U32.max
  patch_len : r.patch_len.val ≤ Std.U32.max

theorem thin {v : Std.Usize} (h : v.val ≤ Std.U32.max) : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from v = ok (.Ok (UScalar.cast .U32 v)) := by
  simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar]
  rw [ite_eq_left (show v.val ≤ UScalar.max .U32 by scalar_tac)]
theorem thin64 {v : Std.U64} (h : v.val ≤ Std.U32.max) : core.convert.num.TryFromU32U64.try_from v = ok (.Ok (UScalar.cast .U32 v)) := by
  simp only [core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar]
  rw [ite_eq_left (show v.val ≤ UScalar.max .U32 by scalar_tac)]

theorem cast64 (v : Std.Usize) : (UScalar.cast .U64 v).val = v.val := by simp
theorem cast32 {t} {v : UScalar t} (h : v.val ≤ Std.U32.max) : (UScalar.cast .U32 v).val = v.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)

theorem get_mut_exact (s : Slice Std.U8) (a b : Std.Usize) (order : a.val ≤ b.val) (room : b.val ≤ s.val.length) :
    ∃ t back, core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,b⟩ = ok (some t,back) ∧
      t.val = part s.val a.val (b.val - a.val) ∧ ∀ x : Slice Std.U8, x.val.length = b.val - a.val → (back (some x)).val = put s.val a.val x.val := by
  have i : a ≤ b ∧ b ≤ s.length := ⟨order,room⟩
  simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice.get_mut,i,and_self,ite_true]
  refine ⟨_,_,rfl,by simp [List.slice,part,Stub.field],fun x len => ?_⟩
  have l : x.length = b.val - a.val := len
  simp [l,put]

theorem branch_some {T : Type} (x : T) : core.option.Try.branch_mut (some x) =
    ok (.Continue x,fun cf => match cf with | .Continue a => some a | .Break _ => none) := rfl
theorem allow_some {T E : Type} {e : E} (x : T) : core.option.Option.ok_or_mut (some x) e =
    ok (.Ok x,fun r => match r with | .Ok a => some a | .Err _ => some x) := rfl
theorem pass_ok {T E : Type} (x : T) : core.result.Result.Insts.CoreOpsTry.branch_mut (.Ok x : core.result.Result T E) =
    ok (.Continue x,fun cf => match cf with | .Continue a => .Ok a | .Break _ => .Ok x) := rfl

/-- **What `encode_at` stores.** The bytes of entry `i` become the fields of the record, and all others stay. -/
theorem entry_written (r : CacheEntryRecord) (d : Slice Std.U8) (i : Std.Usize) (small : Small r) (room : entryAt i.val + 152 ≤ d.val.length) :
    ∃ a d', CacheEntryRecord.encode_at r d i = ok (some a,d') ∧ a.val = entryAt i.val ∧
      ∃ b : Slice Std.U8, b.val.length = 152 ∧ d'.val = put d.val (entryAt i.val) b.val ∧ Row b.val (entryOf r) := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨o,place,spec⟩ := entry_place i
  rw [ite_eq_left (by omega)] at spec
  obtain ⟨a,rfl,av⟩ := spec
  have sum := Std.Usize.checked_add_bv_spec a 152#usize
  cases e : Std.Usize.checked_add a 152#usize with
  | none => rw [e] at sum; have : Std.Usize.max < a.val + 152 := sum; omega
  | some m =>
  rw [e] at sum
  have mv : m.val = a.val + 152 := sum.2.1
  have e : lift (Std.Usize.checked_add a 152#usize) = ok (some m) := congrArg ok e
  obtain ⟨b,back,cut,bv,set⟩ := get_mut_exact d a m (by omega) (by omega)
  have len : b.val.length = 152 := by rw [bv]; have := part_length d.val a.val (m.val - a.val) (by omega); omega
  obtain ⟨v1,s1,e1⟩ := put64 b 0#usize (UScalar.cast .U64 r.path_offset) (by rw [len]; decide)
  have l1 : v1.val.length = 152 := by rw [e1,put_length,len]
  obtain ⟨v2,s2,e2⟩ := put32 v1 8#usize (UScalar.cast .U32 r.path_len) (by rw [l1]; decide)
  have l2 : v2.val.length = 152 := by rw [e2,put_length,l1]
  obtain ⟨v3,s3,e3⟩ := put64 v2 16#usize r.size (by rw [l2]; decide)
  have l3 : v3.val.length = 152 := by rw [e3,put_length,l2]
  obtain ⟨v4,s4,e4⟩ := put64 v3 24#usize r.mtime_ns (by rw [l3]; decide)
  have l4 : v4.val.length = 152 := by rw [e4,put_length,l3]
  obtain ⟨v5,s5,e5⟩ := put32 v4 12#usize r.stamp (by rw [l4]; decide)
  have l5 : v5.val.length = 152 := by rw [e5,put_length,l4]
  obtain ⟨v6,s6,e6⟩ := put32 v5 32#usize r.symbol_count (by rw [l5]; decide)
  have l6 : v6.val.length = 152 := by rw [e6,put_length,l5]
  obtain ⟨v7,s7,e7⟩ := put32 v6 36#usize r.first_global (by rw [l6]; decide)
  have l7 : v7.val.length = 152 := by rw [e7,put_length,l6]
  obtain ⟨v8,s8,e8⟩ := put32 v7 40#usize (UScalar.cast .U32 r.string_table_len) (by rw [l7]; decide)
  have l8 : v8.val.length = 152 := by rw [e8,put_length,l7]
  obtain ⟨v9,s9,e9⟩ := put64 v8 48#usize (UScalar.cast .U64 r.metadata_offset) (by rw [l8]; decide)
  have l9 : v9.val.length = 152 := by rw [e9,put_length,l8]
  obtain ⟨v10,s10,e10⟩ := put64 v9 56#usize r.symbol_table_hash (by rw [l9]; decide)
  have l10 : v10.val.length = 152 := by rw [e10,put_length,l9]
  obtain ⟨v11,s11,e11⟩ := put32 v10 64#usize (UScalar.cast .U32 r.metadata_count) (by rw [l10]; decide)
  have l11 : v11.val.length = 152 := by rw [e11,put_length,l10]
  obtain ⟨v12,s12,e12⟩ := put64 v11 72#usize (UScalar.cast .U64 r.signature_offset) (by rw [l11]; decide)
  have l12 : v12.val.length = 152 := by rw [e12,put_length,l11]
  obtain ⟨v13,s13,e13⟩ := put32 v12 80#usize (UScalar.cast .U32 r.signature_count) (by rw [l12]; decide)
  have l13 : v13.val.length = 152 := by rw [e13,put_length,l12]
  obtain ⟨v14,s14,e14⟩ := put64 v13 88#usize (UScalar.cast .U64 r.section_lengths_offset) (by rw [l13]; decide)
  have l14 : v14.val.length = 152 := by rw [e14,put_length,l13]
  obtain ⟨v15,s15,e15⟩ := put32 v14 96#usize (UScalar.cast .U32 r.section_lengths_count) (by rw [l14]; decide)
  have l15 : v15.val.length = 152 := by rw [e15,put_length,l14]
  obtain ⟨v16,s16,e16⟩ := put64 v15 104#usize (UScalar.cast .U64 r.gc_precompute_offset) (by rw [l15]; decide)
  have l16 : v16.val.length = 152 := by rw [e16,put_length,l15]
  obtain ⟨v17,s17,e17⟩ := put32 v16 112#usize (UScalar.cast .U32 r.gc_precompute_len) (by rw [l16]; decide)
  have l17 : v17.val.length = 152 := by rw [e17,put_length,l16]
  obtain ⟨v18,s18,e18⟩ := put64 v17 120#usize (UScalar.cast .U64 r.merge_scan_offset) (by rw [l17]; decide)
  have l18 : v18.val.length = 152 := by rw [e18,put_length,l17]
  obtain ⟨v19,s19,e19⟩ := put32 v18 128#usize (UScalar.cast .U32 r.merge_scan_len) (by rw [l18]; decide)
  have l19 : v19.val.length = 152 := by rw [e19,put_length,l18]
  obtain ⟨v20,s20,e20⟩ := put64 v19 136#usize (UScalar.cast .U64 r.patch_offset) (by rw [l19]; decide)
  have l20 : v20.val.length = 152 := by rw [e20,put_length,l19]
  obtain ⟨v21,s21,e21⟩ := put32 v20 144#usize (UScalar.cast .U32 r.patch_len) (by rw [l20]; decide)
  have l21 : v21.val.length = 152 := by rw [e21,put_length,l20]
  have row : Row v21.val (entryOf r) := by
    constructor <;> simp (disch := first | (simp only [put_length,len]; decide) | decide) only [entryOf,e21,e20,e19,e18,e17,e16,e15,e14,e13,e12,e11,e10,e9,e8,e7,e6,e5,e4,e3,e2,e1,
      UScalar.ofNatCore_val_eq,num_self32,num_self64,num_other32,num_other64,cast64,cast32 small.path_len,cast32 small.string_table_len,cast32 small.metadata_count,cast32 small.signature_count,cast32 small.section_lengths_count,cast32 small.gc_precompute_len,cast32 small.merge_scan_len,cast32 small.patch_len]
  refine ⟨a,back (some v21),?_,av,v21,l21,by rw [set v21 (by omega),av],row⟩
  unfold CacheEntryRecord.encode_at
  simp only [global_simps]
  follow [↓known place,↓known e,↓known cut,↓known (branch_some b),↓known s1,↓known (thin small.path_len),↓known s2,↓known s3,↓known s4,↓known s5,↓known s6,↓known s7,↓known (thin64 small.string_table_len),↓known s8,↓known s9,↓known s10,↓known (thin small.metadata_count),↓known s11,↓known s12,↓known (thin small.signature_count),↓known s13,↓known s14,↓known (thin small.section_lengths_count),↓known s15,↓known s16,↓known (thin small.gc_precompute_len),↓known s17,↓known s18,↓known (thin small.merge_scan_len),↓known s19,↓known s20,↓known (thin small.patch_len),↓known s21]

#print axioms entry_written
end CacheEncode
