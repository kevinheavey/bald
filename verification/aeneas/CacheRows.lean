import CacheFields

/-! The 152 bytes of an entry, decoded by the shipped code. -/
open Aeneas Aeneas.Std Result
namespace CacheRows
open CacheImage CacheFields bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false

/-- Entry `i` starts at its place, if that is a machine word. -/
theorem entry_place (i : Std.Usize) : ∃ o, entry_offset i = ok o ∧
    if entryAt i.val ≤ Std.Usize.max then ∃ a : Std.Usize, o = some a ∧ a.val = entryAt i.val else o = none := by
  have times := Std.Usize.checked_mul_bv_spec i ENTRY_LEN
  have width : (ENTRY_LEN : Std.Usize).val = 152 := by simp only [global_simps]; rfl
  cases e : Std.Usize.checked_mul i ENTRY_LEN with
  | none =>
    rw [e] at times
    have big : Std.Usize.max < i.val * 152 := by have : Std.Usize.max < i.val * (ENTRY_LEN : Std.Usize).val := times; rwa [width] at this
    refine ⟨none,by simp only [entry_offset,lift,e,core.option.Try.branch,bind_ok,bind_tc_ok,core.option.FromResidual.from_residual],?_⟩
    rw [ite_eq_right (by simp only [entryAt,entryLength]; omega)]
  | some m =>
    rw [e] at times
    have mv : m.val = i.val * 152 := by have := times.2.1; rwa [width] at this
    have sum := Std.Usize.checked_add_bv_spec 8456#usize m
    refine ⟨Std.Usize.checked_add 8456#usize m,by simp only [entry_offset,lift,e,core.option.Try.branch,bind_ok,bind_tc_ok,entries_offset],?_⟩
    cases f : Std.Usize.checked_add 8456#usize m with
    | none =>
      rw [f] at sum
      have : Std.Usize.max < 8456 + m.val := sum
      rw [ite_eq_right (by simp only [entryAt,entriesAt,headerLength,keysLength,entryLength]; omega)]
    | some a =>
      rw [f] at sum
      have v : a.val = 8456 + m.val := sum.2.1
      have := a.hmax
      rw [ite_eq_left (by simp only [entryAt,entriesAt,headerLength,keysLength,entryLength]; scalar_tac)]
      exact ⟨a,rfl,by simp only [entryAt,entriesAt,headerLength,keysLength,entryLength]; omega⟩

def entryOf (r : CacheEntryRecord) : Entry where
  path := ⟨r.path_offset.val,r.path_len.val⟩
  stamp := r.stamp.val
  size := r.size.val
  mtime := r.mtime_ns.val
  symbols := r.symbol_count.val
  first := r.first_global.val
  strings := r.string_table_len.val
  hash := r.symbol_table_hash.val
  names := ⟨r.metadata_offset.val,r.metadata_count.val⟩
  signatures := ⟨r.signature_offset.val,r.signature_count.val⟩
  lengths := ⟨r.section_lengths_offset.val,r.section_lengths_count.val⟩
  reach := ⟨r.gc_precompute_offset.val,r.gc_precompute_len.val⟩
  merged := ⟨r.merge_scan_offset.val,r.merge_scan_len.val⟩
  patch := ⟨r.patch_offset.val,r.patch_len.val⟩

/-- The places in an entry are machine words. This only matters where those have 32 bits. -/
def Fits (b : Bytes) : Prop := ∀ k ∈ [0,48,72,88,104,120,136], num b k 8 ≤ Std.Usize.max

/-- **Entry `i` is decoded as its bytes say**, unless it reaches outside of the file. -/
theorem entry_read (d : Slice Std.U8) (i : Std.Usize) : ∃ o, CacheEntryRecord.decode_at d i = ok o ∧
    ((∃ e, o = some e ∧ entryAt i.val + 152 ≤ d.val.length ∧ e.wire_offset.val = entryAt i.val ∧ Row (slot d.val i.val) (entryOf e.record)) ∨
      o = none ∧ ¬ (entryAt i.val + 152 ≤ d.val.length ∧ Fits (slot d.val i.val))) := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨o,run,place⟩ := entry_place i
  unfold CacheEntryRecord.decode_at
  simp only [global_simps]
  split_ifs at place with small
  · obtain ⟨a,rfl,av⟩ := place
    have sum := Std.Usize.checked_add_bv_spec a 152#usize
    cases e : Std.Usize.checked_add a 152#usize with
    | none =>
      rw [e] at sum
      have : Std.Usize.max < a.val + 152 := sum
      have e : lift (Std.Usize.checked_add a 152#usize) = ok none := congrArg ok e
      exact ⟨none,by follow [↓known run,↓known e],.inr ⟨rfl,by omega⟩⟩
    | some m =>
      rw [e] at sum
      have mv : m.val = a.val + 152 := sum.2.1
      have e : lift (Std.Usize.checked_add a 152#usize) = ok (some m) := congrArg ok e
      obtain ⟨o,get,spec⟩ := get_exact d a m
      split_ifs at spec with inside
      · obtain ⟨b,rfl,bv⟩ := spec
        rw [mv,Nat.add_sub_cancel_left,av] at bv
        have is : b.val = slot d.val i.val := bv
        have len : b.val.length = 152 := by rw [bv]; exact part_length _ _ _ (by omega)
        have stop : ∀ k, k ∈ [0,48,72,88,104,120,136] → ¬ (w64 b k).val ≤ Std.Usize.max → ¬ (entryAt i.val + 152 ≤ d.val.length ∧ Fits (slot d.val i.val)) :=
          fun k h big all => big (by rw [w64_val,is]; exact all.2 k h)
        follow [↓known run,↓known e,↓known get,↓step64 len,↓step32 len]
        split_ifs with f0 f1 f2 f3 f4 f5 f6
        · refine ⟨_,rfl,.inl ⟨_,rfl,by omega,av,?_⟩⟩
          rw [← is]
          constructor <;> simp only [entryOf,w64_val,w32_val,size_val f0,size_val f1,size_val f2,size_val f3,size_val f4,size_val f5,size_val f6,count_val,long_val]
        · exact ⟨_,rfl,.inr ⟨rfl,stop 136 (by decide) f6⟩⟩
        · exact ⟨_,rfl,.inr ⟨rfl,stop 120 (by decide) f5⟩⟩
        · exact ⟨_,rfl,.inr ⟨rfl,stop 104 (by decide) f4⟩⟩
        · exact ⟨_,rfl,.inr ⟨rfl,stop 88 (by decide) f3⟩⟩
        · exact ⟨_,rfl,.inr ⟨rfl,stop 72 (by decide) f2⟩⟩
        · exact ⟨_,rfl,.inr ⟨rfl,stop 48 (by decide) f1⟩⟩
        · exact ⟨_,rfl,.inr ⟨rfl,stop 0 (by decide) f0⟩⟩
      · subst spec
        exact ⟨none,by follow [↓known run,↓known e,↓known get],.inr ⟨rfl,by omega⟩⟩
  · subst place
    exact ⟨none,by follow [↓known run],.inr ⟨rfl,by omega⟩⟩

#print axioms entry_read
end CacheRows
