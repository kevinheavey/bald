import PatchPlan

/-! The header of a patch blob, as its plan writes it. -/
open Aeneas Aeneas.Std Result
namespace PatchFront
open CacheImage CacheFields CacheWrites CacheBytes CacheEncode PatchHead PatchRows PatchTables PatchWrite PatchSections PatchPlan
open bald_input_cache_fingerprint bald_input_cache_fingerprint.bald_input_cache_types.patch_header
set_option linter.unusedSimpArgs false

private theorem opaque_bit : ∀ i o p : Bool, ∀ v : Std.U8, v.val = bit i + 2 * bit o + 4 * bit p → (v ||| 2#u8).val = bit i + 2 * bit true + 4 * bit p := by
  intro i o p v h
  have all : ∀ i o p : Bool, ∀ v : BitVec 8, v.toNat = bit i + 2 * bit o + 4 * bit p → (v ||| 2#8).toNat = bit i + 2 * bit true + 4 * bit p := by decide
  exact all i o p v.bv h

/-- One more bit in the mode is still the same header. -/
theorem stores_opaque {b : Bytes} {h : PatchBlobHeader} (len : b.length = 112) (st : Stores b h) {v : Std.U8} (here : b[24]? = some v) :
    Stores (put b 24 [v ||| 2#u8]) h := by
  have other : ∀ a n, (a + n ≤ 24 ∨ 25 ≤ a) → num (put b 24 [v ||| 2#u8]) a n = num b a n := fun a n apart => num_other8 _ _ _ _ _ (by omega) apart
  have value : num b 24 1 = v.val := by
    have : part b 24 1 = [v] := by
      apply List.ext_getElem?
      intro i
      simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop]
      cases i with
      | zero => simpa using here
      | succ i => simp
    rw [num,this]; simp [Stub.unsigned]
  constructor
  case mode =>
    obtain ⟨o,m⟩ := st.mode
    exact ⟨true,by rw [num_self8 _ _ _ (by omega)]; exact opaque_bit _ o _ v (value.symm.trans m)⟩
  case known => exact st.known
  all_goals rw [other _ _ (by omega)]
  exacts [st.sections,st.jobs,st.shdr,st.strtab,st.target,st.symtab,st.sizes,st.slots,st.symtabAt,st.dynamic,st.masked,st.frames,st.frameSection,st.frameCount,st.dynsymAt,st.aggregate,st.branches,
    st.tls,st.notes]

theorem get_mut_to (s : Slice Std.U8) (b : Std.Usize) (room : b.val ≤ s.val.length) :
    ∃ t back, core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s ⟨b⟩ = ok (some t,back) ∧
      t.val.length = b.val ∧ ∀ x : Slice Std.U8, x.val.length = b.val → (back (some x)).val = put s.val 0 x.val := by
  have i : b ≤ s.length := room
  simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeToUsizeSlice.get_mut,i,ite_true]
  refine ⟨_,_,rfl,by simp [List.slice]; omega,fun x len => ?_⟩
  have l : x.length = b.val := len
  simp [l,put]

/-- **The first 112 bytes store the header.** -/
theorem head_written (buf : Slice Std.U8) (h : PatchBlobHeader) (opaque_ : Bool) (small : Small h) (room : 112 ≤ buf.val.length) :
    ∃ e b, write_head buf h opaque_ = ok (.Ok (),e) ∧ b.length = 112 ∧ Stores b h ∧ At e.val 0 b ∧ Only (fun n => n < 112) buf.val e.val := by
  have start : PATCH_BLOB_HEADER_LEN = 112#usize := by simp only [global_simps]
  have mode : PATCH_MODE_OFFSET = 24#usize := by simp only [global_simps]
  have two : PATCH_OPAQUE = 2#u8 := by simp only [global_simps]
  obtain ⟨a,encode,stores⟩ := header_encoded h small
  have al : a.val.length = 112 := a.property
  obtain ⟨t,back,cut,tl,set⟩ := get_mut_to buf 112#usize room
  have same : (Std.Array.to_slice a).val = a.val := as_slice a
  obtain ⟨c,copy,is⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t (Std.Array.to_slice a) (tl.trans (congrArg List.length same |>.trans al).symm))
  subst is
  have ev := set (Std.Array.to_slice a) (by rw [same,al]; rfl)
  rw [same] at ev
  have here : At (put buf.val 0 a.val) 0 a.val := put_at _ _ _ (by omega)
  have new : Only (fun n => n < 112) buf.val (put buf.val 0 a.val) := (put_only _ _ _ (by omega)).more fun n => by omega
  cases opaque_
  · refine ⟨back (some (Std.Array.to_slice a)),a.val,?_,al,stores,by rw [ev]; exact here,by rw [ev]; exact new⟩
    unfold write_head
    follow [start,↓known cut,↓known (allow_some t),↓known (pass_ok t),↓known encode,↓known copy,Bool.false_eq_true,↓reduceIte]
  · generalize kept : back (some (Std.Array.to_slice a)) = b1 at ev
    have l1 : b1.val.length = buf.val.length := by rw [ev,put_length]
    obtain ⟨v,back1,cut1,is,set1⟩ := byte_mut b1 24#usize (by rw [l1]; exact Nat.lt_of_lt_of_le (by decide) room)
    have ev1 := set1 (v ||| 2#u8)
    have at24 : a.val[24]? = some v := by rw [← at_get here (by omega),Nat.zero_add,← ev]; exact is
    refine ⟨back1 (some (v ||| 2#u8)),put a.val 24 [v ||| 2#u8],?_,by rw [put_length,al],stores_opaque al stores at24,?_,?_⟩
    · unfold write_head
      follow [start,mode,two,↓known cut,↓known (allow_some t),↓known (pass_ok t),↓known encode,↓known copy,↓reduceIte,kept,↓known cut1,↓known (allow_some v),↓known (pass_ok v)]
    · rw [ev1,ev]
      refine ⟨?_,by simp only [put_length]; omega⟩
      have := put_part (put buf.val 0 a.val) [v ||| 2#u8] 0 112 24 (by simp) (by rw [put_length]; omega)
      have whole : part (put buf.val 0 a.val) 0 112 = a.val := by have := here.1; rwa [al] at this
      rw [put_length,al,← whole]
      rw [whole] at this ⊢
      simpa using this
    · rw [ev1,ev]
      exact new.trans ((put_only _ _ _ (by simp only [List.length_singleton,put_length]; exact Nat.lt_of_lt_of_le (by decide) room)).more fun n => by
        simp only [List.length_singleton]; intro h; exact Nat.lt_of_lt_of_le h.2 (by decide))

#print axioms head_written
