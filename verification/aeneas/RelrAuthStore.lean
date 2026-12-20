import RelrAuthSites

/-! Mutating a borrowed range must write its replacement back into
the enclosing image. This covers an arbitrary file offset and both
byte orders, including on targets where usize is narrower than u64. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.AuthSites
open auth

abbrev Block := Std.Array Std.U8 8#usize

def wire (big : Bool) (word : Std.U64) : Block :=
  if big then core.num.U64.to_be_bytes word else core.num.U64.to_le_bytes word

def read (big : Bool) (bs : Block) : Std.U64 :=
  if big then core.num.U64.from_be_bytes bs else core.num.U64.from_le_bytes bs

theorem readWire (big : Bool) (word : Std.U64) : read big (wire big word) = word := by
  apply UScalar.eq_of_val_eq
  cases big
  · change ((BitVec.fromLEBytes ((core.num.U64.to_le_bytes word).val.map Std.U8.bv)).cast (by simp) : BitVec 64).toNat = _
    rw [BitVec.toNat_cast, core.num.U64.to_le_bytes, Array.from_val, List.map_map]
    change (BitVec.fromLEBytes (word.bv.toLEBytes.map id)).toNat = _
    rw [List.map_id, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]
    rfl
  · change ((BitVec.fromBEBytes ((core.num.U64.to_be_bytes word).val.map Std.U8.bv)).cast (by simp) : BitVec 64).toNat = _
    rw [BitVec.toNat_cast, BitVec.fromBEBytes, BitVec.toNat_cast, core.num.U64.to_be_bytes,
      Array.from_val, List.map_map]
    change (BitVec.fromLEBytes (word.bv.toLEBytes.reverse.map id).reverse).toNat = _
    rw [List.map_id, List.reverse_reverse, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]
    rfl

theorem borrow (s : Slice Std.U8) (a b : Std.Usize) (lo : a.val ≤ b.val) (hi : b.val ≤ s.val.length) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨a,b⟩
      ⦃ pair => ∃ part, pair.1 = some part ∧ part.val.length = b.val - a.val ∧
          ∀ t : Slice Std.U8, t.val.length = part.val.length →
            (pair.2 (some t)).val = s.val.setSlice! a.val t.val ⦄ := by
  simp [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeUsizeSlice.get_mut,
    lo, hi, List.slice, show b.val - a.val ≤ s.val.length - a.val by omega]
  intro t len
  simp [len]

theorem wordStore (s : Slice Std.U8) (pos x : Std.U64) (big : Bool)
    (room : pos.val + 8 ≤ s.val.length) :
    write_word s pos x big ⦃ r t =>
      r = .Ok () ∧ t.val = s.val.setSlice! pos.val (wire big x).val ⦄ := by
  have max := s.property
  unfold write_word
  apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec pos)
  rintro r ⟨okPos,_⟩
  obtain ⟨a,rfl,eq⟩ := okPos (by omega)
  have check := Std.Usize.checked_add_bv_spec a 8#usize
  cases h : Std.Usize.checked_add a 8#usize with
  | none =>
    rw [h] at check
    change Std.Usize.max < a.val + 8 at check
    omega
  | some b =>
    rw [h] at check
    have endEq : b.val = a.val + 8 := check.2.1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, h, lift, core.option.Option.ok_or_else]
    apply WP.spec_bind (borrow s a b (by omega) (by omega))
    rintro ⟨_,back⟩ ⟨part,has,len,put⟩
    simp only at has len put
    subst_vars
    have len' : part.val.length = 8 := by omega
    let src := Array.to_slice (wire big x)
    have size : src.val.length = part.val.length := by simp [src, Array.to_slice, len']
    simp only [uncurry, core.option.Option.ok_or_else_mut, core.result.Result.Insts.CoreOpsTry.branch_mut,
      bind_ok, ← apply_ite ok]
    apply WP.spec_bind (core.slice.Slice.copy_from_slice.step_spec _ part src size.symm)
    rintro _ rfl
    apply (WP.spec_ok _).mpr
    refine ⟨rfl, ?_⟩
    rw [put src size, eq]
    simp [src, Array.to_slice]

#print axioms readWire
#print axioms borrow
#print axioms wordStore
end Relr.Extracted.AuthSites
