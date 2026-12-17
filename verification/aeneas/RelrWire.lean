import RelrReplay

/-! Checked MIR uses addition and a shift. Unchecked MIR wraps both.
The unused tactic branches below are exercised in the other build. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode

def infoBits (r : Rela) : Nat := (r.sym.val <<< 32) ||| r.kind.val

def wire (r : Rela) : List Nat :=
  octets 8 r.offset.val ++ octets 8 (infoBits r) ++ octets 8 r.addend.bv.toNat

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
@[step] private theorem putUnsigned (s : Slice Std.U8) (p : Std.Usize) (v : Std.U64)
    (room : p.val + 8 ≤ s.val.length) :
    put_unsigned s p v ⦃ b => b = s.setSlice! p.val (core.num.U64.to_le_bytes v).val ⦄ := by
  unfold put_unsigned
  step
  have hi : i.val = p.val + 8 := by
    first
    | exact i_post
    | have fit : p.val + 8 < Std.Usize.size := by scalar_tac
      simp [i_post, Std.Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt fit]
  step*
  simp [*, Array.to_slice, core.num.U64.to_le_bytes]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
@[step] private theorem putSigned (s : Slice Std.U8) (p : Std.Usize) (v : Std.I64)
    (room : p.val + 8 ≤ s.val.length) :
    put_signed s p v ⦃ b => b = s.setSlice! p.val (core.num.I64.to_le_bytes v).val ⦄ := by
  unfold put_signed
  step
  have hi : i.val = p.val + 8 := by
    first
    | exact i_post
    | have fit : p.val + 8 < Std.Usize.size := by scalar_tac
      simp [i_post, Std.Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt fit]
  step*
  simp [*, Array.to_slice, core.num.I64.to_le_bytes]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem encodeRow (r : Rela) :
    r.encode ⦃ a => a.val.map UScalar.val = wire r ⦄ := by
  unfold Rela.encode
  step*
  simp only [lift, bind_ok]
  step*
  simp only [Array.to_slice_mut]
  step*
  simp [*, Slice.setSlice!, Array.to_slice, List.setSlice!, Edit.unsigned, Edit.signed, wire]
  have fit : r.sym.val <<< 32 < Std.U64.size := by
    have h : r.sym.val < 2^32 := r.sym.bv.isLt
    rw [Std.U64.size, Std.U64.numBits]
    change r.sym.val <<< 32 < 2^64
    rw [Nat.shiftLeft_eq]
    omega
  first
  | rw [Nat.mod_eq_of_lt fit]
  | have shifted :
        (Std.U64.wrapping_shl (core.convert.num.FromU64U32.from r.sym)
          (IScalar.hcast .U32 32#i32)).val = r.sym.val <<< 32 := by
      change (Std.U64.wrapping_shl (core.convert.num.FromU64U32.from r.sym) 32#u32).bv.toNat = _
      rw [Std.U64.wrapping_shl_bv_eq]
      change (r.sym.val <<< 32) % 2^64 = _
      rw [Std.U64.size, Std.U64.numBits] at fit
      exact Nat.mod_eq_of_lt fit
    rw [shifted]
  simp [infoBits, octets]

#print axioms encodeRow
end Relr.Extracted
