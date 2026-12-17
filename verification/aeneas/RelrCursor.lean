import RelrBits

/-! Connect the mutable cursor and both uses of Rust's question-mark
operator to the checked decoder, including rejection after earlier words. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader

abbrev Chunk := Std.Array Std.U8 8#usize
abbrev word (a : Chunk) := core.num.U64.from_le_bytes a
abbrev cursorVal (c : decode.Cursor) := c.map UScalar.val

theorem little (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes bs).toNat = value (bs.map BitVec.toNat) := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    rw [BitVec.fromLEBytes, BitVec.toNat_or, List.map_cons, value,
      BitVec.toNat_setWidth_of_le (by simp), BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth_of_le (by simp), Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    · rw [ih, Nat.or_comm, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt x.isLt, Nat.add_comm]
    · rw [List.length_cons, Nat.mul_succ 8 xs.length, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right (BitVec.fromLEBytes xs).isLt (by decide)

theorem wordValue (a : Chunk) : (word a).val = value (a.val.map UScalar.val) := by
  change ((BitVec.fromLEBytes (a.val.map Std.U8.bv)).cast (by simp)).toNat = _
  rw [BitVec.toNat_cast, little, List.map_map]
  rfl

private theorem direct (c : decode.Cursor) (a : Chunk) (lit : (word a).val % 2 = 0) :
    decode.Cursor.read c a =
      ok (match Std.U64.checked_add (word a) 8#u64 with
        | some next => (some ⟨word a, 1#u64⟩, some next)
        | none => (none, c)) := by
  cases h : Std.U64.checked_add (word a) 8#u64 <;>
    simp [decode.Cursor.read, lift, lit, h, core.option.Try.branch,
      core.option.FromResidual.from_residual]

private theorem tagged (c : decode.Cursor) (a : Chunk) (odd : (word a).val % 2 ≠ 0) :
    decode.Cursor.read c a =
      ok (match c with
        | none => (none, none)
        | some base =>
          match Std.U64.checked_add base 504#u64 with
          | some next => (some ⟨base, ⟨(word a).bv >>> 1⟩⟩, some next)
          | none => (none, c)) := by
  have neq : (word a).val % 2 = 1 := by omega
  have mul : (63#u64 * 8#u64 : Result Std.U64) = ok 504#u64 := by rfl
  have wrap : Std.U64.wrapping_mul 63#u64 8#u64 = 504#u64 := by rfl
  have shr : (word a >>> 1#i32 : Result Std.U64) = ok ⟨(word a).bv >>> 1⟩ := by rfl
  have raw : Std.U64.wrapping_shr (word a) (IScalar.hcast .U32 1#i32) =
      ⟨(word a).bv >>> 1⟩ := by rfl
  cases c with
  | none => simp [decode.Cursor.read, lift, odd, core.option.FromResidual.from_residual]
  | some b =>
    cases h : Std.U64.checked_add b 504#u64 <;>
      simp [*, decode.Cursor.read, lift, decode.Bitmap.take, core.option.Try.branch,
        core.option.FromResidual.from_residual]

set_option maxRecDepth 4096 in
theorem read (c : decode.Cursor) (a : Chunk) (ws : List Nat) :
    (decode.Cursor.read c a = ok (none, c) ∧
      checked (cursorVal c) ((word a).val :: ws) = none) ∨
    ∃ (base bits next : Std.U64) (n : Nat),
      decode.Cursor.read c a = ok (some ⟨base, bits⟩, some next) ∧
      n ≤ 63 ∧ base.val + 8*n < 2^64 ∧ bits.val < 2^n ∧
      (c = none → expand 8 n base.val bits.val = [base.val]) ∧
      checked (cursorVal c) ((word a).val :: ws) =
        (checked (some next.val) ws).map (expand 8 n base.val bits.val ++ ·) := by
  by_cases lit : (word a).val % 2 = 0
  · simp only [direct c a lit, checked, ite_eq_left lit]
    have bound := Std.U64.checked_add_bv_spec (word a) 8#u64
    cases h : Std.U64.checked_add (word a) 8#u64 with
    | none =>
      simp only [h, Std.U64.max_eq, show (8#u64).val = 8 by simp] at bound
      change 2^64 - 1 < (word a).val + 8 at bound
      exact .inl ⟨rfl, ite_eq_right (by omega)⟩
    | some next =>
      simp only [h, Std.U64.max_eq, show (8#u64).val = 8 by simp] at bound
      have room : (word a).val + 8 < 2^64 := Nat.lt_succ_of_le bound.1
      refine .inr ⟨word a, 1#u64, next, 1, rfl, by decide, room, by decide, fun _ => rfl, ?_⟩
      rw [ite_eq_left room, bound.2.1]
      rfl
  · simp only [tagged c a lit, checked, ite_eq_right lit]
    cases c with
    | none => exact .inl ⟨rfl, rfl⟩
    | some b =>
      dsimp only [cursorVal, Option.map_some]
      have bound := Std.U64.checked_add_bv_spec b 504#u64
      cases h : Std.U64.checked_add b 504#u64 with
      | none =>
        simp only [h, Std.U64.max_eq, show (504#u64).val = 504 by simp] at bound
        change 2^64 - 1 < b.val + 504 at bound
        left
        exact ⟨rfl, ite_eq_right (by omega)⟩
      | some next =>
        simp only [h, Std.U64.max_eq, show (504#u64).val = 504 by simp] at bound
        have room : b.val + 504 < 2^64 := Nat.lt_succ_of_le bound.1
        let bits : Std.U64 := ⟨(word a).bv >>> 1⟩
        have half : bits.val = (word a).val / 2 := by
          change ((word a).bv >>> 1).toNat = _
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
        refine .inr ⟨b, bits, next, 63, rfl, le_rfl, room, ?_, by simp, ?_⟩
        · have := Std.U64.lt_succ_max (word a); omega
        · simp only [ite_eq_left room, bound.2.1, half]

end Relr.Extracted.Reader
