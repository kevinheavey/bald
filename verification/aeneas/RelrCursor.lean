import RelrOctets
import RelrBits
import RelrDecodeBounds

/-! Connect the mutable cursor and both uses of Rust's question-mark
operator to the checked decoder, including rejection after earlier words. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader

abbrev Chunk := Std.Array Std.U8 8#usize
abbrev word (a : Chunk) := core.num.U64.from_le_bytes a
abbrev cursorVal (c : decode.Cursor) := c.map UScalar.val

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

/-- The literal or bitmap origin, the mask and the exclusive end position
of a valid word. The first word must be a literal. -/
def fields (prev : Option Nat) (raw : Nat) : Nat × Nat × Nat :=
  if raw % 2 = 0 then (raw, 1, raw + 8)
  else (prev.getD 0, raw / 2, prev.getD 0 + 504)

set_option maxRecDepth 4096 in
theorem read (c : decode.Cursor) (a : Chunk) (ws : List Nat) :
    (decode.Cursor.read c a = ok (none, c) ∧
      checked (cursorVal c) ((word a).val :: ws) = none) ∨
    ∃ (base bits next : Std.U64) (n : Nat),
      decode.Cursor.read c a = ok (some ⟨base, bits⟩, some next) ∧
      n ≤ 63 ∧ base.val + 8*n < 2^64 ∧ bits.val < 2^n ∧
      (base.val, bits.val, next.val) = fields (cursorVal c) (word a).val ∧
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
      refine .inr ⟨word a, 1#u64, next, 1, rfl, by decide, room, by decide, ?_, fun _ => rfl, ?_⟩
      · simp [fields, lit, bound.2.1]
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
        refine .inr ⟨b, bits, next, 63, rfl, le_rfl, room, ?_, ?_, by simp, ?_⟩
        · have := Std.U64.lt_succ_max (word a); omega
        · simp [fields, lit, half, bound.2.1]
        · simp only [ite_eq_left room, bound.2.1, half]

/-- X77. An arbitrary field read rejects exactly when the mathematical
cursor check fails, preserving the old cursor. On success the iterator
visits precisely the loader's addresses. One word needs at most 63 pushes,
independently of the length of the surrounding table. -/
theorem visitWord (c : decode.Cursor) (a : Chunk) :
    let raw := value (a.val.map UScalar.val)
    let prior := cursorVal c
    if readable prior [raw] then
      ∃ (base bits next : Std.U64) (out : Places),
        decode.Cursor.read c a = ok (some ⟨base, bits⟩, some next) ∧
        (base.val, bits.val, next.val) = fields prior raw ∧
        decode.decode_loop0_loop0 ⟨base, bits⟩ (alloc.vec.Vec.new Std.U64) = ok out ∧
        values out = load 8 (prior.getD 0) [raw]
    else decode.Cursor.read c a = ok (none, c) := by
  dsimp only
  rw [← wordValue]
  rcases read c a [] with ⟨bad, reject⟩ |
    ⟨base, bits, next, n, good, width, room, fit, desc, _, accept⟩
  · rw [checkedSpec] at reject
    split at reject
    · contradiction
    · rename_i no
      rw [ite_eq_right no]
      exact bad
  · rw [checkedSpec] at accept
    simp only [checked, Option.map_some, List.append_nil] at accept
    split at accept
    · rename_i yes
      rw [ite_eq_left yes]
      rcases bitmapLoop base bits (alloc.vec.Vec.new Std.U64) n width room fit with
        ⟨out, ran, visits⟩ | ⟨_, tooMany⟩
      · exact ⟨base, bits, next, out, good, desc, ran, by
          simpa [values] using visits.trans (by simp [values, Option.some.inj accept])⟩
      · have bound := RustDecode.expanded_length n base.val bits.val
        simp [values] at tooMany
        scalar_tac
    · contradiction

#print axioms visitWord
end Relr.Extracted.Reader
