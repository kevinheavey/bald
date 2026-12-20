import FieldArithmetic
import FieldWords

/-! Relate the bytes that the Rust decoder receives to an unsigned
payload, then derive the signed interpretation from the same bits. -/
open Aeneas Aeneas.Std Result operands
namespace Evidence.Field

def offset (a : Four) : Std.I64 :=
  core.convert.num.FromI64I32.from (core.num.I32.from_le_bytes a)

theorem signRead (a : Four) : (offset a).val = sign (core.num.U32.from_le_bytes a).val := by
  rw [offset,core.convert.num.FromI64I32.from_val_eq]
  let b : BitVec 32 := (core.num.U32.from_le_bytes a).bv
  change b.toInt = sign b.toNat
  rw [BitVec.toInt_eq_toNat_cond,sign]
  split_ifs <;> omega

theorem value32 (a : Four) :
    (core.convert.num.FromU64U32.from (core.num.U32.from_le_bytes a)).val =
      word (core.num.U32.from_le_bytes a).val := by
  rw [core.convert.num.FromU64U32.from_val_eq]
  have h : (core.num.U32.from_le_bytes a).val < 4294967296 := by scalar_tac
  unfold word
  omega

theorem value64 (x : Std.U64) : x.val = word x.val := by
  have h : x.val < 18446744073709551616 := by scalar_tac
  unfold word
  omega

theorem tested (x s : Std.U64) (P : Prop) :
    (ok (some x) ⦃ r => r = some s ↔ P ⦄) ↔ (x.val = s.val ↔ P) := by
  rw [WP.spec_ok,Option.some.injEq]
  exact iff_congr ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩ Iff.rfl

end Evidence.Field
