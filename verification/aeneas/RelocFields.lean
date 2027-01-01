import RelocWord

/-! The numbers in ELF64 relocation records and in their 8-byte form. The generated `Rela` and `CompactRela` differ only
in their namespace between crates, so these lemmas speak about the integers in the fields. -/
open Aeneas Aeneas.Std Result
namespace RelocFields

/-- A relocation record as numbers. -/
structure Row where
  offset : Nat
  sym : Nat
  kind : Nat
  addend : Int
deriving DecidableEq

/-- `r_info` keeps the symbol above 32 bits of type. -/
def wide (offset info : Std.U64) (addend : Std.I64) : Row := ⟨offset.val,info.val / 2 ^ 32,info.val % 2 ^ 32,addend.val⟩

/-- Bits 0–9 hold the type and 32–47 hold the symbol, in their ELF positions.
The offset occupies bits 10–31, and the signed addend occupies bits 48–63. -/
def packed (word : Std.U64) : Row :=
  wide ⟨((word.bv.setWidth 32) >>> 10).setWidth 64⟩
    ⟨word.bv &&& RelocWord.mask⟩ ⟨word.bv.sshiftRight 48⟩

theorem wide_inj {o i o' i' : Std.U64} {a a' : Std.I64} (h : wide o i a = wide o' i' a') : o = o' ∧ i = i' ∧ a = a' := by
  simp only [wide,Row.mk.injEq] at h
  exact ⟨UScalar.eq_of_val_eq h.1,UScalar.eq_of_val_eq (by omega),IScalar.eq_of_val_eq h.2.2.2⟩

theorem narrow (x : Std.U64) (h : x.val < 2 ^ 32) :
    ∃ y : Std.U32, core.convert.num.TryFromU32U64.try_from x = ok (.Ok y) ∧ y.val = x.val := by
  obtain ⟨r,go,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec x)
  obtain ⟨y,rfl,yv⟩ := fits (by scalar_tac)
  exact ⟨y,go,yv⟩

theorem symbol (x : Std.U64) : ∃ (w : Std.U64) (y : Std.U32), x >>> 32#i32 = ok w ∧
    Std.U64.wrapping_shr x (IScalar.hcast .U32 32#i32) = w ∧
    core.convert.num.TryFromU32U64.try_from w = ok (.Ok y) ∧ y.val = x.val / 2 ^ 32 ∧ w.val = x.val / 2 ^ 32 := by
  have small := x.hmax
  change x.val < 2 ^ 64 at small
  have v : (⟨x.bv >>> (32#i32 : Std.I32).toNat⟩ : Std.U64).val = x.val / 2 ^ 32 := by
    change (x.bv >>> 32).toNat = x.bv.toNat / 2 ^ 32
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  obtain ⟨y,go,yv⟩ := narrow _ (by rw [v]; omega)
  exact ⟨_,y,Straight.shr x 32#i32 (by decide),Straight.shrU64 x 32#i32 (by decide),go,yv.trans v,v⟩

theorem kind (x : Std.U64) : ∃ y : Std.U32,
    core.convert.num.TryFromU32U64.try_from (x &&& core.convert.num.FromU64U32.from core.num.U32.MAX) = ok (.Ok y) ∧
    y.val = x.val % 2 ^ 32 := by
  have v : (x &&& core.convert.num.FromU64U32.from core.num.U32.MAX : Std.U64).val = x.val % 2 ^ 32 := by
    have m : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2 ^ 32 - 1 := by
      have : (core.convert.num.FromU64U32.from core.num.U32.MAX).val = core.num.U32.MAX.val := by simp
      rw [this]; decide +kernel
    rw [UScalar.val_and,m,Nat.and_two_pow_sub_one_eq_mod]
  obtain ⟨y,go,yv⟩ := narrow _ (by rw [v]; omega)
  exact ⟨y,go,yv.trans v⟩

end RelocFields
