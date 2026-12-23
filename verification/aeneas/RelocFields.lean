import Straight

/-! The numbers in ELF64 relocation records and in their 12-byte form. The generated `Rela` and `CompactRela` differ only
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

/-- A compact record keeps 20 bits of symbol above 12 bits of type. -/
def packed (offset info : Std.U32) (addend : Std.I32) : Row := ⟨offset.val,info.val / 2 ^ 12,info.val % 2 ^ 12,addend.val⟩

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

theorem one : (1#u32 <<< 12#u32 : Result Std.U32) = ok 4096#u32 := by rw [Straight.shlBy _ _ (by decide)]; rfl
theorem wone : Std.U32.wrapping_shl 1#u32 12#u32 = 4096#u32 := by decide
theorem mask : (4096#u32 - 1#u32 : Result Std.U32) = ok 4095#u32 := by rw [Straight.sub _ _ (by decide)]; rfl
theorem wmask : Std.U32.wrapping_sub 4096#u32 1#u32 = 4095#u32 := by decide

theorem right (x k : Std.U32) (n : Nat) (h : k.val = n) (small : n < 32) : ∃ y : Std.U32, x >>> k = ok y ∧
    Std.U32.wrapping_shr x k = y ∧ y.val = x.val / 2 ^ n := by
  refine ⟨_,Straight.shrBy x k (by rw [h]; exact small),Straight.shrU32By x k (by omega),?_⟩
  change (x.bv >>> k.val).toNat = x.bv.toNat / 2 ^ n
  rw [h,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

/-- Both parts of a compact record's `info` in the places where `r_info` has them. -/
theorem unpack (info : Std.U32) : ∃ (h : Std.U32) (u : Std.U64), info >>> 12#u32 = ok h ∧ Std.U32.wrapping_shr info 12#u32 = h ∧
    core.convert.num.FromU64U32.from h <<< 32#i32 = ok u ∧
    Std.U64.wrapping_shl (core.convert.num.FromU64U32.from h) (IScalar.hcast .U32 32#i32) = u ∧
    (u ||| core.convert.num.FromU64U32.from (info &&& 4095#u32)).val = 2 ^ 32 * (info.val / 2 ^ 12) + info.val % 2 ^ 12 := by
  have small := info.hmax
  change info.val < 2 ^ 32 at small
  obtain ⟨h,run,wrun,hv⟩ := right info 12#u32 12 rfl (by decide)
  have lv : (core.convert.num.FromU64U32.from (info &&& 4095#u32)).val = info.val % 2 ^ 12 := by
    have : (core.convert.num.FromU64U32.from (info &&& 4095#u32)).val = (info &&& 4095#u32).val := by simp
    rw [this,UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 12
  have hw : (core.convert.num.FromU64U32.from h).val = h.val := by simp
  refine ⟨h,_,run,wrun,Straight.shl _ 32#i32 (by decide),Straight.shlU64 _ 32#i32 (by decide),?_⟩
  rw [UScalar.val_or,lv]
  have s : (⟨(core.convert.num.FromU64U32.from h).bv <<< (32#i32 : Std.I32).toNat⟩ : Std.U64).val = h.val <<< 32 := by
    change ((core.convert.num.FromU64U32.from h).bv <<< 32).toNat = _
    rw [BitVec.toNat_shiftLeft]
    change (core.convert.num.FromU64U32.from h).val <<< 32 % 2 ^ 64 = _
    rw [hw,Nat.shiftLeft_eq]; omega
  rw [s,← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq,Nat.mul_comm,hv]

/-- The compact `info` made of a symbol and a type that fit. -/
theorem pack (sym kind : Std.U32) (s : sym.val < 2 ^ 20) (k : kind.val < 2 ^ 12) : ∃ u : Std.U32, sym <<< 12#u32 = ok u ∧
    Std.U32.wrapping_shl sym 12#u32 = u ∧ (u ||| kind).val = sym.val * 2 ^ 12 + kind.val := by
  refine ⟨_,Straight.shlBy sym 12#u32 (by decide),?_,?_⟩
  · exact (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg sym.bv.shiftLeft (Nat.mod_eq_of_lt (by decide)))
  · rw [UScalar.val_or]
    have v : (⟨sym.bv <<< (12#u32 : Std.U32).val⟩ : Std.U32).val = sym.val <<< 12 := by
      change (sym.bv <<< 12).toNat = _
      rw [BitVec.toNat_shiftLeft]
      change sym.val <<< 12 % 2 ^ 32 = _
      rw [Nat.shiftLeft_eq]; omega
    rw [v,← Nat.shiftLeft_add_eq_or_of_lt k,Nat.shiftLeft_eq]

end RelocFields
