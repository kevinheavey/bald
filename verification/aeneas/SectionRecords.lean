import ApplyRow
import ApplyRun

/-! What the loop reads in a record of a table whose section it relocates in one part: its type, its symbol, and the place of the field in the section and in memory. -/
-- Some steps are for only one of the overflow modes.
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace Steps

theorem record_of {σ : Type} [Foreign σ] {S : Section (σ := σ)} (zero : S.base = 0#usize) {r : bald_elf_abi.Rela} {t n : Std.U32} {k : Std.Usize} (info : r.r_info.val = 2^32*n.val+t.val)
    (off : r.r_offset.val = k.val) : Apply.Record S r t n k where
  type := by
    have low : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = t.val := by
      have : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = r.r_info.val % 2^32 := by
        change r.r_info.val &&& (2^32-1) = _
        exact Nat.and_two_pow_sub_one_eq_mod _ _
      have small : t.val < 2^32 := t.hBounds
      omega
    obtain ⟨y,run,fits,-⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX))
    obtain ⟨z,rfl,is⟩ := fits (by rw [low]; have := t.hBounds; scalar_tac)
    have : z = t := (UScalar.eq_equiv _ _).mpr (is.trans low)
    subst this
    simp only [bald_elf_abi.Rela.rtype,run,core.result.Result.expect,lift,bind_ok,bind_tc_ok]
  symbol := by
    have shift : r.r_info >>> 32#i32 = ok ⟨r.r_info.bv >>> 32⟩ := Straight.shr r.r_info 32#i32 (by decide)
    have high : (⟨r.r_info.bv >>> 32⟩ : Std.U64).val = n.val := by
      change (r.r_info.bv >>> 32).toNat = _
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      have small : t.val < 2^32 := t.hBounds
      have info : r.r_info.bv.toNat = 2^32*n.val+t.val := info
      omega
    obtain ⟨y,run,fits,-⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec ⟨r.r_info.bv >>> 32⟩)
    obtain ⟨z,rfl,is⟩ := fits (by rw [high]; have := n.hBounds; scalar_tac)
    have : z = n := (UScalar.eq_equiv _ _).mpr (is.trans high)
    subst this
    simp only [bald_elf_abi.Rela.sym,shift,Straight.shrU64 _ 32#i32 (by decide),show (32#i32).toNat = 32 from rfl,run,core.result.Result.expect,lift,bind_ok,bind_tc_ok]
  offset := by
    apply (UScalar.eq_equiv _ _).mpr
    have small := k.hBounds
    have cast_ : (UScalar.cast .Usize r.r_offset : Std.Usize).val = k.val := by rw [UScalar.cast_val_eq,off]; exact Nat.mod_eq_of_lt small
    rw [zero,core.num.Usize.wrapping_sub_val_eq,cast_,show (0#usize : Std.Usize).val = 0 from rfl,Nat.sub_zero,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; exact small)

/-- The address of a field. -/
theorem place_of {σ : Type} [Foreign σ] {S : Section (σ := σ)} (zero : S.base = 0#usize) (r : bald_elf_abi.Rela) (t n : Std.U32) (k : Std.Usize) (v a : Std.I64) :
    Apply.At (Apply.input S r t n k v a).place (S.job.addr.val+k.val) := by
  have sum : (core.num.Usize.wrapping_add k 0#usize).val = k.val := by
    rw [core.num.Usize.wrapping_add_val_eq,show (0#usize : Std.Usize).val = 0 from rfl,Nat.add_zero]
    exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; exact k.hBounds)
  have cast_ : (UScalar.cast .U64 (core.num.Usize.wrapping_add k 0#usize) : Std.U64).val = k.val := by
    rw [UScalar.cast_val_eq,sum]
    refine Nat.mod_eq_of_lt ?_
    have small := k.hBounds
    rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits,h] at small ⊢ <;> omega
  have := Apply.Is.address S.job.addr (UScalar.cast .U64 (core.num.Usize.wrapping_add k 0#usize))
  rw [cast_] at this
  unfold Apply.input
  rw [zero]
  exact_mod_cast this

#print axioms record_of
#print axioms place_of
end Steps
