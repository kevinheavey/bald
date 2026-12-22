import Straight
import PeDirectoryMerge

/-! A section merged into a PE directory becomes an alias of a part of it, and
keeps only the raw bytes that the directory has there. -/
open Aeneas Aeneas.Std Result bald_pe_directory_merge
namespace DirectoryAlias

/-- What `OutSec::raw_size` returns. -/
def rawSize (s : bald_pe_write_plan.OutSec) : Nat :=
  if s.has_raw then (s.initialized_size.getD s.size).val else 0

private theorem shifted (x y : Std.U64) : (x.val + y.val < 2 ^ 64 ∧ ∃ z, U64.checked_add x y = some z ∧
    z.val = x.val + y.val) ∨ (2 ^ 64 ≤ x.val + y.val ∧ U64.checked_add x y = none) := by
  have spec := Std.U64.checked_add_bv_spec x y
  cases h : U64.checked_add x y with
  | none => rw [h] at spec; right; exact ⟨by scalar_tac,rfl⟩
  | some z => rw [h] at spec; left; exact ⟨by scalar_tac,z,rfl,spec.2.1⟩

private theorem refuse (message : Str) : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
    (core.convert.FromSame Str) (.Err message) = ok (.Err message) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

/-- The alias covers `offset .. offset + size` of the directory, whose raw data
ends at `raw`. It is refused only when an address overflows. -/
theorem placed (source : bald_pe_write_plan.OutSec) (rva file raw offset : Std.U64) :
    ∃ r after, place_alias source rva file raw offset = ok (r,after) ∧
      (r = .Ok () ↔ rva.val + offset.val < 2 ^ 64 ∧ file.val + offset.val < 2 ^ 64) ∧
      (r = .Ok () → after.rva.val = rva.val + offset.val ∧ after.file_off.val = file.val + offset.val) ∧
      after.has_raw = decide (offset.val < raw.val) ∧
      rawSize after = min (offset.val + source.size.val) raw.val - offset.val ∧
      after.size = source.size ∧ after.name = source.name ∧ after.number = source.number ∧
      after.chars = source.chars ∧ after.align = source.align := by
  have rest : (core.num.U64.saturating_sub raw offset).val = raw.val - offset.val := by
    have small : raw.val < 2 ^ 64 := raw.bv.isLt
    change (BitVec.ofNat 64 (max 0 (raw.val - offset.val))).toNat = _
    rw [BitVec.toNat_ofNat]; omega
  have some_left : (core.num.U64.saturating_sub raw offset != 0#u64) = decide (offset.val < raw.val) := by
    have : core.num.U64.saturating_sub raw offset = 0#u64 ↔ ¬ offset.val < raw.val := by
      rw [UScalar.eq_equiv,rest]; change _ = 0 ↔ _; omega
    by_cases h : offset.val < raw.val <;> simp [bne,this,h]
  have kept (s : bald_pe_write_plan.OutSec) (raw_ : s.has_raw = decide (offset.val < raw.val))
      (size : s.initialized_size = some (core.cmp.impls.OrdU64.min (core.num.U64.saturating_sub raw offset) source.size)) :
      rawSize s = min (offset.val + source.size.val) raw.val - offset.val := by
    have least (a b : Std.U64) : (core.cmp.impls.OrdU64.min a b).val = min a.val b.val := by
      simp only [core.cmp.impls.OrdU64.min]; split_ifs <;> scalar_tac
    simp only [rawSize,raw_,size,Option.getD_some,least,rest]
    split_ifs with h <;> simp only [decide_eq_true_eq] at h <;> omega
  let left := core.num.U64.saturating_sub raw offset
  let cut := some (core.cmp.impls.OrdU64.min left source.size)
  rcases shifted rva offset with ⟨fit,a,add,av⟩ | ⟨far,add⟩
  · rcases shifted file offset with ⟨fit',b,add',bv⟩ | ⟨far',add'⟩
    · have run : place_alias source rva file raw offset = ok (.Ok (),
          {source with rva := a, file_off := b, has_raw := left != 0#u64, initialized_size := cut}) := by
        simp only [place_alias,lift,bind_ok,add,add',core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
        rfl
      exact ⟨_,_,run,⟨fun _ => ⟨fit,fit'⟩,fun _ => rfl⟩,fun _ => ⟨av,bv⟩,some_left,kept _ some_left rfl,
        rfl,rfl,rfl,rfl,rfl⟩
    · have run : ∃ e, place_alias source rva file raw offset = ok (.Err e,
          {source with rva := a, has_raw := left != 0#u64, initialized_size := cut}) := by
        simp only [place_alias,lift,bind_ok,add,add',core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,refuse]
        exact ⟨_,rfl⟩
      obtain ⟨e,run⟩ := run
      exact ⟨_,_,run,by simp; omega,by simp,some_left,kept _ some_left rfl,
        rfl,rfl,rfl,rfl,rfl⟩
  · have run : ∃ e, place_alias source rva file raw offset = ok (.Err e,
        {source with has_raw := left != 0#u64, initialized_size := cut}) := by
      simp only [place_alias,lift,bind_ok,add,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,refuse]
      exact ⟨_,rfl⟩
    obtain ⟨e,run⟩ := run
    exact ⟨_,_,run,by simp; omega,by simp,some_left,kept _ some_left rfl,
      rfl,rfl,rfl,rfl,rfl⟩

#print axioms placed
end DirectoryAlias
