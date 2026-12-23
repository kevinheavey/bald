import OutputRecordCopy
import Straight

/-! The bytes that a writer may keep lie inside their section and inside the file. The checks agree with
arithmetic on unbounded numbers, so an overflow never passes for a small range. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_output_record_copy coverage
namespace FileRanges
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem sum (x y : Std.U64) : match U64.checked_add x y with
    | some z => z.val = x.val + y.val ∧ x.val + y.val < 2 ^ 64
    | none => 2 ^ 64 ≤ x.val + y.val := by
  have h := U64.checked_add_bv_spec x y
  cases e : U64.checked_add x y <;> rw [e] at h <;> scalar_tac

private theorem product (x y : Std.U64) : match U64.checked_mul x y with
    | some z => z.val = x.val * y.val ∧ x.val * y.val < 2 ^ 64
    | none => 2 ^ 64 ≤ x.val * y.val := by
  have h := U64.checked_mul_bv_spec x y
  cases e : U64.checked_mul x y with
  | none => rw [e] at h; simp only at h ⊢; rw [U64.max_eq] at h; omega
  | some z => rw [e] at h; simp only at h ⊢; rw [U64.max_eq] at h; omega

/-- A section without file bytes gives no range. -/
theorem new_exact (s : bald_layout_merge_types.OutputSection) :
    FileBackedSection.new s = ok (if s.sh_type = bald_elf_types.SHT_NOBITS then none else some s) := by
  by_cases h : s.sh_type = bald_elf_types.SHT_NOBITS <;>
    simp [FileBackedSection.new,bald_layout_merge_types.OutputSection.is_nobits,h]

/-- The records at the start of a section, for any record size. -/
theorem prefix_exact (s : bald_layout_merge_types.OutputSection) (count : Std.U64) (stride : Std.Usize) (file : Std.U64) :
    ∃ r, FileBackedSection.prefix s count stride file = ok r ∧
      if count.val * stride.val ≤ s.size.val ∧ s.offset.val + count.val * stride.val ≤ file.val
      then ∃ e : Std.U64, r = .Ok (s.offset,e) ∧ e.val = s.offset.val + count.val * stride.val
      else ∃ m, r = .Err m := by
  have wide : (UScalar.cast .U64 stride).val = stride.val := by
    apply UScalar.cast_val_mod_pow_of_inBounds_eq; exact lt_of_lt_of_le stride.hBounds (Nat.pow_le_pow_right (by decide) (by cases System.Platform.numBits_eq <;> simp [*]))
  have p := product count (UScalar.cast .U64 stride)
  rw [wide] at p
  have fb : file.val < 2 ^ 64 := file.hBounds
  have sb : s.size.val < 2 ^ 64 := s.size.hBounds
  unfold FileBackedSection.prefix expected_end
  simp only [bald_address_domains.FileOffset.get,lift,bind_ok,bind_tc_ok,uncurry]
  cases e : U64.checked_mul count (UScalar.cast .U64 stride) with
  | none =>
    rw [e] at p
    dsimp only at p
    refine ⟨.Err (toStr "relative prefix size overflows"),?_,?_⟩
    · simp only [uncurry,lift,ite_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]
    · rw [ite_eq_right (by omega)]; exact ⟨_,rfl⟩
  | some n =>
    rw [e] at p
    obtain ⟨en,pn⟩ := p
    have q := sum s.offset n
    cases f : U64.checked_add s.offset n with
    | none =>
      rw [f] at q
      dsimp only at q
      refine ⟨.Err (toStr "relative prefix end overflows"),?_,?_⟩
      · simp only [f,uncurry,lift,ite_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]
      · rw [ite_eq_right (by omega)]; exact ⟨_,rfl⟩
    | some z =>
      rw [f] at q
      obtain ⟨ez,qz⟩ := q
      obtain ⟨d,sub,wrap,ed⟩ := Straight.minus64 z s.offset (by omega)
      have ed : d.val = n.val := by omega
      by_cases h : d > s.size
      · have h' : s.size.val < d.val := h
        refine ⟨.Err (toStr "relative prefix exceeds its output section or file data"),?_,?_⟩
        · simp only [f,sub,wrap,h,uncurry,lift,ite_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
        · rw [ite_eq_right (by omega)]; exact ⟨_,rfl⟩
      · have h' : ¬ s.size.val < d.val := h
        by_cases g : z > file
        · have g' : file.val < z.val := g
          refine ⟨.Err (toStr "relative prefix exceeds its output section or file data"),?_,?_⟩
          · simp only [f,sub,wrap,h,g,uncurry,lift,ite_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
          · rw [ite_eq_right (by omega)]; exact ⟨_,rfl⟩
        · have g' : ¬ file.val < z.val := g
          refine ⟨.Ok (s.offset,z),?_,?_⟩
          · simp only [f,sub,wrap,h,g,uncurry,lift,ite_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
          · rw [ite_eq_left (by omega)]; exact ⟨z,rfl,by omega⟩

/-- Part of a section, which may be empty. -/
theorem unwind_exact (s : bald_layout_merge_types.OutputSection) (base size file : Std.U64) :
    ∃ r, FileBackedSection.unwind s base size file = ok r ∧
      if base.val + size.val ≤ s.size.val ∧ s.offset.val + base.val + size.val ≤ file.val
      then if size.val = 0 then r = .Ok none
        else ∃ a b : Std.U64, r = .Ok (some (a,b)) ∧ a.val = s.offset.val + base.val ∧ b.val = a.val + size.val
      else ∃ m, r = .Err m := by
  have fb : file.val < 2 ^ 64 := file.hBounds
  have sb : s.size.val < 2 ^ 64 := s.size.hBounds
  have p := sum base size
  have order (x y : Std.U64) : core.cmp.PartialOrd.gt.trait_default bald_address_domains.FileOffset.Insts.CoreCmpPartialOrdFileOffset x y = ok (decide (y.val < x.val)) := by
    simp only [core.cmp.PartialOrd.gt.trait_default,core.cmp.PartialOrd.gt.default,core.cmp.PartialOrd.gt_body,bald_address_domains.FileOffset.Insts.CoreCmpPartialOrdFileOffset,
      bald_address_domains.FileOffset.Insts.CoreCmpPartialOrdFileOffset.partial_cmp,bald_address_domains.FileOffset.Insts.CoreCmpOrd.cmp,
      core.cmp.impls.OrdU64.cmp,bind_ok,bind_tc_ok]
    rcases lt_trichotomy x.val y.val with k | k | k <;> simp [compare,compareOfLessAndEq,k,Nat.lt_asymm,Nat.ne_of_gt,Nat.le_of_lt,Nat.not_lt.mpr]
  have below (x y : Std.U64) : core.cmp.PartialOrd.lt.trait_default bald_address_domains.FileOffset.Insts.CoreCmpPartialOrdFileOffset x y = ok (decide (x.val < y.val)) := by
    simp only [core.cmp.PartialOrd.lt.trait_default,core.cmp.PartialOrd.lt.default,core.cmp.PartialOrd.lt_body,bald_address_domains.FileOffset.Insts.CoreCmpPartialOrdFileOffset,
      bald_address_domains.FileOffset.Insts.CoreCmpPartialOrdFileOffset.partial_cmp,bald_address_domains.FileOffset.Insts.CoreCmpOrd.cmp,
      core.cmp.impls.OrdU64.cmp,bind_ok,bind_tc_ok]
    rcases lt_trichotomy x.val y.val with k | k | k <;> simp [compare,compareOfLessAndEq,k,Nat.lt_asymm,Nat.ne_of_gt,Nat.le_of_lt,Nat.not_lt.mpr]
  unfold FileBackedSection.unwind
  simp only [bald_address_domains.FileOffset.checked_add,bald_address_domains.FileOffset.get,bald_address_domains.FileOffset.new,lift,bind_ok,bind_tc_ok]
  cases e : U64.checked_add base size with
  | none =>
    rw [e] at p
    dsimp only at p
    refine ⟨.Err (toStr "EH extent overflows"),?_,?_⟩
    · simp only [uncurry,lift,ite_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]
    · rw [ite_eq_right (by omega)]; exact ⟨_,rfl⟩
  | some w =>
    rw [e] at p
    obtain ⟨ew,pw⟩ := p
    by_cases h : w > s.size
    · have h' : s.size.val < w.val := h
      refine ⟨.Err (toStr "EH extent exceeds its output section"),?_,?_⟩
      · simp only [h,uncurry,lift,ite_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
      · rw [ite_eq_right (by omega)]; exact ⟨_,rfl⟩
    have h' : ¬ s.size.val < w.val := h
    have q := sum s.offset base
    cases f : U64.checked_add s.offset base with
    | none =>
      rw [f] at q
      dsimp only at q
      refine ⟨.Err (toStr "EH offset overflows"),?_,?_⟩
      · simp only [f,h,uncurry,lift,ite_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]
      · rw [ite_eq_right (by omega)]; exact ⟨_,rfl⟩
    | some a =>
      rw [f] at q
      obtain ⟨ea,qa⟩ := q
      have r := sum a size
      cases g : U64.checked_add a size with
      | none =>
        rw [g] at r
        dsimp only at r
        refine ⟨.Err (toStr "EH file range overflows"),?_,?_⟩
        · simp only [f,g,h,uncurry,lift,ite_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]
        · rw [ite_eq_right (by omega)]; exact ⟨_,rfl⟩
      | some b =>
        rw [g] at r
        obtain ⟨eb,rb⟩ := r
        by_cases i : file.val < b.val
        · refine ⟨.Err (toStr "EH exceeds output file data"),?_,?_⟩
          · simp only [f,g,h,i,order,decide_true,uncurry,lift,ite_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
          · rw [ite_eq_right (by omega)]; exact ⟨_,rfl⟩
        · refine ⟨.Ok (if a.val < b.val then some (a,b) else none),?_,?_⟩
          · simp only [f,g,h,i,order,below,decide_false,Bool.false_eq_true,core.bool.Bool.then_some,decide_eq_true_eq,uncurry,lift,ite_true,ite_false,bind_ok,bind_tc_ok,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
          · rw [ite_eq_left (by omega)]
            by_cases z : size.val = 0
            · rw [ite_eq_left z,ite_eq_right (by omega)]
            · rw [ite_eq_right z,ite_eq_left (by omega)]; exact ⟨a,b,rfl,ea,eb⟩

#print axioms new_exact
#print axioms prefix_exact
#print axioms unwind_exact
end FileRanges
