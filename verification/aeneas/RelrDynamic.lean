import RelrFields
import RelrLookup

/-! Follow the first PT_DYNAMIC segment. Read only complete 16-byte rows,
and stop before the first zero tag. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Reader
open decode
abbrev Entry := Std.U64 × Dyn

def rows (s : Slice Std.U8) : Nat → Nat → List Entry
  | _, 0 => []
  | p, n+1 =>
    let tag := field s p 8
    if tag = 0 then []
    else (scalar p, ⟨scalar tag, scalar (field s (p+8) 8)⟩) :: rows s (p+16) n

theorem add64 (x y : Std.U64) (h : x.val + y.val < 2^64) :
    (x + y : Result Std.U64) = ok (Std.U64.wrapping_add x y) ∧
    (Std.U64.wrapping_add x y).val = x.val + y.val := by
  have v : (Std.U64.wrapping_add x y).val = x.val + y.val := by
    rw [Std.U64.wrapping_add_val_eq, UScalar.size_def, Nat.mod_eq_of_lt (by exact h)]
  refine ⟨?_, v⟩
  have spec := UScalar.add_spec (x := x) (y := y) (by scalar_tac)
  cases e : (x + y : Result Std.U64) <;> rw [e] at spec <;> simp at spec
  exact congrArg ok (UScalar.val_eq_imp _ _ (spec.trans v.symm))

private theorem castPos (p : Std.U64) (fits : p.val ≤ Std.Usize.max) :
    ∃ i, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from p = ok (.Ok i) ∧
      i.val = p.val := by
  have spec := core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec p
  cases e : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from p <;>
    rw [e] at spec <;> simp at spec
  obtain ⟨i, rfl, eq⟩ := spec.1 fits
  exact ⟨i, rfl, eq⟩

abbrev runRows :=
  scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once_loop

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4096 in
theorem scanRows (s : Slice Std.U8) (start size p : Std.U64)
    (v : alloc.vec.Vec Entry) (n : Nat)
    (small : s.val.length + 16 < 2^64)
    (room : start.val + size.val ≤ s.val.length)
    (count : (start.val + size.val - p.val) / 16 = n)
    (pos : p.val ≤ start.val + size.val) (len : v.val.length ≤ p.val) :
    ∃ d, runRows s start size v p = ok (some d) ∧
      d.entries.val = v.val ++ rows s p.val n := by
  induction n generalizing p v with
  | zero =>
    obtain ⟨step, next⟩ := add64 p 16#u64 (by simp; omega)
    obtain ⟨endAdd, stop⟩ := add64 start size (by omega)
    have gt : ¬ Std.U64.wrapping_add p 16#u64 ≤ Std.U64.wrapping_add start size := by
      change (Std.U64.wrapping_add p 16#u64).val = p.val + 16 at next
      change ¬ (Std.U64.wrapping_add p 16#u64).val ≤ (Std.U64.wrapping_add start size).val
      omega
    refine ⟨⟨v⟩, ?_, by simp [rows]⟩
    unfold runRows scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once_loop
    rw [loop.eq_1]
    have width : UScalar.cast .U64 DYN_SIZE = 16#u64 := by
      rw [DYN_SIZE]
      apply UScalar.val_eq_imp
      scalar_tac
    simp only [scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once_loop.body,
      width, lift, step, endAdd, gt, ite_false, bind_ok]
  | succ n ih =>
    have max := s.property
    obtain ⟨step, next⟩ := add64 p 16#u64 (by simp; omega)
    change (Std.U64.wrapping_add p 16#u64).val = p.val + 16 at next
    obtain ⟨endAdd, stop⟩ := add64 start size (by omega)
    have le : Std.U64.wrapping_add p 16#u64 ≤ Std.U64.wrapping_add start size := by
      change (Std.U64.wrapping_add p 16#u64).val ≤ (Std.U64.wrapping_add start size).val
      omega
    obtain ⟨i, cast, hi⟩ := castPos p (by omega)
    obtain ⟨t, key, tag⟩ := read64 s i (by omega)
    obtain ⟨plus, vi⟩ := plusSize i 8#usize (by simp; omega)
    change (Std.Usize.wrapping_add i 8#usize).val = i.val + 8 at vi
    obtain ⟨a, word, val⟩ := read64 s (Std.Usize.wrapping_add i 8#usize) (by omega)
    rw [hi] at tag
    rw [vi, hi] at val
    have width : UScalar.cast .U64 DYN_SIZE = 16#u64 := by
      rw [DYN_SIZE]
      apply UScalar.val_eq_imp
      scalar_tac
    have null : IScalar.hcast .U64 bald_elf_types.DT_NULL = 0#u64 := by
      rw [bald_elf_types.DT_NULL]; rfl
    unfold runRows scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once_loop
    rw [loop.eq_1]
    simp only [scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once_loop.body,
      width, lift, step, endAdd, le, ite_true, cast, core.result.Result.ok,
      core.option.Try.branch, key, plus, word, null, bind_ok]
    by_cases z : t = 0#u64
    · subst t
      exact ⟨⟨v⟩, by simp, by simp [rows, ← tag]⟩
    · have nz : t.val ≠ 0 := by scalar_tac
      have push := alloc.vec.Vec.push_spec v (p, (⟨t,a⟩ : Dyn)) (by omega)
      cases e : alloc.vec.Vec.push v (p, (⟨t,a⟩ : Dyn)) <;> rw [e] at push <;> simp at push
      rename_i out
      obtain ⟨d, run, eq⟩ := ih (Std.U64.wrapping_add p 16#u64) out
        (by omega) (by omega) (by simp [push, next]; omega)
      refine ⟨d, ?_, ?_⟩
      · unfold runRows scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once_loop at run
        simpa [scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once_loop.body,
          z, e, step, width, endAdd, null, lift, core.result.Result.ok, core.option.Try.branch] using run
      · simp [eq, push, rows, next, ← tag, ← val, nz, asScalar]

end Relr.Extracted.Reader
