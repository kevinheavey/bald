import RelrProgramBounds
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

-- Rust reads both fields before checking DT_NULL. Only complete records
-- promised by p_filesz have to be read, and none after the terminator.
def readable (s : Slice Std.U8) : Nat → Nat → Bool
  | _, 0 => true
  | p, n + 1 => decide (p + 16 ≤ s.val.length) && (field s p 8 == 0 || readable s (p + 16) n)

theorem readableInBounds (s : Slice Std.U8) (p n : Nat) (fits : p + n * 16 ≤ s.val.length) :
    readable s p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp [readable, show p + 16 ≤ s.val.length by omega, ih (p + 16) (by omega)]

set_option linter.unusedSimpArgs false in
set_option maxRecDepth 4096 in
theorem scanRows (s : Slice Std.U8) (start size p : Std.U64)
    (v : alloc.vec.Vec Entry) (n : Nat)
    (room : start.val + size.val + 16 < 2^64)
    (count : (start.val + size.val - p.val) / 16 = n)
    (pos : p.val ≤ start.val + size.val) (len : v.val.length ≤ p.val) :
    ∃ out, runRows s start size v p = ok out ∧
      out.map (·.entries.val) =
        if readable s p.val n then some (v.val ++ rows s p.val n) else none := by
  induction n generalizing p v with
  | zero =>
    obtain ⟨step, next⟩ := add64 p 16#u64 (by simp; omega)
    obtain ⟨endAdd, stop⟩ := add64 start size (by omega)
    have gt : ¬ Std.U64.wrapping_add p 16#u64 ≤ Std.U64.wrapping_add start size := by
      change (Std.U64.wrapping_add p 16#u64).val = p.val + 16 at next
      change ¬ (Std.U64.wrapping_add p 16#u64).val ≤ (Std.U64.wrapping_add start size).val
      omega
    refine ⟨some ⟨v⟩, ?_, by simp [readable, rows]⟩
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
    have width : UScalar.cast .U64 DYN_SIZE = 16#u64 := by
      rw [DYN_SIZE]
      apply UScalar.val_eq_imp
      scalar_tac
    by_cases fits : p.val + 16 ≤ s.val.length
    case neg =>
      refine ⟨none, ?_, by simp [readable, fits]⟩
      unfold runRows scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once_loop
      rw [loop.eq_1]
      simp only [scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once_loop.body,
        width, lift, step, endAdd, le, ite_true, bind_ok]
      by_cases index : p.val ≤ Std.Usize.max
      case neg =>
        have spec := core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec p
        cases cast : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from p <;>
          rw [cast] at spec <;> simp at spec
        have bad := spec.2
        rw [bad (by omega)]
        simp [core.result.Result.ok, core.option.Try.branch, core.option.FromResidual.from_residual]
      obtain ⟨i, cast, hi⟩ := castPos p index
      by_cases keyFits : i.val + 8 ≤ s.val.length
      · obtain ⟨t, key, _⟩ := read64 s i keyFits
        obtain ⟨plus, vi⟩ := plusSize i 8#usize (by simp; omega)
        change (Std.Usize.wrapping_add i 8#usize).val = i.val + 8 at vi
        have short := short64 s (i.wrapping_add 8#usize) (by omega)
        simp [cast, core.result.Result.ok, core.option.Try.branch, key, plus, short,
          core.option.FromResidual.from_residual]
      · simp [cast, core.result.Result.ok, core.option.Try.branch, short64 s i (by omega),
          core.option.FromResidual.from_residual]
    obtain ⟨i, cast, hi⟩ := castPos p (by omega)
    obtain ⟨t, key, tag⟩ := read64 s i (by omega)
    obtain ⟨plus, vi⟩ := plusSize i 8#usize (by simp; omega)
    change (Std.Usize.wrapping_add i 8#usize).val = i.val + 8 at vi
    obtain ⟨a, word, val⟩ := read64 s (Std.Usize.wrapping_add i 8#usize) (by omega)
    rw [hi] at tag
    rw [vi, hi] at val
    have null : IScalar.hcast .U64 bald_elf_types.DT_NULL = 0#u64 := by
      rw [bald_elf_types.DT_NULL]; rfl
    unfold runRows scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once_loop
    rw [loop.eq_1]
    simp only [scan.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3SegmentOptionDynamic.call_once_loop.body,
      width, lift, step, endAdd, le, ite_true, cast, core.result.Result.ok,
      core.option.Try.branch, key, plus, word, null, bind_ok]
    by_cases z : t = 0#u64
    · subst t
      exact ⟨some ⟨v⟩, by simp, by simp [rows, readable, fits, ← tag]⟩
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
      · simp [eq, push, rows, readable, fits, next, ← tag, ← val, nz, asScalar]

#print axioms scanRows

end Relr.Extracted.Reader
