import RelrReplay

/-! The checked arithmetic in the mapped writer and fixed-width file reader.
No precondition on the offsets, sizes or multiplication. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode

theorem mappedBounds (n : Std.Usize) (p : Std.U64) (k : Std.Usize) :
    write_fits n p k ⦃ b => b = decide (p.val + k.val ≤ n.val) ⦄ := by
  have max : n.val ≤ Std.Usize.max := by scalar_tac
  unfold write_fits
  apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec p)
  rintro r ⟨good, bad⟩
  by_cases room : p.val ≤ Std.Usize.max
  case neg =>
    rw [bad (by omega)]
    simp [core.result.Result.ok, core.option.Option.and_then, core.option.Option.is_none_or]
    omega
  obtain ⟨i, rfl, eq⟩ := good room
  simp only [core.result.Result.ok, core.option.Option.and_then,
    write_fits.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once, bind_ok]
  have add := Std.Usize.checked_add_bv_spec i k
  cases h : Std.Usize.checked_add i k with
  | none =>
    rw [h] at add
    change Std.Usize.max < i.val + k.val at add
    simp [core.option.Option.is_none_or]
    omega
  | some x =>
    rw [h] at add
    have e : x.val = i.val + k.val := add.2.1
    simp [core.option.Option.is_none_or,
      write_fits.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once, e, eq]

theorem arrayBounds (s : Replay.Bytes) (p count width : Std.Usize) :
    array_end s p count width ⦃ o => o.map UScalar.val =
      let stop := p.val + count.val * width.val
      if stop ≤ s.val.length then some stop else none ⦄ := by
  have mx := s.property
  have mul := Std.Usize.checked_mul_bv_spec count width
  unfold array_end
  cases eq : Std.Usize.checked_mul count width with
  | none =>
    rw [eq] at mul
    change Std.Usize.max < count.val * width.val at mul
    simp [lift, core.option.Try.branch, core.option.FromResidual.from_residual, show
      ¬p.val + count.val * width.val ≤ s.val.length by omega]
  | some delta =>
    rw [eq] at mul
    have d : delta.val = count.val * width.val := mul.2.1
    simp only [lift, core.option.Try.branch, bind_ok, range_end]
    have add := Std.Usize.checked_add_bv_spec p delta
    cases h : Std.Usize.checked_add p delta with
    | none =>
      rw [h] at add
      change Std.Usize.max < p.val + delta.val at add
      simp [core.option.Option.filter, show ¬p.val + count.val * width.val ≤ s.val.length by omega]
    | some x =>
      rw [h] at add
      have e : x.val = p.val + delta.val := add.2.1
      simp [core.option.Option.filter,
        range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once, e, d]

#print axioms mappedBounds
#print axioms arrayBounds
end Relr.Extracted
