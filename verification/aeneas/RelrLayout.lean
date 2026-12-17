import Layout

open Aeneas Aeneas.Std Result layout
namespace Relr.Extracted

theorem absent (hint size : Std.U64) (fit : Bool) :
    actual hint none size fit =
      ok (if fit then RelrPass.Ready none else RelrPass.Retry, hint) := by
  cases fit <;> rfl

/-- Reservation growth and the exact payload selected by the real settlement call. -/
theorem settleTable (hint available w : Std.U64) (v : alloc.vec.Vec Std.U64) (fit : Bool)
    (bound : v.val.length * w.val < 2^64) (width : 0 < w.val) :
    ∃ h : Std.U64, h.val = max available.val (v.val.length * w.val) ∧
      actual hint (some ⟨available, v⟩) w fit =
        ok (if v.val.length * w.val ≤ available.val ∧ fit then
            RelrPass.Ready (some v) else RelrPass.Retry, h) := by
  let n := UScalar.cast .U64 (Slice.len (alloc.vec.Vec.deref v))
  have len : n.val = v.val.length := by
    have lt := Nat.le_mul_of_pos_right v.val.length width
    unfold n
    rw [UScalar.cast_val_eq]
    simp [alloc.vec.Vec.deref]
    omega
  let need := Std.U64.wrapping_mul n w
  have amount : need.val = v.val.length * w.val := by
    unfold need
    rw [Std.U64.wrapping_mul_val_eq, len, UScalar.size_def]
    exact Nat.mod_eq_of_lt bound
  refine ⟨core.cmp.impls.OrdU64.max available need, ?_, ?_⟩
  · simp [core.cmp.impls.OrdU64.max, amount]
    split <;> omega
  · have mul : (n * w : Result Std.U64) = ok need := by
      change UScalar.tryMk .U64 (n.val * w.val) = _
      have good : UScalar.check_bounds .U64 (n.val * w.val) := by
        apply (UScalar.check_bounds_eq_inBounds _ _).mpr
        rw [len]
        exact bound
      unfold UScalar.tryMk UScalar.tryMkOpt
      rw [dite_eq_left good]
      change ok _ = _
      congr 1
      apply UScalar.eq_of_val_eq
      rw [UScalar.ofNatCore_val_eq, amount, len]
    have pureMul : lift (Std.U64.wrapping_mul n w) = ok need := rfl
    have cast : lift (UScalar.cast .U64 (Slice.len (alloc.vec.Vec.deref v))) = ok n := rfl
    simp only [actual, layout.settle, settle_by,
      layout.settle.closure.Insts.CoreOpsFunctionFnOnceTupleShared1TUsize.call_once,
      alloc.vec.Vec.as_ref, EntrySize.bytes, bind_ok, cast]
    have maxOk : lift (core.cmp.impls.OrdU64.max available need) =
        ok (core.cmp.impls.OrdU64.max available need) := rfl
    simp [*]
    split <;> split <;> first | rfl | omega | simp_all

#print axioms settleTable
end Relr.Extracted
