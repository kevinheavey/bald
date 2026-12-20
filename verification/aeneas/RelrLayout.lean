import Layout

open Aeneas Aeneas.Std Result layout
namespace Relr.Extracted

theorem absent (hint size : Std.U64) (fit : Bool) :
    actual hint none size fit =
      ok (if fit then RelrPass.Ready none else RelrPass.Retry, hint) := by
  cases fit <;> rfl

/-- The writer and settlement multiply in opposite orders. The same bound
makes both the checked and wrapping operations exact. -/
theorem byteProduct (x y : Std.U64) (bound : x.val * y.val < 2^64) :
    (x * y : Result Std.U64) = ok (x.wrapping_mul y) ∧
    (x.wrapping_mul y).val = x.val * y.val := by
  have val : (x.wrapping_mul y).val = x.val * y.val := by
    rw [Std.U64.wrapping_mul_val_eq, UScalar.size_def]
    exact Nat.mod_eq_of_lt bound
  have spec := UScalar.mul_spec (x := x) (y := y) (by
    rw [UScalar.max_def, UScalarTy.U64_numBits_eq]
    omega)
  refine ⟨?_, val⟩
  cases e : (x * y : Result Std.U64) <;> rw [e] at spec <;> simp at spec
  exact congrArg ok (UScalar.val_eq_imp _ _ (spec.trans val.symm))

/-- Both the production vector and a borrowed table use the same decision.
Only the length comes from the AsRef implementation. -/
theorem settlePayload {T : Type} (inst : core.convert.AsRef T (Slice Std.U64))
    (payload : T) (words : Slice Std.U64) (view : inst.as_ref payload = ok words)
    (hint available w : Std.U64) (fit : Bool)
    (bound : words.val.length * w.val < 2^64) (width : 0 < w.val) :
    ∃ h : Std.U64, h.val = max available.val (words.val.length * w.val) ∧
      layout.settle inst hint (some ⟨available, payload⟩) w fit =
        ok (if words.val.length * w.val ≤ available.val ∧ fit then
            RelrPass.Ready (some payload) else RelrPass.Retry, h) := by
  let n := UScalar.cast .U64 words.len
  have len : n.val = words.val.length := by
    have lt := Nat.le_mul_of_pos_right words.val.length width
    unfold n
    rw [UScalar.cast_val_eq]
    simp
    omega
  let need := Std.U64.wrapping_mul n w
  obtain ⟨mul, amount⟩ := byteProduct n w (by rw [len]; exact bound)
  change (n * w : Result Std.U64) = ok need at mul
  change need.val = n.val * w.val at amount
  rw [len] at amount
  refine ⟨core.cmp.impls.OrdU64.max available need, ?_, ?_⟩
  · simp [core.cmp.impls.OrdU64.max, amount]
    split <;> omega
  · have pureMul : lift (Std.U64.wrapping_mul n w) = ok need := rfl
    have cast : lift (UScalar.cast .U64 words.len) = ok n := rfl
    simp only [layout.settle, settle_by,
      layout.settle.closure.Insts.CoreOpsFunctionFnOnceTupleShared1TUsize.call_once,
      view, EntrySize.bytes, bind_ok, cast]
    have maxOk : lift (core.cmp.impls.OrdU64.max available need) =
        ok (core.cmp.impls.OrdU64.max available need) := rfl
    simp [*]
    split <;> split <;> first | rfl | omega | simp_all

/-- Reservation growth and the exact payload selected by the real settlement call. -/
theorem settleTable (hint available w : Std.U64) (v : alloc.vec.Vec Std.U64) (fit : Bool)
    (bound : v.val.length * w.val < 2^64) (width : 0 < w.val) :
    ∃ h : Std.U64, h.val = max available.val (v.val.length * w.val) ∧
      actual hint (some ⟨available, v⟩) w fit =
        ok (if v.val.length * w.val ≤ available.val ∧ fit then
            RelrPass.Ready (some v) else RelrPass.Retry, h) := by
  have h := settlePayload (core.convert.AsRefVec _) v v.deref rfl hint available w fit
    (by simpa [alloc.vec.Vec.deref] using bound) width
  simpa [actual, alloc.vec.Vec.deref] using h

#print axioms settleTable
end Relr.Extracted
