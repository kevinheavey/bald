import PatchPolicy.Funs

/-! Section admission in the production cache patcher. The result is
derived from the two fingerprints, even on paths where the output
comparison or the table lookup would fail if evaluated. -/
namespace LinkPatch.Admission
open Aeneas Aeneas.Std Result PatchPolicy PatchPolicy.bald_input_fingerprint
open PatchPolicy.bald_input_patch_compare

def action (flags : Nat) (same stable : Bool) (c : Comparison) (table : Result (Option Table)) :
    Result (Option Edit) := do
  let kind ← if same then table else ok none
  match kind with
  | none =>
    if flags &&& 1 = 0 then ok none
    else if stable then ok (some (.Restore c)) else ok (some .Resize)
  | some t => ok (some (.Defer t))

def decideEdit (old : Previous) (s : SecFp) (compare : Result Comparison)
    (table : Result (Option Table)) : Result (Option Edit) := do
  let same := decide (s.body.len.val = old.size.val)
  if s.body.len.val > UScalar.max .U32 then ok none
  else if old.flags.val &&& 128 ≠ 0 then ok (if same then some .Skip else none)
  else
    let stable := same && s.winhash == old.winhash
    let check ← match old.check with
      | .Ignored => ok Comparison.Unchanged
      | .Aggregate => ok Comparison.Unchanged
      | .Hashed => ok (if same && s.sechash == old.sechash then .Unchanged else .Changed)
      | .Output => if stable then compare else ok .Changed
    match check with
    | .Unchanged => ok (some .Skip)
    | _ => action old.flags.val same stable check table

set_option maxHeartbeats 4000000

/-- Equality of computations, including the absence of calls on the
zero-copy, aggregated, ignored and matching-hash branches. -/
theorem examine {F T : Type} (read : core.ops.function.FnOnce F Unit Comparison)
    (which : core.ops.function.FnOnce T Unit (Option Table)) (old : Previous)
    (s : SecFp) (f : F) (t : T) :
    PatchPolicy.inspect read which old s f t =
      decideEdit old s (read.call_once f ()) (which.call_once t ()) := by
  simp only [PatchPolicy.inspect,core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
    core.num.tryFromUScalar,decideEdit,gt_iff_lt,← Nat.not_le]
  by_cases bound : s.body.len.val ≤ UScalar.max .U32
  · have size : (UScalar.cast .U32 s.body.len).val = s.body.len.val := by
      rw [UScalar.cast_val_eq,UScalarTy.U32_numBits_eq,Nat.mod_eq_of_lt]
      rw [UScalar.max_U32_eq] at bound
      exact Nat.lt_succ_of_le bound
    simp only [bound,ite_true,not_true,ite_false,bind_ok,core.result.Result.ok,
      core.option.Try.branch,lift]
    simp only [bne_iff_ne,ne_eq,UScalar.eq_equiv,size]
    by_cases copy : old.flags.val &&& 128 = 0
    · cases ck : old.check <;> by_cases len : s.body.len.val = old.size.val <;>
        simp [action,UScalar.eq_equiv,copy,len]
      · split <;> rfl
      · split
        · apply congrArg (Std.bind (read.call_once f ()))
          funext c
          cases c <;> rfl
        · rw [bind_ok]
          rfl
    · by_cases len : s.body.len.val = old.size.val <;> simp [copy,len]
  · simp only [bound,ite_false,not_false_eq_true,ite_true,bind_ok,core.result.Result.ok,
      core.option.Try.branch,core.option.FromResidual.from_residual]

/-- The new size must be representable before either call is made.
Even a matching low word or a marker cannot bypass this check. -/
theorem oversize {F T : Type} (read : core.ops.function.FnOnce F Unit Comparison)
    (which : core.ops.function.FnOnce T Unit (Option Table)) (old : Previous)
    (s : SecFp) (f : F) (t : T) (large : UScalar.max .U32 < s.body.len.val) :
    PatchPolicy.inspect read which old s f t = ok none := by
  rw [examine]
  simp only [decideEdit,gt_iff_lt,large,ite_true]

/-- With changed dimensions or protected bytes, an output-comparison
section cannot enter the ordinary writer. A table can still be deferred
on window drift, but a size change always needs transplant checks. -/
theorem resize {F T : Type} (read : core.ops.function.FnOnce F Unit Comparison)
    (which : core.ops.function.FnOnce T Unit (Option Table)) (old : Previous)
    (s : SecFp) (f : F) (t : T) (check : old.check = .Output)
    (eligible : old.flags.val &&& 1 ≠ 0) (body : old.flags.val &&& 128 = 0)
    (small : s.body.len.val ≤ UScalar.max .U32)
    (drift : s.body.len.val ≠ old.size.val ∨ s.winhash ≠ old.winhash)
    (ordinary : s.body.len.val = old.size.val → which.call_once t () = ok none) :
    PatchPolicy.inspect read which old s f t = ok (some .Resize) := by
  rw [examine]
  simp only [decideEdit,gt_iff_lt,not_lt.mpr small,body,ne_eq,not_true,ite_false,check]
  by_cases same : s.body.len.val = old.size.val
  · have change := drift.resolve_left (not_not.mpr same)
    simp only [same,decide_true,Bool.true_and,beq_iff_eq,ite_eq_right change,bind_ok,action,
      ordinary same,ite_true,ite_eq_right eligible]
  · simp only [same,decide_false,Bool.false_and,Bool.false_eq_true,ite_false,bind_ok,
      action,ite_eq_right eligible]

/-- The caller's two offsets retain their full widths. The window
case owns no tail and the gap case returns the *entire* vector. -/
theorem placement (s : SecFp) (off : Std.U64)
    (u : bald_input_patch_spans.union.WindowUnion) (c : Comparison) :
    ∃ patch, PatchPolicy.restore s off u c = ok patch ∧
      patch.out_off = some off ∧ patch.src_off = s.body.offset ∧ patch.size.val = s.body.len.val ∧
      patch.mode = match c with
        | .Gaps xs => .Gaps xs 0#u64
        | .Changed | .Unchanged => .Window u 0#u64 := by
  have size : (UScalar.cast .U64 s.body.len).val = s.body.len.val := by
    rw [UScalar.cast_val_eq,UScalarTy.U64_numBits_eq,Nat.mod_eq_of_lt]
    have h := s.body.len.hBounds
    rw [UScalarTy.Usize_numBits_eq] at h
    rcases System.Platform.numBits_eq with bits | bits <;> rw [bits] at h <;> omega
  cases c <;> simp [PatchPolicy.restore,lift,size]

end LinkPatch.Admission
#print axioms LinkPatch.Admission.examine
#print axioms LinkPatch.Admission.oversize
#print axioms LinkPatch.Admission.resize
#print axioms LinkPatch.Admission.placement
