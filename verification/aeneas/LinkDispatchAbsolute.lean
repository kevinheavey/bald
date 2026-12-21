import LinkDispatchAux
import LinkDispatchResult

open Aeneas Aeneas.Std Result bald_output_apply_util
open LinkLayout LinkRepair.Extracted LinkReference.Fresh
open Direct Direct.bald_input_types
namespace LinkReference.Dispatch
set_option maxRecDepth 16384
set_option maxHeartbeats 9000000
set_option linter.concreteInstances false
variable [Direct.Calls]

theorem abs64 (i : Direct.ApplyInput) (s : Buffer) (a : Std.U64)
    (value : i.symbol = UScalar.hcast .I64 a) (ordinary : i.layout.unapplied = none) :
    Direct.basic.apply false s i .Absolute64 =
      respond s .range (put64 s i.off (word a i.addend)) := by
  simp only [Direct.basic.apply, noUnapplied i ordinary, bind_ok, Bool.false_eq_true,
    ↓reduceIte, lift, value, respond64, word]

theorem abs32 (i : Direct.ApplyInput) (s : Buffer) (a : Std.U64)
    (n : Std.U32) (ix : i.sym_idx = UScalar.cast .Usize n) (pie : i.layout.pie = false)
    (value : i.symbol = UScalar.hcast .I64 a) :
    Direct.basic.apply false s i .Absolute32 =
      respond s .range (absolute s i.off (word a i.addend) false) := by
  simp only [Direct.basic.apply, noSymbolic i n ix pie, bind_ok, Bool.false_eq_true,
    ↓reduceIte, lift, value, absolute, absGuard]
  rw [show core.num.I64.wrapping_add (UScalar.hcast .I64 a) i.addend = word a i.addend from rfl]
  have mx : (UScalar.cast .U64 core.num.U32.MAX).val = 4294967295 := by rfl
  simp only [gt_iff_lt, UScalar.lt_equiv, mx, decide_eq_true_eq]
  split
  · rename_i h
    rw [ite_eq_right (Nat.not_le.mpr h)]
    simp [rangeError, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      respond, reply]
  · rename_i h
    rw [ite_eq_left (Nat.le_of_not_lt h), respond32]

end LinkReference.Dispatch
