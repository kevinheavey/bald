import LinkDispatchAux
import LinkDispatchResult

open Aeneas Aeneas.Std Result bald_output_apply_util
open LinkLayout LinkRepair.Extracted LinkReference.Fresh
open Direct Direct.bald_input_types
namespace LinkReference.Dispatch
set_option maxRecDepth 16384
set_option maxHeartbeats 9000000
set_option linter.concreteInstances false
theorem signed32 (i : Direct.ApplyInput) (s : Buffer) (a : Std.U64)
    (value : i.symbol = UScalar.hcast .I64 a) :
    Direct.basic.apply false s i .Signed32 =
      respond s .range (absolute s i.off (word a i.addend) true) := by
  have hx := Fresh.check _ _ (wordEq a i.addend) true
  change check_i32 (word a i.addend) = _ at hx
  simp only [ite_true] at hx
  simp only [Direct.basic.apply,value,bind_ok,lift,absolute,absGuard,ite_true]
  rw [show core.num.I64.wrapping_add (UScalar.hcast .I64 a) i.addend = word a i.addend from rfl,hx]
  split
  · simp [core.result.Result.is_err, respond32]
  · simp [core.result.Result.is_err, rangeError, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,respond,reply]

theorem pc64 (i : Direct.ApplyInput) (s : Buffer) (a base off : Std.U64)
    (value : i.symbol = UScalar.hcast .I64 a)
    (place : i.place = UScalar.hcast .I64 (core.num.U64.wrapping_add base off))
    (shared : i.shared_dyn = none) :
    Direct.basic.apply false s i .PcRelative64 =
      respond s .range (put64 s i.off (pc a i.addend base off)) := by
  cases lld : i.layout.lld <;>
    simp [Direct.basic.apply, ApplyInput.impl.preemptible_ifunc_target, lld, shared, value, place, pc, word, respond64, lift]

theorem size64Body (i : ApplyInput) (s : Buffer) (a : Std.U64)
    (lookup : basic.size i = ok (some a)) :
    basic.apply false s i .Size64 =
      respond s .range (size64 s i.off a i.addend) := by
  simp [basic.apply, lookup,core.option.Option.map_or,
    basic.apply.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64U64.call_once,
    size64,respond,reply,Std.bind_assoc]

theorem size32Body (i : ApplyInput) (s : Buffer) (a : Std.U64)
    (lookup : basic.size i = ok (some a)) (lld : i.layout.lld = false) :
    basic.apply false s i .Size32 =
      respond s .range (size32 s i.off (word a i.addend)) := by
  have hx := Fresh.check _ _ (wordEq a i.addend) false
  simp only [Bool.false_eq_true, ↓reduceIte] at hx
  simp only [basic.apply, lookup, core.option.Option.map_or, bind_ok, lift,
    basic.apply.closure.Insts.CoreOpsFunctionFnOnceTupleU64I64.call_once, lld, size32]
  rw [show core.num.I64.wrapping_add (UScalar.hcast .I64 a) i.addend = word a i.addend from rfl,hx]
  split
  · simp [core.result.Result.is_err, respond32]
  · simp [core.result.Result.is_err, rangeError,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,respond,reply]

end LinkReference.Dispatch
