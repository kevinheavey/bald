import CliScan
import CliValidatePe

/-! COFF accepts / and - with an optional question mark and compares
ASCII letters without case. The Unix switches match exactly. -/
open Aeneas Aeneas.Std Result CliText bald_driver_options
open CliSlot (introduced introducer eqFold foldCase)
open CliWidths.Check (suffix takeSuffix)
namespace CliWarnings
attribute [local implicit_reducible] Str
set_option maxHeartbeats 1800000

deriving instance DecidableEq for Driver

theorem eqDriver (a b : Driver) :
    Driver.Insts.CoreCmpPartialEqDriver.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [Driver.Insts.CoreCmpPartialEqDriver.eq, Discriminant.read_discriminant, Driver.read_discriminant]

private theorem neDriver (a b : Driver) :
    core.cmp.PartialEq.ne.trait_default Driver.Insts.CoreCmpPartialEqDriver a b =
      ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, eqDriver]

def single (w : Str) : Option Str :=
  if introduced (bytes w) then some (Str.dropBytes w 1) else none

private theorem readIntro (w : Str) :
    core.str.Str.strip_prefix (core.str.pattern.PatternArrayChar 2#usize) w
      (Array.make 2#usize ['/', '-']) = ok (single w) := by
  unfold single
  split
  · rename_i h
    obtain ⟨s, ok, tail⟩ := (introducer w).1 h
    rw [ok]
    have eq : s = Str.dropBytes w 1 := by
      rw [CliText.same, tail]
      simp [bytes, Str.dropBytes]
    rw [eq]
  · exact (introducer w).2 (by assumption)

def coffName (w : Str) : Option Str :=
  ((suffix w (toStr "/?")).or (suffix w (toStr "-?"))).or (single w)

def wx (s : Str) : Option Bool :=
  if foldCase (bytes s) = foldCase (bytes (toStr "wx")) then some true
  else if foldCase (bytes s) = foldCase (bytes (toStr "wx:no")) then some false
  else none

def fatal (d : Driver) (w : Str) : Option Bool :=
  if d = .Coff then (coffName w).bind wx
  else if w ∈ [toStr "--fatal-warnings", toStr "-fatal-warnings", toStr "-fatal_warnings"] then some true
  else if w ∈ [toStr "--no-fatal-warnings", toStr "-no-fatal-warnings"] then some false
  else none

theorem readFatal (d : Driver) (w : Str) : scan.fatal_option d w = ok (fatal d w) := by
  simp only [scan.fatal_option, eqDriver, bind_ok, decide_eq_true_eq, fatal]
  split
  · simp only [takeSuffix, core.option.Option.or_else,
      scan.fatal_option.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str.call_once,
      scan.fatal_option.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionShared1Str.call_once,
      readIntro, coffName]
    cases suffix w (toStr "/?") <;> cases suffix w (toStr "-?") <;> cases single w <;>
      simp [core.option.Try.branch, core.option.FromResidual.from_residual, eqFold, wx, Option.or] <;>
      split_ifs <;> rfl
  · simp only [core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq,
      List.mem_cons, List.not_mem_nil, or_false]
    split_ifs <;> simp_all

def quiet (d : Driver) (w : Str) : Bool :=
  decide (d ≠ .Coff ∧ w ∈ [toStr "-w", toStr "--no-warnings", toStr "-no-warnings"])

abbrev quietTest := scan.warning_controls.closure.Insts.CoreOpsFunctionFnTupleShared3StrBool.call

theorem readQuiet (d : Driver) (w : Str) : quietTest d w = ok (quiet d w) := by
  simp only [quietTest, scan.warning_controls.closure.Insts.CoreOpsFunctionFnTupleShared3StrBool.call,
    neDriver, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq, quiet,
    List.mem_cons, List.not_mem_nil, or_false]
  split_ifs <;> simp_all

end CliWarnings
