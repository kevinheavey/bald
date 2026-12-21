import CliAnswerScan
import CliControlFold
import CliLimitSetting

/-! Only the last visible error-limit key counts. A valid number clears
any earlier failure. An invalid number keeps the original operand. -/
open Aeneas Aeneas.Std Result CliStartup CliNumeric CliText
open Aeneas.Std.core.iter.traits.iterator
namespace CliAnswer
open CliAnswer.bald_driver_options

local instance : CliWidths.Tables CliShipped.Release := CliShipped.released
local instance : _root_.bald_driver_options.scan.Arity Unit := CliWidths.implementation

def isLimit (s : Str) : Bool := decide (CliLimit.matchesKey (bytes s))

def winning (driver : Driver) (ws : List String) :=
  (visible driver isLimit ws).getLast?

def failure (driver : Driver) (ws : List String) :=
  (winning driver ws).bind fun s =>
    if (CliLimit.amount s).isSome then none else some (CliLimit.operand s)

theorem candidate {driver : Driver} {ws : List String} {s : Str}
    (hit : winning driver ws = some s) : AsciiEdges s ∧ CliLimit.matchesKey (bytes s) := by
  obtain ⟨xs, eq⟩ := List.getLast?_eq_some_iff.mp hit
  have mem : s ∈ visible driver isLimit ws := by rw [eq]; simp
  unfold visible CliControl.heads at mem
  obtain ⟨x, found, rfl⟩ := List.mem_map.mp mem
  exact ⟨edges x, of_decide_eq_true (List.mem_filter.mp found).2⟩

theorem checkLimit (driver : Driver) (ws : List String) :
    bald_args_coff_error_limit.pending_for_reply (winning driver ws) =
      ok (failure driver ws) := by
  unfold bald_args_coff_error_limit.pending_for_reply CliLimit.pending_for_reply failure
  cases h : winning driver ws with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  | some w =>
    obtain ⟨valid, hit⟩ := candidate h
    obtain ⟨raw, step, result⟩ := CliLimit.update w true false valid
    simp [CliLimit.plan, hit] at result
    obtain ⟨r, rfl, eq⟩ := result
    have pending := congrArg CliLimit.State.pending eq
    simp only [CliLimit.observe, CliLimit.replace] at pending
    simp [core.option.Try.branch, step, pending]

abbrev limitDriver := information.plan.closure.Insts.CoreOpsFunctionFnOnceTupleDriver
abbrev limitTest := information.plan.closure_1.Insts.CoreOpsFunctionFnTupleShared1StrBool

theorem lastLimit (driver : Driver) (ws : List String) (fits : ws.length ≤ Std.Usize.max)
    (bound : ∀ x ∈ ws, x.toByteArray.size ≤ Std.U32.max) :
    ∃ it, scan.controls limitDriver limitTest (argsOf ws fits) driver () = ok it ∧
      Iterator.last.default (IteratorFilterMap groups (project limitDriver limitTest)) it =
        ok (winning driver ws) := by
  have test : ∀ x ∈ ws, limitTest.call () (word x) = ok (isLimit (word x)) := by
    intro x _
    change (do let o ← CliLimit.bald_args_state.CoffLimitSharedAStr.parse (word x)
               ok (core.option.Option.is_some o)) = _
    rw [CliLimit.parse _ (edges x)]
    by_cases h : CliLimit.matchesKey (bytes (word x)) <;> simp [isLimit, h, core.option.Option.is_some]
  obtain ⟨it, beginScan, trace⟩ := scanVisible limitDriver limitTest driver () ws fits driver isLimit bound rfl test
  exact ⟨it, beginScan, trace.last.trans trace.foldLast⟩

end CliAnswer
