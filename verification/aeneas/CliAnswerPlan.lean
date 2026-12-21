import CliAnswerHelp
import CliAnswerLimit

/-! Derive the complete reply plan from visible words. Only COFF help
and version replies can carry a deferred error. Displaying the result
and reporting an error are effects of the caller. -/
open Aeneas Aeneas.Std Result CliStartup CliText
namespace CliAnswer
open CliAnswer.bald_driver_options

local instance : CliWidths.Tables CliShipped.Release := CliShipped.released
local instance : _root_.bald_driver_options.scan.Arity Unit := CliWidths.implementation

variable {π : Type} [Paths π]

def decision (driver : Driver) (ws : List String) (reply : information.Reply) :
    bald_args_state.PrintRequest × Driver × Option (bald_args_state.CoffLimit Str) :=
  match reply with
  | .Driver r => (r, driver, none)
  | .Coff r => match r with
    | .Help | .DetailedHelp => (r, .Coff, failure driver ws)
    | .Version =>
      let request := if (visible driver CliPath.help ws).head?.isSome then
        bald_args_state.PrintRequest.Help else .Version
      (request, .Coff, failure driver ws)
    | .TargetHelp | .OutputFormat | .Sysroot _ => (r, .Coff, none)

theorem plan (driver : Driver) (ws : List String) (fits : ws.length ≤ Std.Usize.max)
    (bound : ∀ x ∈ ws, x.toByteArray.size ≤ Std.U32.max) (reply : information.Reply) :
    information.plan (argsOf ws fits) driver reply = ok (decision driver ws reply) := by
  obtain ⟨it, limit, last⟩ := lastLimit driver ws fits bound
  obtain ⟨fm, rest, help, first⟩ := firstHelp driver ws fits bound
  unfold groups project limitDriver limitTest at last
  unfold limitDriver limitTest at limit
  unfold groups project helpDriver helpTest at first
  unfold helpDriver helpTest at help
  cases reply with
  | Driver => rfl
  | Coff request =>
    cases request <;>
      simp only [information.plan, decision, limit, last, help, first, bind_ok,
        checkLimit, core.option.Option.is_some]
    cases (visible driver CliPath.help ws).head? <;> rfl

private theorem failedLimit (driver : Driver) (ws : List String) (bad : bald_args_state.CoffLimit Str) :
    failure driver ws = some bad ↔
      ∃ w, winning driver ws = some w ∧ CliLimit.amount w = none ∧ bad = CliLimit.operand w := by
  unfold failure
  cases h : winning driver ws with
  | none => simp
  | some w =>
    simp only [Option.some.injEq, Option.bind_some]
    cases value : CliLimit.amount w <;> simp [value]
    exact eq_comm

def validates : information.Reply → Prop
  | .Coff .Help | .Coff .DetailedHelp | .Coff .Version => True
  | _ => False

/-- Project just the optional diagnostic from the translated reply plan. -/
def pending (driver : Driver) (ws : List String) (fits : ws.length ≤ Std.Usize.max)
    (reply : information.Reply) := do
  let (_, _, bad) ← information.plan (argsOf ws fits) driver reply
  ok bad

theorem rejected (driver : Driver) (ws : List String) (fits : ws.length ≤ Std.Usize.max)
    (bound : ∀ x ∈ ws, x.toByteArray.size ≤ Std.U32.max) (reply : information.Reply)
    (bad : bald_args_state.CoffLimit Str) :
    pending driver ws fits reply = ok (some bad) ↔ validates reply ∧
      ∃ w, winning driver ws = some w ∧ CliLimit.amount w = none ∧ bad = CliLimit.operand w := by
  unfold pending
  rw [plan driver ws fits bound reply]
  cases reply with
  | Driver => simp [decision, validates]
  | Coff r => cases r <;> simp [decision, validates, failedLimit]

/-- On failure the formatter receives the exact winning word, including
its prefix, capitalization, optional question mark and complete value. -/
theorem spelling (driver : Driver) (ws : List String) (fits : ws.length ≤ Std.Usize.max)
    (bound : ∀ x ∈ ws, x.toByteArray.size ≤ Std.U32.max) (reply : information.Reply)
    (bad : bald_args_state.CoffLimit Str) (invalid : pending driver ws fits reply = ok (some bad)) :
    ∃ w, winning driver ws = some w ∧ CliLimit.amount w = none ∧
      CliLimit.bald_args_state.CoffLimit.parts (core.convert.AsRefShared core.convert.AsRefStr) bad =
        ok (CliLimit.original w, CliLimit.value w) ∧
      bytes w = bytes (CliLimit.original w) ++ 58#u8 :: bytes (CliLimit.value w) := by
  obtain ⟨_, w, found, failed, rfl⟩ := (rejected driver ws fits bound reply bad).mp invalid
  obtain ⟨valid, key⟩ := candidate found
  exact ⟨w, found, failed, CliLimit.borrowed w valid key, CliLimit.partition w key⟩

end CliAnswer
