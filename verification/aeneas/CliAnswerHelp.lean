import CliAnswerScan
import CliPathRefines

/-! The recovery request is specific to the COFF driver. The subsequent
help search uses the slash parser's exact aliases, even after a version flag. -/
open Aeneas Aeneas.Std Result CliStartup CliText
namespace CliAnswer
open CliAnswer.bald_driver_options

local instance : CliWidths.Tables CliShipped.Release := CliShipped.released
local instance : _root_.bald_driver_options.scan.Arity Unit := CliWidths.implementation

abbrev helpDriver := information.plan.closure_2.Insts.CoreOpsFunctionFnOnceTupleDriver
abbrev helpTest := P.Insts.CoreOpsFunctionFnTupleShared0StrBool

theorem firstHelp (driver : Driver) (ws : List String) (fits : ws.length ≤ Std.Usize.max)
    (bound : ∀ x ∈ ws, x.toByteArray.size ≤ Std.U32.max) :
    ∃ it rest, scan.controls helpDriver helpTest (argsOf ws fits) driver
        bald_args_pe_options.slash.is_help = ok it ∧
      core.iter.adapters.filter_map.FilterMap.next groups (project helpDriver helpTest) it =
        ok ((visible driver CliPath.help ws).head?, rest) := by
  obtain ⟨it, start, trace⟩ := scanVisible helpDriver helpTest driver bald_args_pe_options.slash.is_help
    ws fits driver CliPath.help bound rfl (fun x _ => CliPath.assistance (word x))
  obtain ⟨rest, step⟩ := trace.yields.first
  exact ⟨it, rest, start, step⟩

def version (s : Str) : Bool :=
  decide (CliSlot.foldCase (bytes s) = CliSlot.foldCase (bytes (toStr "--version")))

def isCoff : Driver → Bool
  | .Coff => true
  | _ => false

abbrev versionDriver := information.coff_version_requested.closure.Insts.CoreOpsFunctionFnOnceTupleDriver
abbrev versionTest := information.coff_version_requested.closure_1.Insts.CoreOpsFunctionFnTupleShared2StrBool

theorem recover (driver : Driver) (ws : List String) (fits : ws.length ≤ Std.Usize.max)
    (bound : ∀ x ∈ ws, x.toByteArray.size ≤ Std.U32.max) :
    information.coff_version_requested (argsOf ws fits) driver =
      ok (isCoff driver && (visible driver version ws).head?.isSome) := by
  have compare : Driver.Insts.CoreCmpPartialEqDriver.eq driver .Coff = ok (isCoff driver) := by
    cases driver <;> simp [isCoff, Driver.Insts.CoreCmpPartialEqDriver.eq,
      Discriminant.read_discriminant, Driver.read_discriminant]
  obtain ⟨it, start, trace⟩ := scanVisible versionDriver versionTest driver () ws fits driver version bound rfl
    (fun x _ => CliSlot.eqFold (word x) (toStr "--version"))
  obtain ⟨rest, step⟩ := trace.yields.first
  change core.iter.adapters.filter_map.FilterMap.next groups (project versionDriver versionTest) it =
    ok ((visible driver version ws).head?, rest) at step
  unfold groups project versionDriver versionTest at step
  unfold versionDriver versionTest at start
  cases h : isCoff driver <;>
    simp only [information.coff_version_requested, compare, h, bind_ok, start, step,
      core.option.Option.is_some, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rfl

end CliAnswer
