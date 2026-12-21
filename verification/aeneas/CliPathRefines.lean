import CliSlotRefines

/-! A slash before the first colon is part of the path. A slash after
that colon belongs to a possible value, such as /out:/tmp/a.exe. -/
open Aeneas Aeneas.Std Result CliText CliSlot core.str.pattern
open bald_args_parser bald_args_parser.bald_args_pe_options
namespace CliPath

attribute [local implicit_reducible] Str
set_option maxHeartbeats 1200000

def slashInName (xs : Key) := decide (47#u8 ∈ xs.takeWhile (· != 58#u8))

def nested (xs : Key) : Bool :=
  decide (xs.head? = some 47#u8) && slashInName xs.tail

private abbrev check := slash.is_nested_absolute_path.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool

private theorem value (w : Str) :
    check.call_once () w = ok (slashInName (bytes w)) := by
  have via :
      check.call_once () w = (do
        let key ← bald_args_last_wins.before w ':'
        core.str.Str.contains PatternChar key '/') := by
    simp only [
      slash.is_nested_absolute_path.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool.call_once,
      bald_args_last_wins.before]
    obtain ⟨v, call, _⟩ := CliText.split w ':' 58#u8 (by decide +kernel)
    rw [call]
    rcases v with _ | ⟨x,y⟩ <;> simp [core.option.Option.unwrap_or, Aeneas.Std.lift, uncurry]
  obtain ⟨key, read, spec⟩ := delimiter w ':' 58#u8 (by decide +kernel)
  rw [via, read, bind_ok, containsByte key '/' 47#u8 (by decide +kernel), slashInName, spec]

theorem absolute (w : Str) :
    slash.is_nested_absolute_path w = ok (nested (bytes w)) := by
  rw [slash.is_nested_absolute_path, stripByte w '/' 47#u8 (by decide +kernel), bind_ok, nested]
  by_cases h : (bytes w).head? = some 47#u8
  · rw [ite_eq_left h]
    change check.call_once () (Str.dropBytes w 1) = _
    rw [value]
    simp [h, bytes, Str.dropBytes] at *
  · simp [h, core.option.Option.is_some_and]

def help (w : Str) : Bool :=
  decide (w ∈ [toStr "/?", toStr "-?", toStr "/??", toStr "-??"]) ||
    (folded (bytes w) [toStr "/help", toStr "-help", toStr "--help"]).isSome

theorem assistance (w : Str) : slash.is_help w = ok (help w) := by
  simp only [slash.is_help, core.str.traits.PartialEqStr.eq, eqFold, bind_ok, decide_eq_true_eq,
    help, List.mem_cons, List.not_mem_nil, or_false, folded]
  split_ifs <;> simp_all

end CliPath
