import CliThreadCounts

/-! Check the actual worker parser, including the callback testing the
implicit ThinLTO count and the owned copy of a rejected spelling. -/
open Aeneas Aeneas.Std Result bald_args_threads CliCount
namespace CliThreads
open core.convert.num
attribute [local implicit_reducible] Str

private abbrev convert := Threads.parse.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32

theorem jobs (cap : Std.Usize) (s : Str) :
    ∃ v, core.option.Option.and_then (convert cap)
      ((number 10 (code s)).bind wide) () = ok v ∧
      core.option.Option.is_none v = fallback (code s) := by
  unfold fallback
  cases h : number 10 (code s) with
  | none => exact ⟨none, rfl, rfl⟩
  | some n =>
    by_cases big : n < 2^64
    · simp only [wide, big, ↓reduceDIte, Option.bind_some, core.option.Option.and_then,
        Threads.parse.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32.call_once,
        TryFromU32U64.try_from, core.num.tryFromUScalar, UScalar.ofNatCore_val_eq]
      split <;> rename_i fits <;>
        simp [core.result.Result.ok, core.option.Option.is_none] <;> scalar_tac
    · have no : wide n = none := dite_eq_right big
      exact ⟨none, by simp [core.option.Option.and_then, no], by simp; omega⟩

end CliThreads
