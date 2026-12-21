import CliThreadsRefines

open Aeneas Aeneas.Std Result bald_args_threads CliCount
namespace CliThreads
open core.convert.num
attribute [local implicit_reducible] Str

theorem initial (g : Grammar) (s : Str) (edges : CliNumeric.AsciiEdges s) :
    (do
      let decimal ← match g with
        | .BaseZero => ok false
        | .Decimal => ok true
        | .ElfLld => ok false
      let b ← if decimal then ok 10#u32 else ok 0#u32
      bald_args_threads.bald_args_spelling.numbers.llvm_unsigned s b) =
      ok ((count g (code s)).bind wide) := by
  cases g <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  · exact CliCount.unsigned s 0#u32 edges (.inl rfl)
  · exact CliCount.unsigned s 10#u32 edges (.inr (by decide))
  · exact CliCount.unsigned s 0#u32 edges (.inl rfl)

theorem parse_eq (cap : Std.Usize) (g : Grammar) (s : Str) (edges : CliNumeric.AsciiEdges s) :
    Threads.parse cap s g = ok (parse cap g s) := by
  have first := initial g s edges
  have dec : bald_args_threads.bald_args_spelling.numbers.llvm_unsigned s 10#u32 =
      ok ((number 10 (code s)).bind wide) := CliCount.unsigned s 10#u32 edges (.inr (by decide))
  obtain ⟨v, call, bad⟩ := jobs cap s
  unfold Threads.parse
  rw [← Aeneas.Std.bind_assoc] at first
  rw [← Aeneas.Std.bind_assoc, ← Aeneas.Std.bind_assoc]
  erw [first, bind_ok]
  unfold parse
  cases h : count g (code s) with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  | some n =>
    by_cases h64 : n < 2^64
    · let x : Std.U64 := UScalar.ofNatCore n h64
      have success : wide n = some x := (wide_eq _ _).mpr (by simp [x])
      simp only [Option.bind_some, success, core.option.Try.branch, bind_ok,
        ptr_try_from_impls.TryFromUsizeU64.try_from, core.num.tryFromUScalar]
      by_cases fits : x.val ≤ UScalar.max .Usize
      · simp only [fits, ↓reduceIte, core.result.Result.ok, bind_ok,
          core.ops.range.RangeInclusive.new, interval, cast_eq x fits]
        have size : x.val = n := by simp [x]
        simp only [size, decide_eq_true_eq, limit]
        split
        · rename_i le
          have cast : UScalar.cast .Usize x =
              (UScalar.ofNatCore n (Nat.lt_of_le_of_lt le.2 cap.bv.isLt) : Std.Usize) :=
            UScalar.eq_of_val_eq (by rw [cast_eq x fits, size, UScalar.ofNatCore_val_eq])
          cases g <;> simp [selected, Threads.count, cast, dec, call, ← bad, core.convert.IntoFrom.into,
            alloc.boxed.FromStr.from]
          split <;> simp
        · rfl
      · have notFit : ¬(1 ≤ n ∧ n ≤ cap.val) := by
          have eq : x.val = n := by simp [x]
          have hcap : cap.val ≤ UScalar.max .Usize := by scalar_tac
          omega
        simp [fits, core.result.Result.ok, core.option.FromResidual.from_residual,
          limit, notFit]
    · have no : wide n = none := dite_eq_right h64
      have tooBig : ¬(1 ≤ n ∧ n ≤ cap.val) := by have := cap_width cap; omega
      simp only [Option.bind_some, no, limit, tooBig, ↓reduceDIte]
      simp [core.option.Try.branch, core.option.FromResidual.from_residual]

end CliThreads
