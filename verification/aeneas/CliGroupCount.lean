import CliInputs
import CliBracketState

/-! Both counters are checked unsigned 32-bit integers. A failed
allocation never wraps the ordinal back to the ungrouped value. -/
open Aeneas Aeneas.Std Result bald_args_state bald_args_state.bald_args_brackets
namespace CliArchive.Extracted

def counter (n : Nat) : Std.U32 :=
  if h : n ≤ limit then Std.U32.ofNatCore n (by
    change n < 2 ^ 32
    unfold limit at h
    omega)
  else 0#u32

theorem value {n : Nat} (h : n ≤ limit) : (counter n).val = n := by
  rw [counter, dite_eq_left h, Std.U32.ofNatCore_val_eq]

theorem zero {n : Nat} (h : n ≤ limit) : counter n = 0#u32 ↔ n = 0 := by
  constructor
  · intro heq
    rw [← value h, heq]
    rfl
  · rintro rfl
    rfl

theorem increment {n : Nat} (h : n ≤ limit) :
    Std.U32.checked_add (counter n) 1#u32 =
      if n = limit then none else some (counter (n+1)) := by
  have add := Std.U32.checked_add_bv_spec (counter n) 1#u32
  rw [value h] at add
  have max : Std.U32.max = limit := by rw [Std.U32.max_eq]; rfl
  have one : (1#u32).val = 1 := rfl
  rw [max, one] at add
  cases he : Std.U32.checked_add (counter n) 1#u32 <;> rw [he] at add
  · rw [ite_eq_left (by omega)]
  · simp only at add
    rw [ite_eq_right (show n ≠ limit by omega)]
    exact congrArg some (UScalar.eq_of_val_eq (add.2.1.trans (value add.1).symm))

theorem decrement {n : Nat} (h : n+1 ≤ limit) :
    counter (n+1) - 1#u32 = ok (counter n) := by
  have spec := Std.U32.sub_spec (x := counter (n+1)) (y := 1#u32) (by
    rw [value h]
    exact Nat.succ_le_succ (Nat.zero_le n))
  cases he : counter (n+1) - 1#u32 <;> rw [he] at spec <;> simp [value h] at spec
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  rw [value (by omega : n ≤ limit)]
  exact spec

theorem allocate {n : Nat} (h : n ≤ limit) :
    scan.Outside.allocate (counter n) =
      if n = limit then ok (.Err (toStr "too many archive groups"), counter n)
      else ok (.Ok (), counter (n+1)) := by
  unfold scan.Outside.allocate
  rw [increment h]
  split <;> simp [lift, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

end CliArchive.Extracted
