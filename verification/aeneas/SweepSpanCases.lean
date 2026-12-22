import ValidatePool

/-! Observations on one sweep step and one candidate start. -/
open Aeneas Aeneas.Std Result bald_validate_pool
namespace SweepSpanCases

/-- The candidate starts exactly where the plain bytes end. -/
def PoolPlain : Option (Option Nat) :=
  match (candidate 12#u64 4#u64 8#u64 4#u64).match with
  | .ok o => some (o.map (·.val))
  | _ => none

/-- An interval inside the furthest one: the bounds of the exclusive span. -/
def step : Option (Nat × Nat) :=
  match (Sweep.advance ⟨0#usize, 10#u64, 4#u64⟩ 1#usize 2#u64 6#u64 20#u64).match with
  | .ok (span, _) => some (span.start.val, span.end.val)
  | _ => none

def PoolSecond := step
def PoolSpan := step

end SweepSpanCases
