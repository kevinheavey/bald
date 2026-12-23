import ScriptDotOffset

/-! Assignments whose three evaluations give 1, 2 and 2 plus 40. -/
open Aeneas Aeneas.Std Result
open bald_script_dot_offset
open bald_script_expr (Expr)
namespace SectionAssertCases

instance : Foreign Unit := ⟨Unit⟩

private def gives : core.ops.function.FnOnce Nat Unit (core.result.Result Nat Unit) := { call_once := fun n _ => ok (.Ok n) }

private def put (assertion dot lld : Bool) : Option Nat :=
  match (place gives gives ⟨fun k n => ok (n+k)⟩ assertion dot lld 1 2 40).match with
  | .ok (.Ok n) => some n
  | _ => none

/-- `. = . + n * ASSERT(..)` for zero and one. -/
def AssertForm : Option (Bool × Bool) :=
  let form (n : Std.U64) : Expr := .Bin .Add .Dot (.Bin .Mul (.Num n) (.Assert .Dot ()))
  match (do let a ← is_section_assert (form 0#u64); let b ← is_section_assert (form 1#u64); ok (a,b)).match with
  | .ok r => some r
  | _ => none

def AssertKept := (put true true false,put true true true)
def AssertOffset := (put false true false,put false true true,put false false true)

end SectionAssertCases
