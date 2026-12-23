import ScriptDotOffset
import LoopRounds

/-! A section's `ASSERT` is written as `. = . + 0 * ASSERT(..)`. It must leave the location counter as it is, although
GNU ld takes a number assigned to `.` as an offset from the start of the section. -/
open Aeneas Aeneas.Std Result
open bald_script_dot_offset
open bald_script_expr (Expr)
namespace SectionAssert
variable {T E M V A N : Type} [Foreign N]

/-- Exactly the parser's form is an assertion, whatever it checks. Any other multiplier makes it an ordinary move of `.`. -/
theorem recognized (e : Expr) : ∃ b, is_section_assert e = ok b ∧
    (b = true ↔ ∃ check message, e = .Bin .Add .Dot (.Bin .Mul (.Num 0#u64) (.Assert check message))) := by
  unfold is_section_assert
  split <;> try exact ⟨false,rfl,by simp⟩
  split <;> try exact ⟨false,rfl,by simp⟩
  split <;> try exact ⟨false,rfl,by simp⟩
  split <;> try exact ⟨false,rfl,by simp⟩
  split <;> try exact ⟨false,rfl,by simp⟩
  rename_i factor check _
  by_cases number : ∃ n, factor = .Num n
  case neg => cases factor <;> first | exact absurd ⟨_,rfl⟩ number | exact ⟨false,by simp,by simp⟩
  obtain ⟨n,rfl⟩ := number
  by_cases zero : n = 0#u64
  · subst zero
    cases check
    case Assert =>
      refine ⟨true,?_,by simp⟩
      dsimp only
      split
      · simp
      · rename_i other; exact absurd rfl other
    all_goals
      refine ⟨false,?_,by simp⟩
      dsimp only
      split <;> simp
  · refine ⟨false,?_,by simp [zero]⟩
    dsimp only
    split
    · exact absurd rfl zero
    · simp

/-- An assertion's value is that of the ordinary evaluation, for both linkers. It is never taken as a move of `.` or as an
offset, and nothing is added to it, so neither of those calls is made. -/
theorem kept (moved : core.ops.function.FnOnce M Unit (core.result.Result T E))
    (value : core.ops.function.FnOnce V Unit (core.result.Result T E)) (relative : core.ops.function.FnOnce A T T)
    (lld : Bool) (m : M) (v : V) (a : A) : place moved value relative true true lld m v a = value.call_once v () := by
  unfold place
  cases lld <;> simp only [ite_true,Bool.false_eq_true,ite_false,bind_ok] <;>
    exact LoopRounds.returns _ _ fun r => by cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- Any other value of `.` goes through GNU ld's rules for moving it, or for LLD's names is evaluated and then made
relative if it is an offset. A symbol gets its value as it is. -/
theorem assigned (moved : core.ops.function.FnOnce M Unit (core.result.Result T E))
    (value : core.ops.function.FnOnce V Unit (core.result.Result T E)) (relative : core.ops.function.FnOnce A T T)
    (assertion lld : Bool) (m : M) (v : V) (a : A) :
    place moved value relative assertion false lld m v a = value.call_once v () ∧
    place moved value relative false true false m v a = moved.call_once m () ∧
    place moved value relative false true true m v a = (do
      let r ← value.call_once v ()
      match r with
      | .Ok x => do let y ← relative.call_once a x; ok (.Ok y)
      | .Err e => ok (.Err e)) := by
  refine ⟨?_,by simp [place],?_⟩
  · unfold place
    simp only [Bool.false_eq_true,ite_false,bind_ok]
    exact LoopRounds.returns _ _ fun r => by cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  · unfold place
    simp only [ite_true,Bool.false_eq_true,ite_false,bind_ok]
    refine congrArg (value.call_once v () >>= ·) (funext fun r => ?_)
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

#print axioms recognized
#print axioms kept
#print axioms assigned
end SectionAssert
