import CliShortOperand
import CliPrefixRun

/-! Decide ownership in the GNU fallback. Exact long names take
priority except for the one-dash short forms. A unique abbreviation
supplies its full key. After that only a single dash can introduce a
value-taking letter or an entire cluster of switches. -/
open Aeneas Aeneas.Std Result CliChoice.Extracted CliText
namespace CliGnu

attribute [local implicit_reducible] Str
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

private abbrev closure := scan.gnu_operands.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool

def flags := bytes (toStr "dEgiMnNqrsStvVxX()")
def flag (b : Std.U8) := decide (b ∈ flags)

theorem letter (b : Std.U8) :
    scan.gnu_short_takes_value b = ok (decide (b ∈ CliNormalize.letters)) := by
  simp only [scan.gnu_short_takes_value, Aeneas.Std.lift, bind_ok, CliNormalize.contains]
  apply congrArg (fun xs : List Std.U8 => ok (decide (b ∈ xs)))
  decide +kernel

private theorem switch (b : Std.U8) : closure.call_mut () b = ok (flag b, ()) := by
  simp only [scan.gnu_operands.closure.Insts.CoreOpsFunctionFnMutTupleU8Bool.call_mut,
    Aeneas.Std.lift, bind_ok, CliNormalize.contains]
  apply congrArg (fun xs : List Std.U8 => ok (decide (b ∈ xs), ()))
  decide +kernel

theorem cluster (w : Str) :
    (do
      let it ← core.str.Str.bytes w
      let (each, _) ← core.str.iter.IteratorBytes.all closure it ()
      core.bool.Bool.then_some each 0#usize) =
        ok (if (bytes w).all flag then some 0#usize else none) := by
  rw [core.str.Str.bytes, bind_ok, core.str.iter.IteratorBytes.all_eq closure _ () flag switch]
  simp [core.bool.Bool.then_some, bytes]

def one (b : Bool) : Std.Usize := if b then 1#usize else 0#usize

def shortArity (rest : Str) : Option Std.Usize :=
  match (bytes rest).head? with
  | none => none
  | some first =>
    if first ∈ CliNormalize.letters then some (one (decide ((bytes rest).length = 1)))
    else if (bytes rest).all flag then some 0#usize else none

def longArity (rest key : Str) :=
  some (one (decide (61#u8 ∉ bytes rest) && required key))

def afterDash (s rest : Str) : Option Std.Usize :=
  let key := before rest
  let exact := listedName key && (double s || !short key)
  match (if exact then some key else CliAbbrev.expand s) with
  | some full => longArity rest full
  | none => if double s then none else shortArity rest

def arity (s : Str) : Option Std.Usize :=
  match CliSpelling.undash s with
  | none => none
  | some rest => afterDash s ((CliSpelling.undash rest).getD rest)

private theorem fromBool (b : Bool) : core.convert.num.FromUsizeBool.from b = one b := by
  cases b <;> rfl

private theorem fromLong (rest key : Str) :
    (do
      let joined ← core.str.Str.contains core.str.pattern.PatternChar rest '='
      let wants ← if joined then ok false else gnu_required_option key
      let n ← lift (core.convert.num.FromUsizeBool.from wants)
      ok (some n)) = ok (longArity rest key) := by
  rw [hasEquals, bind_ok]
  by_cases h : 61#u8 ∈ bytes rest <;>
    simp [h, gnu_required_option, Required.classify, Aeneas.Std.lift, longArity, required, fromBool]

private theorem fromShort (rest : Str) :
    (do
      let bytes ← core.str.Str.as_bytes rest
      let first ← core.slice.Slice.first bytes
      let branch ← core.option.Try.branch first
      match branch with
      | core.ops.control_flow.ControlFlow.Continue b =>
        let takes ← scan.gnu_short_takes_value b
        if takes then
          let n ← core.str.Str.len rest
          let count ← lift (core.convert.num.FromUsizeBool.from (n = 1#usize))
          ok (some count)
        else
          let it ← core.str.Str.bytes rest
          let (each, _) ← core.str.iter.IteratorBytes.all closure it ()
          core.bool.Bool.then_some each 0#usize
      | core.ops.control_flow.ControlFlow.Break r => core.option.FromResidual.from_residual Std.Usize r) =
      ok (shortArity rest) := by
  simp only [core.str.Str.as_bytes, core.slice.Slice.first, bind_ok, shortArity, bytes]
  cases (Slice.val rest).head? with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  | some b =>
    simp only [core.option.Try.branch, bind_ok, letter, decide_eq_true_eq, cluster]
    by_cases v : b ∈ CliNormalize.letters
    · simp [v, core.str.Str.len, Slice.len, Aeneas.Std.lift, fromBool, UScalar.eq_equiv]
    · simp [v, bytes]

theorem operands (s : Str) : scan.gnu_operands s = ok (arity s) := by
  unfold scan.gnu_operands arity
  rw [CliSpelling.strip, bind_ok]
  cases CliSpelling.undash s with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  | some v =>
    have bound (o : Option Str) : lift (core.option.Option.unwrap_or o v) = ok (o.getD v) := by
      cases o <;> rfl
    have test (x : Str) : exact_gnu_long_option x = ok (listedName x) := Names.classify x
    have cut (x : Str) : scan.before_equals x = ok (before x) := first_equals x
    have single (x : Str) : short_with_one_dash x = ok (short x) := one_dash x
    have prefixed : core.str.Str.starts_with core.str.pattern.PatternStr s (toStr "--") =
        ok (double s) := starts _ _
    simp only [core.option.Try.branch, bind_ok, CliSpelling.strip, bound, cut,
      test, prefixed, single, scan.gnu_expansion, CliAbbrev.expansion, afterDash]
    generalize (CliSpelling.undash v).getD v = rest
    cases listedName (before rest) <;> cases double s <;> cases short (before rest) <;>
      cases CliAbbrev.expand s <;> simp [fromLong]
    all_goals exact fromShort rest

end CliGnu
