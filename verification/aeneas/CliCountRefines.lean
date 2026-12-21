import CliCount
import CliWorkers.Funs

/-! A successful parse consumes all digits of the selected radix.
The leading zero and base markers belong to the auto-detection rule. -/
open Aeneas Aeneas.Std Result core.num.radix
open CliNumeric
namespace CliCount
attribute [local implicit_reducible] Str

def input (s : Str) (r : Std.U32) : Nat × List Nat :=
  if r.val = 0 then CliDriver.radix (code s) else (r.val, code s)

theorem base (bs : List Nat) :
    2 ≤ (CliDriver.radix bs).1 ∧ (CliDriver.radix bs).1 ≤ 36 := by
  match bs with
  | [] | [_] => simp [CliDriver.radix]
  | _ :: _ :: _ => simp only [CliDriver.radix]; split_ifs <;> simp

private theorem read (s : Str) (r b : Std.U32) (digits : Str)
    (split : (if r = 0#u32 then bald_args_threads.bald_args_spelling.auto_radix_digits s
      else ok (r,s)) = ok (b,digits)) (valid : 2 ≤ b.val ∧ b.val ≤ 36) :
    bald_args_threads.bald_args_spelling.numbers.llvm_unsigned s r =
      ok ((number b.val (code digits)).bind wide) := by
  have plus : core.str.pattern.character '+' = [43#u8] := by decide +kernel
  have lead :
      [43#u8].isPrefixOf (Slice.val digits) = decide ((code digits).head? = some 43) := by
    cases h : Slice.val digits with
    | nil => simp [code, h]
    | cons x xs =>
      have same : x = 43#u8 ↔ x.val = 43 := UScalar.eq_equiv _ _
      apply Bool.eq_iff_iff.mpr
      by_cases hx : x = 43#u8
      · subst x; simp [List.isPrefixOf, code, h]
      · simp [List.isPrefixOf, code, h, Ne.symm hx, mt same.mpr hx]
  unfold bald_args_threads.bald_args_spelling.numbers.llvm_unsigned
  rw [split, bind_ok, ← bounded _ valid]
  change (do
    let empty ← core.str.Str.is_empty digits
    if empty then ok none else
      let r ← core.num.U64.from_str_radix digits b
      let o ← r.ok
      let cf ← core.option.Try.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue n => do
        let p ← core.str.Str.starts_with core.str.pattern.PatternChar digits '+'
        core.bool.Bool.then_some (¬ p) n
      | core.ops.control_flow.ControlFlow.Break x =>
        core.option.FromResidual.from_residual Std.U64 x) = _
  simp only [core.str.Str.is_empty, Bind.bind, bind_ok, unsignedDigits]
  by_cases empty : (Slice.val digits).isEmpty = true
  · simp [code, List.isEmpty_iff.mp empty, unsigned]
  · rw [ite_eq_right empty, core.num.U64.from_str_radix, ite_eq_left valid]
    cases found : unsigned b.val ((Slice.val digits).map UScalar.val) <;>
      simp only [core.result.Result.ok, core.option.Try.branch, core.option.FromResidual.from_residual,
        bind_ok, CliText.startsChar, plus, CliText.bytes, lead, core.bool.Bool.then_some, code]
    all_goals split <;> simp_all

theorem unsigned (s : Str) (r : Std.U32) (edges : AsciiEdges s)
    (valid : r.val = 0 ∨ 2 ≤ r.val ∧ r.val ≤ 36) :
    bald_args_threads.bald_args_spelling.numbers.llvm_unsigned s r =
      ok ((number (input s r).1 (input s r).2).bind wide) := by
  by_cases zero : r = 0#u32
  · subst r
    obtain ⟨b,d,hr,eq⟩ := splitDigits s edges
    have within := base (code s)
    simp only [input, code, ← eq] at within ⊢
    have same : bald_args_threads.bald_args_spelling.auto_radix_digits s =
        bald_args_spelling.auto_radix_digits s := rfl
    simpa using read s 0#u32 b d (by simp [same, hr]) within
  · have nz : r.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    simpa [input, nz] using read s r r s (by simp [zero]) (valid.resolve_left nz)

theorem decimal (s : Str) :
    bald_args_threads.bald_args_spelling.numbers.llvm_unsigned s 10#u32 =
      ok ((number 10 (code s)).bind wide) :=
  read s 10#u32 10#u32 s (by simp) (by decide +kernel)

end CliCount
