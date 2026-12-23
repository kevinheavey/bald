import LldLtoOptions
import CliByteBoundary
import CliText

/-! LLVM's unsigned reader: every digit in the radix that the prefix selects, with no sign, below 2^64. -/
open Aeneas Aeneas.Std Result core.num.radix
open bald_lld_lto_options CliNumeric
open CliDriver (radix)
namespace WorkerNumbers
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1800000
attribute [local implicit_reducible] Str

abbrev code (s : Str) : List Nat := (Slice.val s).map UScalar.val

def number (r : Nat) (bs : List Nat) : Option Nat :=
  if bs.isEmpty then none else value r 0 bs

def wide (n : Nat) : Option Std.U64 :=
  if h : n < 2^64 then some (UScalar.ofNatCore n h) else none

theorem wide_eq (n : Nat) (w : Std.U64) :
    wide n = some w ↔ n = w.val := by
  unfold wide
  split
  · rw [Option.some.injEq, UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
  · have : w.val < 2^64 := w.bv.isLt
    simp; omega

theorem narrow_eq (n : Option Nat) (w : Std.U64) :
    n.bind wide = some w ↔ n = some w.val := by
  cases n <;> simp [wide_eq]

def unsignedDigits (r : Nat) (bs : List Nat) : Option Std.U64 :=
  if bs.head? = some 43 then none else
    match unsigned r bs with
    | .Ok n => some n
    | .Err _ => none

theorem bounded (r : Nat) (hr : 2 ≤ r ∧ r ≤ 36) (bs : List Nat) :
    unsignedDigits r bs = (number r bs).bind wide := by
  apply Option.ext
  intro w
  rw [narrow_eq]
  cases bs with
  | nil => simp [unsignedDigits, unsigned, number]
  | cons b bs =>
    by_cases plus : b = 43
    · subst b
      simp [unsignedDigits, number, value, digit, Nat.not_lt_of_ge hr.2]
    · have eq : unsigned r (b :: bs) = accumulate r 0#u64 (b :: bs) := by
        cases bs <;> simp [unsigned, plus]
      simp only [unsignedDigits, List.head?_cons, Option.some.injEq, plus, ↓reduceIte, eq]
      have result := accumulate_iff r (by omega) 0#u64 w (b :: bs)
      cases h : accumulate r 0#u64 (b :: bs) <;> simp [h, number] at result ⊢ <;> exact result

theorem splitDigits (s : Str) (edges : AsciiEdges s) :
    ∃ r d, bald_args_spelling.auto_radix_digits s = ok (r, d) ∧
      (r.val, (Slice.val d).map UScalar.val) = radix ((Slice.val s).map UScalar.val) := by
  match hs : Slice.val s with
  | [] | [_] =>
    refine ⟨10#u32, s, ?_, by rw [hs]; rfl⟩
    simp [bald_args_spelling.auto_radix_digits, core.str.Str.as_bytes, UScalar.le_equiv, hs]
  | a :: b :: bs =>
    have atB : (Slice.val s)[1]? = some b := by simp [hs]
    simp [bald_args_spelling.auto_radix_digits, core.str.Str.as_bytes, UScalar.le_equiv, hs, Slice.index_usize]
    split
    · have afterA := edges 0 48#u8 (by simp [hs]; rfl) (by decide)
      split
      case h_6 =>
        rename_i h120 h88 h98 h66 h111
        have misses : b.val ≠ 120 ∧ b.val ≠ 88 ∧ b.val ≠ 98 ∧ b.val ≠ 66 ∧ b.val ≠ 111 :=
          ⟨fun h => h120 (UScalar.eq_of_val_eq h), fun h => h88 (UScalar.eq_of_val_eq h),
           fun h => h98 (UScalar.eq_of_val_eq h), fun h => h66 (UScalar.eq_of_val_eq h),
           fun h => h111 (UScalar.eq_of_val_eq h)⟩
        simp [core.str.Str.split_at, afterA, hs, radix, misses]
        rfl
      all_goals
        have afterB := edges 1 _ atB (by decide)
        simp [core.str.Str.split_at, afterB, hs, radix]
        rfl
    · rename_i ne
      have different : a.val ≠ 48 := fun h => ne (UScalar.eq_of_val_eq h)
      simp [radix, different, hs]

def input (s : Str) (r : Std.U32) : Nat × List Nat :=
  if r.val = 0 then CliDriver.radix (code s) else (r.val, code s)

theorem base (bs : List Nat) :
    2 ≤ (CliDriver.radix bs).1 ∧ (CliDriver.radix bs).1 ≤ 36 := by
  match bs with
  | [] | [_] => simp [CliDriver.radix]
  | _ :: _ :: _ => simp only [CliDriver.radix]; split_ifs <;> simp

private theorem read (s : Str) (r b : Std.U32) (digits : Str)
    (split : (if r = 0#u32 then bald_args_spelling.auto_radix_digits s
      else ok (r,s)) = ok (b,digits)) (valid : 2 ≤ b.val ∧ b.val ≤ 36) :
    bald_args_spelling.numbers.llvm_unsigned s r =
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
  unfold bald_args_spelling.numbers.llvm_unsigned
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
    bald_args_spelling.numbers.llvm_unsigned s r =
      ok ((number (input s r).1 (input s r).2).bind wide) := by
  by_cases zero : r = 0#u32
  · subst r
    obtain ⟨b,d,hr,eq⟩ := splitDigits s edges
    have within := base (code s)
    simp only [input, code, ← eq] at within ⊢
    simpa using read s 0#u32 b d (by simp [hr]) within
  · have nz : r.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    simpa [input, nz] using read s r r s (by simp [zero]) (valid.resolve_left nz)

end WorkerNumbers
