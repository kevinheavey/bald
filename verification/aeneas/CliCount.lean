import CliNumericRefines
import CliText

/-! LLVM unsigned counts use all digits and do not allow Rust's optional
leading '+'. Evaluate the digits as natural numbers before imposing bounds. -/
open Aeneas Aeneas.Std Result
open core.num.radix
open CliDriver (radix)
namespace CliCount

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

end CliCount
