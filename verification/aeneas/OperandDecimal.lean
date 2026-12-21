import OperandSlots
import CliText

/-! The WebAssembly driver reads a signed decimal without a leading
plus. Only after checking the signed range does it convert to bytes. -/
open Aeneas Aeneas.Std Result core.num
namespace Wasm.Operands
attribute [local implicit_reducible] Str

abbrev codes (s : Str) : List Nat := (Slice.val s).map UScalar.val

def tokens : List Nat → Option (Bool × List Nat)
  | [] => none
  | b :: bs =>
    if b = 43 then none
    else if b = 45 then
      if bs.isEmpty then none else some (true, bs)
    else some (false, b :: bs)

def denotes (s : Str) (z : Int) : Prop :=
  ∃ neg ds n, tokens (codes s) = some (neg, ds) ∧ radix.value 10 0 ds = some n ∧
    z = if neg then -(n : Int) else n

theorem plus (s : Str) :
    core.str.Str.starts_with core.str.pattern.PatternChar s '+' =
      ok (decide ((codes s).head? = some 43)) := by
  rw [CliText.startsChar, show core.str.pattern.character '+' = [43#u8] by decide +kernel]
  unfold CliText.bytes codes
  cases Slice.val s with
  | nil => rfl
  | cons x xs =>
    by_cases h : x = 43#u8
    · subst x; rfl
    · have ne : x.val ≠ 43 := fun e => h (UScalar.eq_of_val_eq e)
      simp [ne, Ne.symm h, List.isPrefixOf]

theorem grammar (bs : List Nat) (neg : Bool) (ds : List Nat) :
    tokens bs = some (neg, ds) ↔
      bs.head? ≠ some 43 ∧ decimal.split true bs = .Ok (neg, ds) := by
  cases bs with
  | nil => simp [tokens, decimal.split]
  | cons b bs =>
    by_cases plus : b = 43
    · simp [tokens, plus]
    by_cases minus : b = 45
    · cases bs <;> simp [tokens, decimal.split, minus]
    · simp [tokens, decimal.split, minus, plus]

def parsed (s : Str) : Option Std.I64 :=
  if (codes s).head? = some 43 then none
  else match decimal.signed .I64 s with
    | .Ok n => some n
    | .Err _ => none

theorem exactSigned (s : Str) (n : Std.I64) :
    parsed s = some n ↔ denotes s n.val := by
  have asResult :
      (match decimal.signed .I64 s with
       | .Ok m => some m
       | .Err _ => none) = some n ↔ decimal.signed .I64 s = .Ok n := by
    cases decimal.signed .I64 s <;> simp
  unfold parsed denotes
  simp only [grammar]
  by_cases h : (codes s).head? = some 43
  · simp [h]
  · rw [ite_eq_right h, asResult, decimal.signed_ok]
    simp only [ne_eq, h, not_false_eq_true, true_and]

def count (s : Str) : Option Std.U64 := (parsed s).map (IScalar.hcast .U64)

theorem byteCount (s : Str) (b : Std.U64) :
    count s = some b ↔ ∃ z : Int, denotes s z ∧ -2^63 ≤ z ∧ z < 2^63 ∧
      b.val = (z % 2^64).toNat := by
  rw [count, Option.map_eq_some_iff]
  constructor
  · rintro ⟨n, h, rfl⟩
    exact ⟨n.val, (exactSigned s n).mp h, n.hBounds.1, n.hBounds.2,
      IScalar.hcast_val_eq _ _⟩
  · rintro ⟨z, digits, lo, hi, eq⟩
    let n : Std.I64 := IScalar.ofIntCore z ⟨lo, hi⟩
    have val : n.val = z := IScalar.ofInt_val_eq _
    refine ⟨n, (exactSigned s n).mpr (val.symm ▸ digits), UScalar.eq_of_val_eq ?_⟩
    rw [IScalar.hcast_val_eq, val]
    exact eq.symm

#print axioms plus
#print axioms grammar
#print axioms exactSigned
#print axioms byteCount

end Wasm.Operands
