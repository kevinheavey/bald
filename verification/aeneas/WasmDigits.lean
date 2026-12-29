import Aeneas

/-! Decode base-128 digits over natural numbers. The recursion follows the
wire order. Truncation and an unterminated tenth digit have no value, but
the returned count includes every byte actually inspected. Overflow is
checked separately, after decoding all significant bits. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Room

abbrev Bytes := Slice Std.U8

theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

def digits : Nat → List Std.U8 → Nat × Option Nat
  | 0, _ | _, [] => (0,none)
  | fuel+1, b :: tail =>
    if b.val < 128 then (1,some b.val)
    else
      let rest := digits fuel tail
      (1 + rest.1, rest.2.map (fun high => b.val % 128 + 128 * high))

theorem digits_length (n : Nat) (xs : List Std.U8) :
    (digits n xs).1 ≤ xs.length ∧ (digits n xs).1 ≤ n := by
  induction n generalizing xs with
  | zero => simp [digits]
  | succ n ih =>
    cases xs with
    | nil => simp [digits]
    | cons b xs =>
      specialize ih xs
      rw [digits]
      split <;> simp only [List.length_cons] <;> omega

def fit (x : Option Nat) : Option Nat := x.filter (fun v => decide (v < 2^64))

def extend (v k : Nat) (xs : Option Nat) := fit (xs.map (fun u => v + u * 2^k))

theorem extend_step (v k b : Nat) (xs : Option Nat) :
    extend v k (xs.map (fun n => b % 128 + 128 * n)) =
      extend (v + b % 128 * 2^k) (k+7) xs := by
  cases xs with
  | none => rfl
  | some x =>
    simp only [extend, Option.map_some, pow_add]
    congr 2
    ring

theorem high (b : Std.U8) : (b &&& 128#u8) = 0#u8 ↔ b.val < 128 := by
  have check : b.val &&& 2^7 = 0 ↔ b.val < 2^7 := by
    constructor
    · intro zero
      by_contra h
      have set := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt
        (Nat.le_of_not_lt h) (show b.val < 2^(7+1) from b.bv.isLt)
      have test := congrArg (fun n => Nat.testBit n 7) zero
      simp only [Nat.testBit_and,Nat.testBit_two_pow,set] at test
      contradiction
    · intro small
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and,Nat.testBit_two_pow]
      by_cases h : 7 = i
      · subst i
        simp [Nat.testBit_lt_two_pow small]
      · simp [h]
  constructor
  · intro eq
    apply check.mp
    have value := congrArg UScalar.val eq
    rw [UScalar.val_and] at value
    exact value
  · intro low
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and]
    exact check.mpr low

theorem digit (b : Std.U8) :
    (core.convert.num.FromU64U8.from (b &&& 127#u8)).val = b.val % 128 := by
  rw [core.convert.num.FromU64U8.from_val_eq, UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.val 7

theorem accumulate (v : Std.U64) (b : Std.U8) (k : Std.I32)
    (lo : 0 ≤ k.val) (hi : k.val ≤ 56 ∨ (k.val = 63 ∧ b.val ≤ 1))
    (room : v.val < 2^k.toNat) :
    ∃ z : Std.U64, core.convert.num.FromU64U8.from (b &&& 127#u8) <<< k = ok z ∧
    (v ||| z).val = v.val + b.val % 128 * 2^k.toNat ∧
    (v ||| z).val < 2^(k.toNat+7) := by
  have wide : b.val % 128 * 2^k.toNat < 2^64 := by
    rcases hi with le | ⟨last,small⟩
    · have pow : 2^k.toNat ≤ 2^56 := Nat.pow_le_pow_right (by decide) (by simp; omega)
      have lt := Nat.mul_lt_mul_of_pos_right (show b.val % 128 < 128 by omega)
        (show 0 < 2^k.toNat by positivity)
      omega
    · have eq : k.toNat = 63 := by simp [last]
      rw [eq]
      omega
  have spec := UScalar.ShiftLeft_IScalar_spec
    (core.convert.num.FromU64U8.from (b &&& 127#u8)) k (2^64) lo
    (by rw [UScalarTy.U64_numBits_eq]; omega) (by rw [UScalar.size_def]; rfl)
  obtain ⟨z,h,eq,_⟩ := returned spec
  rw [digit, Nat.shiftLeft_eq, Nat.mod_eq_of_lt wide] at eq
  have sum : (v ||| z).val = v.val + b.val % 128 * 2^k.toNat := by
    rw [UScalar.val_or, eq, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt room,
      Nat.shiftLeft_eq, Nat.add_comm]
  refine ⟨z,h,sum,?_⟩
  rw [sum, pow_add]
  have mul := Nat.mul_le_mul_right (2^k.toNat) (show b.val % 128 ≤ 127 by omega)
  omega

end Wasm.Room
