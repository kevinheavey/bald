import Aeneas

/-! A base-128 numeral has a single final digit and no leading zero
groups. All limbs are specified over naturals, independently of the
writer's pairwise shifts and casts. -/
open Aeneas Aeneas.Std Result
namespace Wasm.Wire

abbrev Bytes := List Std.U8
abbrev Buffer := alloc.vec.Vec Std.U8

def part (n : Nat) (more : Bool) : Std.U8 :=
  UScalar.ofNatCore (n % 128 + if more then 128 else 0) (by cases more <;> simp <;> omega)

@[simp] theorem partVal (n : Nat) (b : Bool) :
    (part n b).val = n % 128 + if b then 128 else 0 := by simp [part]

def leb (n : Nat) : Bytes :=
  if n < 128 then [part n false] else part n true :: leb (n / 128)
termination_by n
decreasing_by omega

theorem nonempty (n : Nat) : 0 < (leb n).length := by
  rw [leb]
  split <;> simp

theorem width (n k : Nat) :
    (leb n).length ≤ k ↔ 0 < k ∧ n < 128 ^ k := by
  induction k generalizing n with
  | zero => have := nonempty n; omega
  | succ k ih =>
    rw [leb]
    split
    · rename_i h
      have pos : 0 < 128 ^ k := by positivity
      simp [pow_succ]
      omega
    · rename_i h
      rw [List.length_cons,Nat.succ_le_succ_iff,ih,pow_succ,Nat.div_lt_iff_lt_mul (by decide)]
      cases k <;> simp_all

theorem length_eq (n : Nat) :
    (leb n).length = (n.log2 + 7) / 7 := by
  by_cases h : n = 0
  · subst n; rw [leb]; decide
  have tight (k : Nat) : (leb n).length ≤ k ↔ n.log2 < 7 * k := by
    have pow : 128^k = 2^(7*k) := by rw [pow_mul]; rfl
    rw [width,pow,← Nat.log2_lt h]
    omega
  have := (tight (leb n).length).mp (Nat.le_refl _)
  have := (tight ((n.log2 + 7) / 7)).mpr (by omega)
  omega

theorem position (n i : Nat) (inside : i < (leb n).length) :
    (leb n)[i]? = some (part (n / 128 ^ i) (decide (i+1 < (leb n).length))) := by
  induction i generalizing n with
  | zero =>
    rw [leb]
    split <;> simp [nonempty]
  | succ i ih =>
    rw [leb] at inside ⊢
    split at inside
    · simp at inside
    · rename_i large
      simp only [ite_eq_right large,List.length_cons,Nat.succ_lt_succ_iff,
        List.getElem?_cons_succ] at inside ⊢
      rw [ih _ inside,Nat.div_div_eq_div_mul,pow_succ']

theorem short32 (n : Std.U32) : (leb n.val).length ≤ 5 :=
  (width _ _).mpr ⟨by decide,by have h : n.val < 2^32 := n.bv.isLt; omega⟩
theorem short64 (n : Std.U64) : (leb n.val).length ≤ 10 :=
  (width _ _).mpr ⟨by decide,by have h : n.val < 2^64 := n.bv.isLt; omega⟩

#print axioms width
#print axioms length_eq
#print axioms position

end Wasm.Wire
