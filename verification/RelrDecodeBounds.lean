import RelrCodec

/-! Bounds shared by the Aeneas and MIR proofs of the ELF64 reader. -/
namespace Relr.RustDecode

theorem expanded_length (n base bits : Nat) :
    (expand 8 n base bits).length ≤ n := by
  induction n generalizing base bits with
  | zero => simp [expand]
  | succ n ih =>
    have h := ih (base+8) (bits/2)
    rw [expand]
    split
    · rw [List.length_cons]; omega
    · omega

/-- At most one push from the first word. All later words can produce
63 pushes each. This bound also applies at intermediate word boundaries. -/
def peak (n : Nat) := if n = 0 then 0 else 1 + 63 * (n - 1)

/-- This maximum can actually be reached. Every remaining bitmap has
all payload bits set. The guard ensures the final exclusive end fits. -/
theorem dense (n cur : Nat) (fit : cur + n * 504 < 2^64) :
    let ws := List.replicate n (2^64 - 1)
    readable (some cur) ws ∧ (load 8 cur ws).length = n * 63 := by
  induction n generalizing cur with
  | zero => simp [readable, load]
  | succ n ih =>
    obtain ⟨ok, len⟩ := ih (cur+504) (by omega)
    have full : ∀ (k x : Nat), (expand 8 k x (2^k - 1)).length = k := by
      intro k
      induction k with
      | zero => simp [expand]
      | succ k ih =>
        intro x
        have positive := Nat.two_pow_pos k
        rw [Nat.pow_succ, expand, ite_eq_left (by omega), List.length_cons,
            show (2^k*2 - 1)/2 = 2^k-1 by omega, ih]
    have cardinal := full 63 cur
    change (expand 8 (slots 8) cur ((2^64-1)/2)).length = 63 at cardinal
    have next : cur + 504 < 2^64 := by omega
    refine ⟨?_, ?_⟩
    · simp [readable, List.replicate_succ, next, ok]
    · rw [List.replicate_succ, load, ite_eq_right (by decide), List.length_append, cardinal]
      change 63 + (load 8 (cur+504) _).length = _
      rw [len]
      omega

/-- A sufficient capacity envelope for an allocator which starts at
8 words per input word and doubles at each full-buffer push. Even the
last growth request is below isize::MAX bytes on a 64-bit host.
This cannot guarantee that the operating system has that much memory. -/
theorem vector_budget (n : Nat) (budget : n * 512 < 2^63) :
    8*n*8 < 2^63 ∧ peak n * 8 < 2^63 ∧
    ∀ k, let cap := 8*n * 2^k
      cap < peak n → 2*cap*8 < 2^63 := by
  have limit : peak n ≤ 63*n := by unfold peak; split <;> omega
  refine ⟨by omega, by omega, ?_⟩
  intro k
  by_cases small : k < 3
  · have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h with rfl | rfl | rfl <;> dsimp <;> omega
  · have pow : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)
    have bound := Nat.mul_le_mul_left (8*n) pow
    dsimp
    omega

end Relr.RustDecode
