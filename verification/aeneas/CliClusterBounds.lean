import CliClusterScan

/-! Successful recognition gives an actual prefix of switches. If a
tail is left, its first byte takes a value and warnings have already
been silenced, either on entry or by -w earlier in this same word. -/
open Aeneas Aeneas.Std Result
namespace CliCluster
set_option maxHeartbeats 1200000

structure Prefix (xs : List Std.U8) (quiet : Bool) (n : Nat) : Prop where
  bound : n ≤ xs.length
  flags : ∀ b ∈ xs.take n, b ∈ switches
  tail : n < xs.length → (quiet ∨ 119#u8 ∈ xs.take n) ∧ ∃ c ∈ valued, xs[n]? = some c

theorem prefixOf (xs : List Std.U8) (quiet : Bool) (k n : Nat)
    (hit : analyze k quiet xs = .Ok (some n)) : k ≤ n ∧ Prefix xs quiet (n-k) := by
  induction xs generalizing k quiet with
  | nil =>
    simp [analyze] at hit
    subst n
    rw [Nat.sub_self]
    exact ⟨le_rfl, ⟨by simp, by simp, by simp⟩⟩
  | cons b bs ih =>
    rw [analyze] at hit
    by_cases switch : b ∈ switches
    · by_cases early : lastOnly b ∧ bs ≠ []
      · simp [switch, early] at hit
      simp only [switch, early, ↓reduceIte] at hit
      obtain ⟨lower, rest⟩ := ih _ _ hit
      refine ⟨by omega, ?_⟩
      have offset : n-k = n-(k+1)+1 := by omega
      rw [offset]
      constructor
      · simpa using rest.bound
      · simpa [switch] using rest.flags
      · intro more
        obtain ⟨silent, tail⟩ := rest.tail (by simpa using more)
        refine ⟨?_, by simpa using tail⟩
        simp only [Bool.or_eq_true, beq_iff_eq] at silent
        simp only [List.take_succ_cons, List.mem_cons]
        grind
    · by_cases takes : b ∈ valued
      · cases quiet <;> simp [switch, takes] at hit
        subst n
        rw [Nat.sub_self]
        exact ⟨le_rfl, ⟨by simp, by simp, fun _ => ⟨.inl rfl, b, takes, rfl⟩⟩⟩
      · simp [switch,takes] at hit

theorem nonempty {b : Std.U8} (xs : List Std.U8) (quiet : Bool) (n : Nat)
    (flag : b ∈ switches) (hit : analyze 0 quiet (b :: xs) = .Ok (some n)) :
    0 < n ∧ Prefix (b :: xs) quiet n := by
  refine ⟨?_, by simpa using (prefixOf _ _ _ _ hit).2⟩
  simp only [analyze, flag, ↓reduceIte] at hit
  split at hit
  · contradiction
  · exact (prefixOf _ _ _ _ hit).1

end CliCluster
