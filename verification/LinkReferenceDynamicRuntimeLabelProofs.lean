import LinkReferenceDynamicRuntimeTemplate
import LinkReferenceDynamicRuntimeAbi
import LinkReferenceDynamicRuntimeCallbacks
import LinkReferenceDynamicTlsRuntimeProofs

/-! Unsized STT_FUNCs retain their ABI size and use a separate, bounded
extent for reading instructions. No function or data declaration later
in the same section may begin inside the compared interval. -/
namespace LinkReference.Dynamic
open Relr.Elf

theorem beforeBoundary (s : Objects.Symbol) (n k : Nat) (ts : List Objects.Symbol) :
    k ≤ boundary s n ts ↔ k ≤ n ∧ ∀ t ∈ ts, t.sect = s.sect →
      (t.kind = 1 ∨ t.kind = 2) → s.value < t.value → k ≤ t.value := by
  induction ts generalizing n with
  | nil => simp [boundary]
  | cons t ts ih =>
    simp only [boundary,List.foldl_cons] at *
    split
    · rename_i test
      simp only [Bool.and_eq_true, Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at test
      have both : k ≤ min n t.value ↔ k ≤ n ∧ k ≤ t.value := by omega
      rw [ih,both]
      simp only [List.forall_mem_cons]
      exact ⟨fun h => ⟨h.1.1,fun _ _ _ => h.1.2,h.2⟩,
        fun h => ⟨⟨h.1,h.2.1 test.1.1 test.1.2 test.2⟩,h.2.2⟩⟩
    · rename_i test
      rw [ih]
      simp only [List.forall_mem_cons]
      exact ⟨fun h => ⟨h.1,fun sec kind later => False.elim (test (by
        simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
        exact ⟨⟨sec,kind⟩,later⟩)),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem nonemptyBoundary {s : Objects.Symbol} {n : Nat} (inside : s.value < n)
    (ts : List Objects.Symbol) : s.value < boundary s n ts :=
  (beforeBoundary s n (s.value+1) ts).mpr ⟨inside,fun _ _ _ _ later => later⟩

end LinkReference.Dynamic
