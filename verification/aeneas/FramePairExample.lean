import FramePair

/-! Three atoms with room between two of them, for which the assumptions about finding a target hold. -/
open Aeneas Aeneas.Std Result
namespace FramePairExample
open bald_macho_eh_prune

def atoms : Slice Atom := .from [(0#u64,16#u64,1#u32),(16#u64,40#u64,2#u32),(64#u64,80#u64,3#u32)] (by simp; scalar_tac)
theorem listed : atoms.val = [(0#u64,16#u64,1#u32),(16#u64,40#u64,2#u32),(64#u64,80#u64,3#u32)] := rfl

theorem finds (target : Std.U64) : ∃ o, implicit.containing atoms target = ok o ∧ ∀ n, o = some n ↔ ∃ a ∈ atoms.val, a.1.val ≤ target.val ∧ target.val < a.2.1.val ∧ a.2.2 = n :=
  containing_exact atoms target (by rw [listed]; simp) (by rw [listed]; simp)

/-- **Address 16 is in the second atom**, whose number is 2, and 50 in none. -/
theorem found : implicit.containing atoms 16#u64 = ok (some 2#u32) ∧ implicit.containing atoms 50#u64 = ok none := by
  obtain ⟨o,run,is⟩ := finds 16#u64
  obtain ⟨q,run',is'⟩ := finds 50#u64
  refine ⟨?_,?_⟩
  · rw [run,(is 2#u32).mpr ⟨(16#u64,40#u64,2#u32),by rw [listed]; simp,by decide,by decide,rfl⟩]
  · cases q with
    | none => exact run'
    | some n =>
      obtain ⟨a,m,low,high,-⟩ := (is' n).mp rfl
      rw [listed] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl <;> simp at low high

#print axioms found
end FramePairExample
