import StackPolicy

/-! Notes about the stack: of three files, the last one has none. -/
open Aeneas Aeneas.Std Result bald_elf_stack_policy
namespace StackPolicyExample

def notes : Slice Note := .from [.Plain,.Excluded,.Missing] (by simp; scalar_tac)

/-- **A missing note makes the stack executable** if the machine asks for it, and the third file is to blame. -/
theorem blamed : ∃ m, verdict (core.iter.traits.iterator.IteratorSliceIter Note) ⟨notes,0⟩ true 0#u64 = ok (.Executable (some m)) ∧ m.val = 2 := by
  obtain ⟨v,run,is⟩ := StackPolicy.verdict_exact (core.iter.traits.iterator.IteratorSliceIter Note) ⟨notes,0⟩ [.Plain,.Excluded,.Missing]
    (by simpa [notes] using core.iter.traits.iterator.Iterator.Yields.ofSlice notes 0) rfl (by simp; scalar_tac) true 0#u64
  unfold StackPolicy.Decides at is
  rw [ite_eq_right (by simp),ite_eq_right (by simp),ite_eq_left (by simp)] at is
  obtain ⟨m,rfl,at_,-⟩ := is
  refine ⟨m,run,?_⟩
  generalize m.val = n at at_ ⊢
  match n with
  | 0 | 1 => cases at_
  | 2 => rfl
  | n+3 => simp at at_

#print axioms blamed
end StackPolicyExample
