import Elf64Uncopied
import ParseRun

/-! The types of sections that are not loaded and that a patch may still leave to itself. An object
with any other type, such as a request for a library, is linked in full. -/
open Aeneas Aeneas.Std Result bald_elf64_uncopied
namespace RelinkSections

/-- Null, the symbol table and its strings, relocations, groups, extended indices, RISC-V attributes,
address-significant symbols and call counts. -/
theorem patched_exact (kind : Std.U32) : patched kind =
    ok (decide (kind.val ∈ [0,2,3,4,9,0x40000014,17,18,0x70000003,0x6fff4c03,0x6fff4c09])) := by
  unfold patched
  split
  all_goals try rfl
  rename_i a b c d e f g h i j k
  have other {n : Std.U32} (h : kind = n → False) : kind.val ≠ n.val := fun same => h (UScalar.eq_of_val_eq same)
  have := other a; have := other b; have := other c; have := other d; have := other e; have := other f
  have := other g; have := other h; have := other i; have := other j; have := other k
  clear a b c d e f g h i j k other
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or,decide_eq_false_iff_not,ok.injEq,Bool.false_eq,
    decide_eq_false_iff_not]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> assumption

#print axioms patched_exact
end RelinkSections
