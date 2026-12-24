import InputDecompress
import Straight

/-! Which sections Bald always reads as the file has them. Only the others can have an entry in `decompressed`. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_input_decompress

/-- These are the loaded sections without SHF_COMPRESSED. -/
theorem kept_exact (flags : Std.U64) : ∃ b, sections.kept flags = ok b ∧ (b = true ↔ flags.val &&& 2 ≠ 0 ∧ flags.val &&& 0x800 = 0) := by
  have consts : bald_elf_types.SHF_ALLOC = ok 2#u64 ∧ bald_elf_types.SHF_COMPRESSED = ok 2048#u64 := by
    unfold bald_elf_types.SHF_ALLOC bald_elf_types.SHF_COMPRESSED
    constructor <;> rfl
  unfold sections.kept
  simp only [consts,lift,bind_ok]
  refine ⟨_,rfl,?_⟩
  rw [decide_eq_true_iff,UScalar.eq_equiv,UScalar.val_and,UScalar.val_or]
  show flags.val &&& (2 ||| 2048) = 2 ↔ _
  rw [Nat.and_or_distrib_left]
  have one : flags.val &&& 2 = 0 ∨ flags.val &&& 2 = 2 := by
    have := Nat.and_two_pow flags.val 1
    cases h : flags.val.testBit 1 <;> simp [h] at this <;> omega
  have two : flags.val &&& 2048 = 0 ∨ flags.val &&& 2048 = 2048 := by
    have := Nat.and_two_pow flags.val 11
    cases h : flags.val.testBit 11 <;> simp [h] at this <;> omega
  rcases one with a | a <;> rcases two with b | b <;> simp [a,b]

#print axioms kept_exact
end bald_input_decompress
