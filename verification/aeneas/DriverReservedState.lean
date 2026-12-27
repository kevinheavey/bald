import ElfReservedSymbols

/-! Inputs for the ULLBC trace of dynamic::bind. These are the production
ObjectFile and Resolution types and both ELF constants. Only the last
lemma concerns a function inside the AArch64 scan. -/
open Aeneas Aeneas.Std Result bald_elf_reserved_symbols
namespace LinkReference.Equivalence.DriverReservedState
open bald_input_types (ObjectFile GlobalId)
open bald_resolve_types (Resolution)

variable {σ : Type} [Foreign σ]

theorem first_x86 (files : Slice (ObjectFile (σ := σ))) (first : ObjectFile (σ := σ))
    (head : files.val.head? = some first) (machine : first.e_machine = 62#u16) :
    core.slice.Slice.first files = ok (some first) ∧
    first.e_machine = bald_elf_types.EM_X86_64 ∧
    (first.e_machine != bald_elf_types.EM_AARCH64) = true := by
  refine ⟨by rw [core.slice.Slice.first, head], ?_⟩
  rw [machine, bald_elf_types.EM_X86_64, bald_elf_types.EM_AARCH64]
  decide

theorem arm_machine : bald_elf_types.EM_AARCH64 = 183#u16 := by
  unfold bald_elf_types.EM_AARCH64
  rfl

/-- A self-reference to _DYNAMIC cannot be screened out as a null
target. This test short-circuits even before the vector access. -/
theorem self_not_null (r : Resolution (σ := σ)) (i : GlobalId) :
    dynamic.is_null r i i = ok false := by
  simp [dynamic.is_null, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    GlobalId.Insts.CoreCmpPartialEqGlobalId.eq]

#print axioms first_x86
#print axioms arm_machine
#print axioms self_not_null
end LinkReference.Equivalence.DriverReservedState
