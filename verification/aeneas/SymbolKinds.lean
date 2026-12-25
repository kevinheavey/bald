import ResolveExtractPipeline
import Straight

/-! What Bald reads from a symbol's `st_info` and `st_shndx`. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_elf_abi (Sym)
namespace SymbolKinds

theorem binding_exact (s : Sym) : ∃ b : Std.U8, Sym.binding s = ok b ∧ (b = bald_elf_types.STB_WEAK ↔ s.st_info.val / 16 = 2) := by
  have run : Sym.binding s = ok ⟨s.st_info.bv >>> (4 : Nat)⟩ := by
    unfold Sym.binding
    first
      | exact (Straight.shr _ _ (by decide)).trans rfl
      | exact congrArg ok (UScalar.eq_of_val_eq rfl)
  refine ⟨_, run, ?_⟩
  have value : ((⟨s.st_info.bv >>> (4 : Nat)⟩ : Std.U8)).val = s.st_info.val / 16 := by
    show (s.st_info.bv >>> (4 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have two : bald_elf_types.STB_WEAK.val = 2 := by unfold bald_elf_types.STB_WEAK; rfl
  rw [UScalar.eq_equiv, value, two]

theorem undef_exact (s : Sym) : Sym.is_undef s = ok (decide (s.st_shndx.val = 0)) := by
  have zero : bald_elf_abi.SHN_UNDEF.val = 0 := by unfold bald_elf_abi.SHN_UNDEF; rfl
  unfold Sym.is_undef
  exact (congrArg ok (decide_eq_decide.mpr (by rw [UScalar.eq_equiv, zero])))

theorem common_exact (s : Sym) : Sym.is_common s = ok (decide (s.st_shndx.val = 0xfff2)) := by
  have own : bald_elf_abi.SHN_COMMON.val = 0xfff2 := by unfold bald_elf_abi.SHN_COMMON; rfl
  unfold Sym.is_common
  exact (congrArg ok (decide_eq_decide.mpr (by rw [UScalar.eq_equiv, own])))
end SymbolKinds
