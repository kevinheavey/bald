import GlobalSize
import LinkDemandMir

open Aeneas Aeneas.Std Result
namespace LinkDemand.Extracted

open bald_elf_replace_image in
theorem eligible (s : bald_elf_replace_image.bald_elf_replace_elf.Symbol) :
    bald_elf_replace_image.eligible s =
      ok (Mir.eligible (s.info.val / 16) (s.other.val % 4) s.shndx.val) := by
  let b : Std.U8 := ⟨s.info.bv.ushiftRight 4⟩
  have shift : s.info >>> 4#i32 = ok b := rfl
  have hv : b.val = s.info.val / 16 := by
    change (s.info.bv >>> 4).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have vis : (s.other &&& 3#u8).val = s.other.val % 4 := by
    change (s.other.val &&& (2^2-1)) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have eq {t} (x y : UScalar t) : x = y ↔ x.val = y.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  simp only [bald_elf_replace_image.eligible, Mir.eligible,
    bald_elf_replace_image.bald_elf_replace_elf.Symbol.binding,
    bald_elf_replace_image.bald_elf_replace_elf.Symbol.visibility,
    bald_elf_replace_image.bald_elf_replace_elf.STV_DEFAULT, bald_elf_types.STB_LOCAL,
    bald_elf_types.SHN_UNDEF,shift,lift,bind_ok]
  split_ifs <;> simp [eq,hv,vis,bne_iff_ne] at * <;> grind

#print axioms eligible
end LinkDemand.Extracted
