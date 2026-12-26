import DriverDomainRelaRows

/-! A single raw section header, its name and three RELA records. The
first and last are equal, and target offsets are deliberately unsorted. -/
namespace LinkReference.Equivalence.DriverDomainRela.Controls
open DriverGnuDomain Relr.Elf.Objects SystemLink

private def sample : ByteArray :=
  let zeros := fun n => List.replicate n (0 : UInt8)
  let record := fun (offset addend : UInt8) =>
    [offset] ++ zeros 7 ++ [2] ++ zeros 7 ++ [addend] ++ zeros 7
  ⟨Array.mk (zeros 4 ++ [4,0,0,0,64] ++ zeros 15 ++ [80] ++ zeros 7 ++
    [72] ++ zeros 7 ++ [2,0,0,0,1] ++ zeros 11 ++ [24] ++ zeros 7 ++
    [46,114,101,108,97,46,116,101,120,116] ++ zeros 6 ++
    record 8 7 ++ record 0 9 ++ record 8 7)⟩

private def accepts (b : ByteArray) := smallSection b 64 11 0

private def observed (b : ByteArray) : Bool :=
  let t := Relr.Elf.Format.readSection {} b 3 0
  let s : Section := ⟨1,1,6,0,12,0,0,0⟩
  let f : FileInfo := ⟨#[t],2,#[⟨[],0,0,0,0,0⟩]⟩
  let ps := LinkObjects.rowOffsets f s
  let expected : List Reloc := [⟨8,2,0,7,none,none⟩,⟨0,2,0,9,none,none⟩,⟨8,2,0,7,none,none⟩]
  ps == [80,104,128] && ps.map (decode b) == expected &&
    (readRelocs .x86 b f #[t] s).toOption.map Array.toList == some expected

set_option maxHeartbeats 4000000

theorem repeated : accepts sample = true ∧ observed sample = true := by decide +kernel

/-- Same width, wrong type in the middle. NONE at the end would be
silently removed by the reader. The high byte matters too. -/
theorem wrongType : accepts (sample.set! 112 4) = false ∧
    accepts (sample.set! 136 0) = false ∧ accepts (sample.set! 139 1) = false := by
  decide +kernel

/-- Losing just the last addend byte leaves every type readable. -/
theorem bounds : accepts (sample.extract 0 151) = false ∧
    accepts (sample.set! 32 71) = false ∧ accepts (sample.set! 56 16) = false := by
  decide +kernel

#print axioms repeated
#print axioms wrongType
#print axioms bounds
end LinkReference.Equivalence.DriverDomainRela.Controls
