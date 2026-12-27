import DriverUnifiedScope

/-! Bound the scan by the relocation records in the raw section directory.
Keep even unused sections and duplicate rows. Relating these records to the
visits of a particular implementation is a separate obligation. -/
namespace LinkReference.Equivalence.DriverGuardBound
open DriverGnuDomain Relr.Elf Relr.Elf.Objects

def headers (b : ByteArray) : List Nat :=
  (List.range (number b 60 2)).map fun i => number b 40 8 + 64*i

def relaOffsets (b : ByteArray) : List Nat :=
  (headers b).flatMap fun p =>
    if number b (p+4) 4 = 4 then
      (List.range (number b (p+32) 8 / 24)).map fun i => number b (p+24) 8 + 24*i
    else []

def codes (b : ByteArray) : List Nat :=
  (relaOffsets b).map fun r => number b (r+8) 4

variable {b : ByteArray} {p r : Nat}

private theorem small (reg : regular b = true) (mem : p ∈ headers b) :
    ∃ start size, smallSection b start size p = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
  simp only [regular,Bool.and_eq_true] at reg
  exact ⟨_,_,List.all_eq_true.mp reg.2 i hi⟩

theorem noOtherEncoding (reg : regular b = true) (mem : p ∈ headers b) :
    number b (p+4) 4 ≠ 9 ∧ number b (p+4) 4 ≠ crelKind := by
  obtain ⟨_,_,ok⟩ := small reg mem
  constructor
  · intro h; simp [smallSection,h] at ok
  · intro h; simp [smallSection,h,crelKind] at ok

theorem relaTable (reg : regular b = true) (mem : p ∈ headers b)
    (kind : number b (p+4) 4 = 4) :
    number b (p+56) 8 = 24 ∧ number b (p+32) 8 % 24 = 0 ∧
      ∀ i < number b (p+32) 8 / 24, number b (p+24) 8 + 24*i ∈ relaOffsets b := by
  obtain ⟨_,_,ok⟩ := small reg mem
  simp [smallSection,kind,and_assoc] at ok
  obtain ⟨_,_,_,_,_,stride,whole,_⟩ := ok
  refine ⟨stride,whole,fun i hi => List.mem_flatMap.mpr ⟨p,mem,?_⟩⟩
  rw [ite_eq_left kind]
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

/-- Each offset describes a whole ELF64 RELA record of the declared
stride. The type is the low word of r_info on this little-endian target. -/
theorem record (reg : regular b = true) (mem : r ∈ relaOffsets b) :
    r + 24 ≤ b.size ∧ number b (r+8) 4 = 2 := by
  obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp mem
  split at hr
  · rename_i kind
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    obtain ⟨_,_,ok⟩ := small reg hp
    simp [smallSection,kind,and_assoc] at ok
    obtain ⟨_,_,fits,_,_,_,_,_,rows⟩ := ok
    have lt := List.mem_range.mp hi
    exact ⟨by omega,rows i lt⟩
  · contradiction

theorem pc32 (reg : regular b = true) : ∀ c ∈ codes b, c = 2 := by
  intro c mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  exact (record reg hr).2

open DriverPositiveExample
open LinkShared (second)
set_option maxRecDepth 100000 in
theorem snapshotCodes :
    codes PC.first = [2] ∧ codes second = [] ∧ codes MissingPair.first = [2] := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

#print axioms noOtherEncoding
#print axioms relaTable
#print axioms record
#print axioms pc32
#print axioms snapshotCodes
end LinkReference.Equivalence.DriverGuardBound
