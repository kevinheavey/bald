import RelrObjects

/-! Stream 126. Check the ELF64 output directory independently of the
selected atoms. In particular a writer could add a section of its own.
Require a readable directory, but no symbol table. -/
namespace DriverNoRoutines
open Relr.Elf Relr.Elf.Objects

def row (b : ByteArray) (i : Nat) := number b 40 8 + 64*i

def header (b : ByteArray) (i : Nat) := readSection b 8 i (row b i)

def sectionName (b : ByteArray) (i : Nat) :=
  nameAt b (header b (sectionNames b)) (number b (row b i) 4)

def routineName (s : String) : Bool := s == ".init" || s == ".fini"

/-- Reject an unreadable name even if the section has no execution flag.
A load segment can grant execute permission to the entire page. -/
def clearRow (b : ByteArray) (i : Nat) : Bool :=
  (header b i).size == 0 || match sectionName b i with
    | .error _ => false
    | .ok name => name != ".init".toList.map Char.toNat && name != ".fini".toList.map Char.toNat

def output (b : ByteArray) : Bool :=
  let start := number b 40 8
  let strings := header b (sectionNames b)
  b.size ≥ 64 && number b 16 2 == 2 && number b 58 2 == 64 &&
    start ≥ 64 && start + 64 * sectionCount b ≤ b.size && directoryEncoding b &&
    strings.kind == 3 && strings.start + strings.size ≤ b.size &&
    (List.range (sectionCount b)).all (clearRow b)

/-- No nonempty output row can have either name, even if it was synthesized. -/
theorem output_empty {b : ByteArray} (ok : output b = true)
    {i : Nat} (hi : i < sectionCount b) {s : String} (routine : routineName s = true)
    (named : sectionName b i = .ok (s.toList.map Char.toNat)) :
    (header b i).size = 0 := by
  simp only [output, Bool.and_eq_true] at ok
  have rowOk := List.all_eq_true.mp ok.2 i (List.mem_range.mpr hi)
  simp only [routineName, Bool.or_eq_true, beq_iff_eq] at routine
  rcases routine with rfl | rfl <;> simpa [clearRow, named] using rowOk

end DriverNoRoutines
