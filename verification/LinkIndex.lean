/-! File-qualified section IDs reserve a full ELF word for real
section indices. The upper half of a file's range is disjoint from
every SHT_SYMTAB_SHNDX entry, including the values whose low bits
spell SHN_ABS and SHN_COMMON. -/
namespace LinkIndex

abbrev stride : Nat := 0x200000000

/-- Only the input representation needs to distinguish an absolute
symbol or COMMON allocation from a physical section with the same number. -/
def inputAbs := 0x10000fff1
def inputCommon := 0x10000fff2
def inputLargeCommon := 0x10000ff02

def isCommon (s : Nat) : Bool := s == inputCommon || s == inputLargeCommon

theorem isCommon_iff {s : Nat} : isCommon s ↔ s = inputCommon ∨ s = inputLargeCommon := by
  simp [isCommon]

theorem physical {s : Nat} (lt : s < 2^32) : ¬isCommon s := by
  rw [isCommon_iff]
  unfold inputCommon inputLargeCommon
  omega

theorem split {i s : Nat} (lt : s < stride) :
    (s + stride * i) / stride = i ∧ (s + stride * i) % stride = s := by
  unfold stride at *
  omega

theorem unique {i s j t : Nat} (hs : s < stride) (ht : t < stride) :
    s + stride * i = t + stride * j ↔ i = j ∧ s = t := by
  unfold stride at *
  omega

end LinkIndex
