/-! File-qualified section IDs reserve a full ELF word for real
section indices. The upper half of a file's range is disjoint from
every SHT_SYMTAB_SHNDX entry, including the values whose low bits
spell SHN_ABS and SHN_COMMON. -/
namespace LinkIndex

abbrev stride : Nat := 0x200000000

/-- Keep absolute and COMMON symbols distinct from physical
sections with the same numbers throughout a static link. -/
def inputAbs := 0x10000fff1
def inputCommon := 0x10000fff2
def inputLargeCommon := 0x10000ff02

/-- The first number after `last` for sections that the linker makes. It leaves
out the rest of the range above, where a section would pass for COMMON. -/
def after (last : Nat) : Nat :=
  let index := last % stride
  if index < 2^32 then last+1 else last-index + max (index+1) 0x100010000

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
