import LinkReferenceSystemEquivalence
import SystemLinkReader

/-! Reading a chosen object's original bytes in the unexcused part of the system claim. -/
namespace LinkReference.Equivalence
open SystemLink Relr.Elf Relr.Elf.Objects

/-- The chosen file can have been tidied. Only its bytes are used here.
The conclusions about fields are for the actual result of reading those
bytes, and the size and padding conditions are those needed by ParseClaim. -/
theorem chosen_read {p : SystemLink.Meaning.Selection} {file o : ObjectFile} {path : String}
    (required : ¬ Excused p) (chosen : file ∈ p.link.source.files) (present : file.bytes.size ≠ 0)
    (read : ObjectFile.read path file.bytes = .ok o) (x86 : o.machine = .x86) :
    file.bytes.size < 2^32 ∧ (bytes file.bytes 14 ≠ 2 ∧ bytes file.bytes 15 ≠ 1) ∧
    ∃ f, readInfoAs 8 1 file.bytes = .ok f ∧ ¬ Malformed file.bytes f ∧
      SystemLink.Reader.Retained path file.bytes o f := by
  have fit : ¬ Unfit file.bytes := fun bad => required (.damaged chosen present bad)
  obtain ⟨f,old,good,same⟩ := SystemLink.Reader.retained_of_fit (bad := Malformed file.bytes) read x86 fit
  have small : ¬ 2^32 - 1 ≤ file.bytes.size := fun h => good (.huge h)
  exact ⟨by omega,⟨fun h => good (.marked (.inl h)),fun h => good (.marked (.inr h))⟩,f,old,good,same⟩

#print axioms chosen_read
end LinkReference.Equivalence
