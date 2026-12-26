import LinkReferenceSystemReader
import SystemExampleAsks

/-! The first file selected by the two-object static PIE command. -/
namespace SystemExample
open LinkReference LinkReference.Equivalence LinkShared LinkShared.Run SystemLink
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- Use the actual command and its first chosen file. For this example
the older read is already known independently of any excuses. -/
theorem selected_first :
    ∃ file ∈ program.link.source.files, file.bytes = first ∧
      ∃ raw, ObjectFile.read file.path first = .ok raw ∧
        SystemLink.Reader.Retained file.path first raw info₁ ∧ file.sections = raw.sections := by
  let file := chosen[0]!
  have at_ : program.link.source.files[0]? = some file := by
    rw [← Array.getElem?_toList,show program.link.source.files.toList = chosen from chosen_is]
    unfold file
    kernel_rfl
  have bytes : file.bytes = first := by
    rw [← one_is]
    unfold file
    kernel_rfl
  have large : 64 < file.bytes.size := by rw [bytes]; decide +kernel
  have mem := Array.mem_of_getElem? at_
  obtain ⟨_,_,raw,_,_,_,_,_,_,read,x86,like⟩ := selected_input asks mem large
  rw [bytes] at read
  refine ⟨file,mem,bytes,raw,read,SystemLink.Reader.retained read x86 read₁.1,?_⟩
  unfold Finish.bound Resolved.plain at like
  split at like <;> split at like <;> exact like.sections

#print axioms selected_first
end SystemExample
