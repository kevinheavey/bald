import DriverDomainByteControls
import EvaluateMatch
import DriverFramesPair
import DriverPositiveExampleInput

/-! Rename the caller's one-byte data section without touching its code,
PC32 relocation or symbol table. Both spellings fall outside the raw domain.
Only the exact spelling adds the section during growth and forces a record read. -/
namespace LinkReference.Equivalence.DriverFramesPair.Controls
open SystemLink SystemLink.Meaning SystemLink.Stages DriverPositiveExample

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

/-- Move the 49-byte section string table to EOF (760), append a name and
point section 3 at it. Section 7 describes the relocated table. -/
private def renameData (name : String) : ByteArray :=
  let names := PC.first.extract 192 241 ++ name.toUTF8.push 0
  let b := (PC.first.set! 440 49).set! 720 248
  ((b.set! 721 2).set! 728 (UInt8.ofNat names.size)) ++ names

-- After the checked read, growth only needs the decoded sections.
attribute [local cbv_opaque] renameData

private def renamed (name : String) : ObjectFile :=
  let sections := PC.a0.sections
  let data := { sections[3]! with name := name }
  let strings := { sections[7]! with size := 49 + name.utf8ByteSize + 1 }
  { PC.a0 with bytes := renameData name, sections := (sections.set! 3 data).set! 7 strings }

/-- Begin with just the code atom. Keep the source section available to
Selection.grown even though it isn't among the initial atoms. -/
private def observe (b : ByteArray) : Option (String × Bool × Nat × List Nat × Option Nat) := do
  let o ← (ObjectFile.read "a.o" b).toOption
  let text ← o.sections[1]?
  let reloc ← text.relocs[0]?
  let data ← o.sections[3]?
  let p : Selection := { options := { fixed := true }
                         link := ⟨{ files := #[o], dropped := #[{}] },#[0]⟩
                         atoms := #[⟨0,text⟩] }
  let q := p.grown []
  return (data.name,Live.candidate p.link.source 0 3,reloc.code,
    q.atoms.toList.map (·.data.index),(described q (fun _ => true)).toOption.map List.length)

open DriverDomainByteControls
attribute [local cbv_opaque] image
attribute [local cbv_eval] imageSize imageByte imageNumber imageExtract SparseFile.get_byte

-- Candidate little-endian digits. Adjust sh_name, sh_offset and sh_size,
-- then append the original string table and the new zero-terminated name.
-- checkedImage compares every byte against renameData before either read.
private abbrev packedCaller (name : String) : Nat :=
  let table := (PC.oneNumber >>> (8*192)) % (1 <<< (8*49))
  PC.oneNumber + ((49-38) <<< (8*440)) + ((760-192) <<< (8*720)) +
    ((name.utf8ByteSize+1) <<< (8*728)) + (table <<< (8*760)) +
    (packBytes name.toUTF8 <<< (8*809))

theorem suffix :
    DriverGnuDomain.regular (renameData ".eh_frame.extra") = false ∧
    observe (renameData ".eh_frame.extra") = some (".eh_frame.extra",true,2,[1],some 0) := by
  have bytes := checkedImage (b := renameData ".eh_frame.extra") 825
    (packedCaller ".eh_frame.extra") (by kernel_rfl)
  have read : ObjectFile.read "a.o" (renameData ".eh_frame.extra") =
      .ok (renamed ".eh_frame.extra") := by
    unfold renamed
    rw [SystemExample.plain_is, bytes]
    cbv
  refine ⟨by rw [bytes]; decide_cbv,?_⟩
  unfold observe
  rw [read]
  decide_cbv

/-- The same byte is too short to be an unwind record. Treating the exact
name as absent would silently turn this failure into an empty list. -/
theorem exactName :
    DriverGnuDomain.regular (renameData ".eh_frame") = false ∧
    observe (renameData ".eh_frame") = some (".eh_frame",true,2,[1,3],none) := by
  have bytes := checkedImage (b := renameData ".eh_frame") 819
    (packedCaller ".eh_frame") (by kernel_rfl)
  have read : ObjectFile.read "a.o" (renameData ".eh_frame") =
      .ok (renamed ".eh_frame") := by
    unfold renamed
    rw [SystemExample.plain_is, bytes]
    cbv
  refine ⟨by rw [bytes]; decide_cbv,?_⟩
  unfold observe
  rw [read]
  decide_cbv

#print axioms suffix
#print axioms exactName
end LinkReference.Equivalence.DriverFramesPair.Controls
