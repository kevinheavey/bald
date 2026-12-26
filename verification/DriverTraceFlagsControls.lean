import DriverTraceFlagsRetained
import DriverGnuDomainExamples
import DriverPositiveExample

namespace LinkReference.Equivalence.DriverTraceFlags.Controls
open DriverGnuDomain DriverPositiveExample SystemLink SystemLink.Meaning

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The caller's writable section and a non-allocated table exercise both
paths in readSection. In particular the table keeps SHF_INFO_LINK. -/
theorem original :
    word PC.first 3 = 3 ∧ PC.a.sections[3]!.tls = false ∧
    Case.mergeable PC.a.sections[3]! = false ∧ word PC.first 2 = 64 := by
  have data := readFlags caller PC.read_a
    (show PC.a.sections[3]? = some PC.a.sections[3]! by kernel_rfl)
  have table := readFlags caller PC.read_a
    (show PC.a.sections[2]? = some PC.a.sections[2]! by kernel_rfl)
  exact ⟨data.2.1.symm.trans (by kernel_rfl),data.2.2.1,data.2.2.2,
    table.2.1.symm.trans (by kernel_rfl)⟩

open SystemLink.Stages in
/-- Atom 1 is the caller's section 3, retained by the all-kept layout. -/
theorem placedData :
    1 ∈ placed PC.program (fun _ => true) ∧ (LayoutPart.of PC.program 1).thread = false ∧
    ∀ w image, Case.whole ((Case.mk PC.program w image).data 1) = true := by
  refine placed_of_kept PC.asked PC.unexcused (by decide +kernel) ?_ (by kernel_rfl) rfl
  rw [show PC.program.link.source.files[PC.program.atoms[1]!.file]!.bytes = PC.one by kernel_rfl,
    PC.one_is]
  exact caller

private def observe (b : ByteArray) : Option (Nat × Bool × Bool × Bool) := do
  let o ← (ObjectFile.read "a.o" b).toOption
  let d ← o.sections[3]?
  return (d.flags,d.tls,Case.mergeable d,Case.whole d)

/-- e_shoff = 248. Change just one byte of sh_flags at 248 + 64*3 + 8.
TLS alone keeps the section whole, merging alone breaks that premise. -/
theorem tlsOnly :
    regular (PC.first.set! 449 4) = false ∧
    observe (PC.first.set! 449 4) = some (0x403,true,false,true) := by
  constructor
  · kernel_rfl
  · unfold observe
    rw [SystemExample.plain_is]
    kernel_rfl

theorem mergeOnly :
    regular (PC.first.set! 448 19) = false ∧
    observe (PC.first.set! 448 19) = some (0x13,false,true,false) := by
  constructor
  · kernel_rfl
  · unfold observe
    rw [SystemExample.plain_is]
    kernel_rfl

#print axioms original
#print axioms placedData
#print axioms tlsOnly
#print axioms mergeOnly
end LinkReference.Equivalence.DriverTraceFlags.Controls
