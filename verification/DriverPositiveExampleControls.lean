import DriverPositiveExample

/-! The original pair has no relocation. The PC32 pair keeps one field
in the first object's text, resolved to the second object's text.
Deleting b.o would remove the target of that reference. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open DriverRouteEvidence.Witness (args)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem noFields : Original.image.fields = #[] := by cbv

namespace PC
theorem crossFile :
    (program.atoms.toList.flatMap fun a => a.data.relocs.toList.map fun r =>
      (a.file,a.data.index,r.offset,r.code,r.symbol,r.addend)) = [(0,1,3,2,2,-4)] ∧
    program.link.place (program.link.key 0 2) = .inside 1 1 0 ∧
    image.fields.toList.map (·.value) = [1] := by
  exact ⟨by kernel_rfl,by kernel_rfl,by decide_cbv⟩

/-- The input displacement is zero. In the returned ET_EXEC the field
at .text + 3 spans four bytes and now points one byte past the lea. -/
theorem patched :
    Relr.Elf.number first 67 4 = 0 ∧
    (referenceFor .gnu files args).map (fun out =>
      (Relr.Elf.number out 16 2, Relr.Elf.number out 24 8, Relr.Elf.number out 4099 4)) =
      some (2,0x401000,1) := by
  rw [refers,← file_is]
  exact ⟨by decide +kernel,by decide_cbv⟩

/-- For a linker meeting the claim on this command, the acceptance
disjunction forces an output and agreement specifies its meaning. -/
theorem mustLink {on bald} (eqv : SystemEquivalentIfFor .gnu on bald) (member : on files args) :
    ∃ out, bald files args = some out ∧ Shows program out := by
  obtain ⟨ask,ref,no⟩ := positive
  have ok := (eqv.accepts files args program member ask (by rw [ref]; rfl)).resolve_right no
  cases answer : bald files args with
  | none => rw [answer] at ok; cases ok
  | some out => exact ⟨out,rfl,(eqv.agrees files args program own out member ask ref answer).2⟩

#print axioms patched
#print axioms crossFile
#print axioms mustLink
end PC
#print axioms noFields
end LinkReference.Equivalence.DriverPositiveExample
