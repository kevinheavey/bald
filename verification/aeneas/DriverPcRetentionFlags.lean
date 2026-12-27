import DriverPositiveExampleCommand

/-! Command and selection fields on the unchanged PC32 pair. These are
the reference inputs to the SectionOptions projection. The Rust command
parser and the intervening field copies are outside the MIR slice. -/
namespace DriverPcRetention
open LinkReference LinkReference.Equivalence DriverPositiveExample DriverRouteEvidence.Witness

theorem flags : j1.finish.emitRelocs = false ∧ j1.options.flavor = some .gnu ∧
    PC.program.options.script = none ∧ PC.program.options.lazy = false ∧
    PC.program.options.fixed = true ∧ PC.program.link.source.libraries.size = 0 := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem flavor : PC.program.options.lazy = (j1.options.flavor == some .lld) := by
  rw [flags.2.1,flags.2.2.2.1]
  rfl

#print axioms flavor
#print axioms flags
end DriverPcRetention
