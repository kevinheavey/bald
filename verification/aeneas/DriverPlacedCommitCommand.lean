import DriverRouteEvidenceWitness
import DriverPositiveExampleCommand

/-! Both flag choices use the actual PC object snapshot. Only the command
and the route test are evaluated here. Selection is a separate boundary. -/
open LinkReference LinkReference.Equivalence DriverPositiveExample
namespace DriverPlacedCommit

def args (strip : Bool) := DriverGnuDomain.argv strip ["a.o","b.o"]
def job (strip : Bool) := (DriverStripParity.state strip ["a.o","b.o"]).job

open DriverRouteEvidence (CommandFacts Ordinary)
open DriverRouteEvidence.Witness (layout)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem command (strip : Bool) :
    CommandFacts .gnu PC.files (args strip) (job strip) layout ∧
    Ordinary (job strip) layout ∧ (job strip).output = "out" ∧
    (job strip).loading.missing.fatal = false ∧ (job strip).finish.buildId = none ∧
    (job strip).finish.strip = (if strip then .all else .nothing) := by
  have plugged : plugins (args strip) := by
    have no : (args strip).all
        (fun w => !(w.startsWith "-plugin-opt" || w.startsWith "--plugin-opt")) = true := by
      cases strip <;> decide +kernel
    intro w hw o
    have := List.all_eq_true.mp no w hw
    rcases o with o | o <;> simp [o] at this
  have given : ∀ o ∈ (job strip).given, o ∉ unshared := by
    have none_ : (job strip).given.all (fun o => !unshared.contains o) = true := by
      cases strip <;> decide +kernel
    intro o mem no
    have := List.all_eq_true.mp none_ o mem
    simp [no] at this
  have hands : Hands PC.files (args strip) (job strip) := .intro
    (s := DriverStripParity.state strip ["a.o","b.o"])
    (show (Invocation.gnu.expand (args strip) : CoreLink.Snapshot _).run PC.files =
       .ok (args strip) from by cases strip <;> kernel_rfl)
    plugged (by cases strip <;> kernel_rfl) given (by rfl)
    (by change (job strip).options.flavor ≠ some .lld
        rw [show (job strip).options.flavor = some .gnu from rfl]; decide)
    (.inr (by cases strip <;> kernel_rfl))
  have covers := PC.covers
  simp only [SystemLink.Meaning.Covers,Bool.and_eq_true,beq_iff_eq] at covers
  refine ⟨⟨hands,PC.program.options,PC.covers,covers.1.symm⟩,?_,rfl,rfl,rfl,rfl⟩
  constructor
  · rfl
  · rfl
  · rfl
  · intro h; cases h
  · rfl
  · exact .inl rfl
  · rfl
  · rfl
  · decide
  · rfl
  · rfl

#print axioms command
end DriverPlacedCommit
