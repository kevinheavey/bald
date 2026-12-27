import DriverHeaderNoteCommand
import DriverGnuDomainExamples

/-! The strip flag of the actual two-file GNU command, including the
job handed to the stages. -/
namespace DriverHeaderTail
open LinkReference LinkReference.Equivalence DriverGnuDomain DriverPositiveExample
open CoreLink (Snapshot)
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

abbrev paths := ["a.o","b.o"]
abbrev args (strip : Bool) := argv strip paths
abbrev job (strip : Bool) := (DriverStripParity.state strip paths).job

theorem domain (strip : Bool) : Domain PC.files (args strip) :=
  DriverStripParity.toggle (strip := true) (paths := paths) pc strip

theorem hands (strip : Bool) : HandsFor .gnu PC.files (args strip) (job strip) := by
  have interpreted : (Invocation.gnu.interpret (args strip) : Snapshot _).run PC.files =
      .ok (DriverStripParity.state strip paths) := by
    change (Command.interpret (args strip) : Snapshot _).run PC.files = _
    rw [DriverHeaderNote.gnu (domain strip)]
    exact congrArg (fun q : Snapshot _ => q.run PC.files) (DriverStripParity.parsed (domain strip))
  refine .intro (words := args strip) ?_ ?_ interpreted ?_ rfl ?_ (.inr ?_)
  · cases strip <;> kernel_rfl
  · have no : (args strip).all (fun w => !(w.startsWith "-plugin-opt" ||
        w.startsWith "--plugin-opt")) = true := by cases strip <;> decide +kernel
    intro w hw o
    have := List.all_eq_true.mp no w hw
    rcases o with o | o <;> simp [o] at this
  · have none : (job strip).given.all (fun o => !unshared.contains o) = true := by
      cases strip <;> decide +kernel
    intro o mem no
    have := List.all_eq_true.mp none o mem
    simp [no] at this
  · change (job strip).options.flavor ≠ some .lld
    cases strip <;> decide +kernel
  · cases strip <;> kernel_rfl

theorem stripMode {strip : Bool} {x : BaldStage.Settings} (same : BaldStage.SameOptions x (job strip)) :
    x.finish.strip = (if strip then .all else .nothing) := by
  rw [same.finish]
  rfl

#print axioms domain
#print axioms hands
#print axioms stripMode
end DriverHeaderTail
