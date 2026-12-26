import DriverStripParity
import DriverGnuDomainExamples
import DriverPositiveExampleCommand

/-! Exercise both raw invocations on the same PC32 pair. -/
namespace LinkReference.Equivalence.DriverStripParity.Controls
open CoreLink (Snapshot)
open DriverGnuDomain LinkEvaluate
open DriverPositiveExample.PC (files sources target setting named)
open DriverRouteEvidence.Witness (j1 src o1)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def paths := ["a.o","b.o"]

theorem stripped : Domain files (argv true paths) := pc
theorem unstripped : Domain files (argv false paths) := toggle stripped false

theorem prepared (b : Bool) :
    (job b paths >>= prepare).run files = .ok (src,o1) := by
  suffices (job true paths >>= prepare).run files = .ok (src,o1) by
    cases b
    · rw [← (parity unstripped).2]; exact this
    · exact this
  rw [exactJob stripped,show (state true paths).job = j1 from by kernel_rfl]
  change (prepare j1).run files = _
  rw [← go_is]
  unfold prepare
  simp only [go_bind,sources,ok_bind,target,setting,go_pure]

theorem staticPair :
    src.files = [.file "a.o" flags,.file "b.o" flags] ∧
    o1.static = true ∧ o1.fixed = true ∧ o1.lazy = false := by
  rw [named]
  constructor
  · kernel_rfl
  · exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

/-- The common intake must not erase the strip request or report it
for the other argv. -/
theorem distinct :
    ((inv.expand (argv true paths) : Snapshot _).run files ≠
      (inv.expand (argv false paths) : Snapshot _).run files) ∧
    (job true paths).run files ≠ (job false paths).run files := by
  rw [expansion stripped,expansion unstripped,exactJob stripped,exactJob unstripped]
  constructor
  · intro e
    have wrong : "-s" = "-z" := (List.cons.inj (List.cons.inj (Except.ok.inj e)).2).1
    contradiction
  · intro e
    have wrong : LinkFinish.Strip.all = .nothing :=
      congrArg (fun j : LinkReference.Command.Job => j.finish.strip) (Except.ok.inj e)
    contradiction

/-- Changing -o instead of toggling -s is observable at the same boundary. -/
def renamed : Snapshot (ScriptSource.State × SystemLink.Options) := do
  let s ← inv.interpret ["-static","-s","-z","noexecstack","-o","other","a.o","b.o"]
  prepare (← s.job.retained)

theorem outputMatters : renamed.run files ≠ (job true paths >>= prepare).run files := by
  rw [prepared]
  have changed : (renamed.run files).toOption.map (fun x => x.2.output) = some "other" := by
    kernel_rfl
  intro same
  rw [same] at changed
  have wrong : o1.output = "other" := Option.some.inj changed
  rw [show o1.output = "out" from by kernel_rfl] at wrong
  contradiction

#print axioms outputMatters
#print axioms unstripped
#print axioms prepared
#print axioms staticPair
#print axioms distinct
end LinkReference.Equivalence.DriverStripParity.Controls
