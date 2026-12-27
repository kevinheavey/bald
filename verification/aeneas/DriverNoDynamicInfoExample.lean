import DriverNoDynamicInfoRoute
import DriverGnuDomainExamples
import DriverAddressPassCommand

/-! Nonvacuity of the original raw command boundary and of the separate
norelro command. These are command witnesses only. The translated scan
control has its own reader inputs. -/
namespace LinkReference.Equivalence.DriverNoDynamicInfo
open LinkReference DriverGnuDomain DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words)
open CoreLink LinkEvaluate
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem request : AsksSystemFor inv files args program := by
  have interpreted : (inv.interpret args : Snapshot _).run files = .ok stateOf := by kernel_rfl
  have handsOk : HandsFor inv files args stateOf.job :=
    .intro (words := words) (by kernel_rfl) plugged interpreted given (by kernel_rfl)
      ((Invocation.matches_iff _ _ _).mpr (by kernel_rfl)) (.inr (by rw [job_]; kernel_rfl))
  rw [job_] at handsOk
  exact .intro handsOk ((go_is _ _).symm.trans opens) ((go_is _ _).symm.trans DriverPositiveExample.PC.programs) covers within

theorem original :
    ∃ s : Command.State, (inv.interpret args : Snapshot _) = pure s ∧ s.job.fixed = true ∧
      ∀ supplied empty keep, layoutInfo (fast (switches program.options.kind s.job.loading
        supplied empty keep) program.link.source.libraries.size false false) = some none := by
  obtain ⟨_,_,s,parsed,fixed,h⟩ := raw pc request
  exact ⟨s,parsed,fixed,fun a b c => (congrArg layoutInfo (h a b c)).trans projection⟩

theorem norelro :
    DriverAddressPass.Sample.selected.options.machine = .x86 ∧
    DriverAddressPass.Sample.selected.link.source.libraries = #[] ∧
    DriverAddressPass.Sample.job.fixed = true ∧
    DriverAddressPass.Sample.job.loading.exportDynamic = false ∧
    DriverAddressPass.Sample.job.loading.lists = [] := by
  refine ⟨?_,(DriverRawNoDyn.asked pc request).libraries,?_,?_,?_⟩ <;> kernel_rfl

#print axioms request
#print axioms original
#print axioms norelro
end LinkReference.Equivalence.DriverNoDynamicInfo
