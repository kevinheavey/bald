import DriverStripPairSelection
import DriverStripParityControls

/-! Follow both GNU commands and the two orders of -s and -S through
the system reader. Only the first two commands belong to DriverGnuDomain. -/
namespace LinkReference.Equivalence.DriverStripPair
open CoreLink LinkEvaluate DriverGnuDomain DriverStripParity.Controls
open DriverPositiveExample.PC
open DriverRouteEvidence.Witness (j1 o1 src)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

inductive Request where
  | plain | stripped | debugLast | allLast

def raw : Request → List String
  | .plain => argv false paths
  | .stripped => argv true paths
  | .debugLast => ["-static","-s","-S","-z","noexecstack","-o","out","a.o","b.o"]
  | .allLast => ["-static","-S","-s","-z","noexecstack","-o","out","a.o","b.o"]

def mode : Request → LinkFinish.Strip
  | .plain => .nothing
  | .debugLast => .debug
  | _ => .all

def history : Request → List String
  | .plain => DriverStripParity.history false
  | .stripped => DriverStripParity.history true
  | .debugLast => ["--static","--strip-all","--strip-debug","--z","-z noexecstack","--output"]
  | .allLast => ["--static","--strip-debug","--strip-all","--z","-z noexecstack","--output"]

noncomputable def command (r : Request) : Command.Job :=
  {j1 with given := history r, finish.strip := mode r}

noncomputable def parsed (r : Request) : Command.State :=
  {DriverStripParity.state false paths with job := command r}

variable (r : Request)

theorem interpret : (inv.interpret (raw r) : Snapshot _) = pure (parsed r) := by
  cases r
  · exact (DriverStripParity.parsed unstripped).trans (by kernel_rfl)
  · exact (DriverStripParity.parsed stripped).trans (by kernel_rfl)
  · kernel_rfl
  · kernel_rfl

theorem selectedPair :
    (DriverStripParity.job true paths >>= System.program).run files =
      (DriverStripParity.job false paths >>= System.program).run files :=
  selection (xs := [("a.o",flag 0),("b.o",flag 1)]) unstripped
    (DriverStripParity.Controls.prepared false) named rfl staticPair.2.2.2

theorem retained : go (command r).retained files = .ok (command r) := by
  rw [go_is]; cases r <;> kernel_rfl

theorem settings :
    (do
      let s ← inv.interpret (raw r)
      let j ← s.job.retained
      pure (j.finish.strip,j.given) : Snapshot _).run files = .ok (mode r,history r) := by
  rw [interpret]; cases r <;> kernel_rfl

open DriverDomainOpen

/-- The static reader edits names and can truncate objects. None of
those edits depends on stripping for these jobs, even on a read error. -/
theorem sameEdit (disk : Files) (p : String) :
    edit disk ⟨(command r).finish,o1⟩ p = edit disk ⟨j1.finish,o1⟩ p := by
  unfold edit SystemLink.Finish.edit
  rfl

private theorem gather :
    go (System.gathered (command r) src o1) files = .ok inputs := by
  let xs : List Entry := [("a.o",flag 0),("b.o",flag 1)]
  have direct : ∀ p ∈ xs.map Prod.fst, Direct files p := directOfDomain unstripped
  rw [go_is,gathered (xs := xs) (command r) src o1 staticPair.2.2.2 (by rfl) named direct,
    funext (sameEdit r files)]
  exact (gathered (xs := xs) j1 src o1 staticPair.2.2.2 (by kernel_rfl) named direct).symm.trans
    ((go_is _ _).symm.trans gathers)

theorem opens : go (System.opened (command r)) files = .ok (src,o1,inputs) := by
  have read : go (command r).read files = .ok (src,none) := by rw [go_is]; cases r <;> kernel_rfl
  have opts : go (System.settings (System.yielding (command r)) .x86 none) files = .ok o1 := by
    rw [go_is]; cases r <;> kernel_rfl
  have back : go (System.behind (command r) src o1 inputs) files = .ok [] := by
    rw [go_is]; cases r <;> kernel_rfl
  have copy : System.copied (System.copying (command r) src) o1 inputs [] = .ok [] := by
    unfold System.copied
    rw [show (System.copying (command r) src).isEmpty = true from by cases r <;> kernel_rfl]; rfl
  have placed : (SystemLink.Input.placeAll 0 (inputs ++ [])).2 ++
      ((command r).finish.package.map (System.package o1.machine)).toList = inputs := by cases r <;> kernel_rfl
  have export_ : (do System.exporting (command r) (← System.pulling (command r) o1 inputs) inputs) = .ok o1 := by
    have pull : System.pulling (command r) o1 inputs = .ok o1 := by
      unfold System.pulling; rw [show (command r).loading.globs = [] from by rfl]; rfl
    rw [pull]; unfold System.exporting; rw [show (command r).finish.exports = none from by rfl]; rfl
  unfold System.opened
  simp only [go_bind,read,ok_bind,target,opts,gather,show inputs.isEmpty = false from rfl,
    Bool.false_eq_true,ite_false,back,go_lift,copy,placed,export_,go_pure]

theorem informs : System.informed (command r) o1 inputs = .ok o1 := by
  unfold System.informed
  have d : (o1.lazy || (command r).stacked) = true := by cases r <;> kernel_rfl
  have l : (command r).finish.loadedOnly = false := by rfl
  simp only [d,l,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  kernel_rfl

theorem takes : go (System.takes (command r)) files = .ok true := by
  rw [go_is]; cases r <;> kernel_rfl

theorem asked : AsksSystemFor inv files (raw r) program := by
  have plugins_ : plugins (raw r) := by
    have h : (raw r).all (fun w => !(w.startsWith "-plugin-opt" || w.startsWith "--plugin-opt")) = true :=
      by cases r <;> kernel_rfl
    intro w hw o
    have := List.all_eq_true.mp h w hw
    rcases o with o | o <;> simp [o] at this
  have given : ∀ o ∈ (parsed r).job.given, o ∉ unshared := by
    have h : (parsed r).job.given.all (fun o => !unshared.contains o) = true := by cases r <;> kernel_rfl
    intro o mem no
    have := List.all_eq_true.mp h o mem
    simp [no] at this
  have hands : HandsFor inv files (raw r) (parsed r).job :=
    .intro (words := raw r) (by cases r <;> kernel_rfl) plugins_ (by rw [interpret]; rfl)
      given (by rfl) ((Invocation.matches_iff _ _ _).mpr (by cases r <;> kernel_rfl))
      (.inr ((go_is _ _).symm.trans (takes r)))
  have selects : go (System.program (command r)) files = .ok program := by
    unfold System.program
    simp only [go_bind,opens,ok_bind,go_lift,informs]
    change (SystemLink.settleNames o1 inputs).bind _ = _
    rw [settles]
    change (SystemLink.trim inputs fate index).bind _ = _
    rw [trims]; rfl
  exact .intro hands ((go_is _ _).symm.trans (opens r)) ((go_is _ _).symm.trans selects) covers within

#print axioms settings
#print axioms asked
end LinkReference.Equivalence.DriverStripPair
