import DriverArchiveVoid
import DriverMissingPairInput
import DriverDomainMissingDiagnostic

/-! Selection before the undefined-symbol check. In a static link with
a strong undefined global, System.passed consults the archive walker
even on two direct objects. -/
section
reach members from LinkReferenceSystemLimits in LinkReference.System
private abbrev archiveMembers : SystemLink.Input → List SystemLink.ObjectFile := members
end

namespace LinkReference.Equivalence.DriverGnuDomain.MissingPair
open LinkReference
open LinkObjects LinkPlan CoreLink LinkEvaluate
open DriverPositiveExample.PC (fateOf indexOf atomsOf)
open DriverRouteEvidence.Witness (args j1 o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

theorem informs : System.informed j1 o1 inputs = .ok o1 := by
  unfold System.informed
  have d : (o1.lazy || j1.stacked) = true := by kernel_rfl
  have l : j1.finish.loadedOnly = false := by kernel_rfl
  simp only [d,l,Bool.not_true,Bool.false_and,Bool.false_eq_true,ite_false]
  kernel_rfl
evaluated settled : ResultOf (SystemLink.Fate × Std.HashMap String Nat) := SystemLink.settleNames o1 inputs
evaluated fate : SystemLink.Fate := fateOf settled
evaluated index : Std.HashMap String Nat := indexOf settled
theorem settles : SystemLink.settleNames o1 inputs = .ok (fate,index) := by rw [settled_is,← fate_is,← index_is]; rfl
evaluated trimmed : ResultOf (SystemLink.Fate × List SystemLink.Atom) := SystemLink.trim inputs fate index
evaluated atoms : List SystemLink.Atom := atomsOf trimmed
theorem trims : SystemLink.trim inputs fate index = .ok (fate,atoms) := by rw [trimmed_is,← atoms_is]; rfl

/-- The program that the command asks for. -/
noncomputable def program : SystemLink.Meaning.Selection := ⟨fate.options,fate.link,atoms.toArray,.ofList (System.named inputs fate.link),[]⟩
theorem programs : go (System.program j1) files = .ok program := by
  unfold System.program
  simp only [go_bind,opens,ok_bind,go_lift,informs]
  change (SystemLink.settleNames o1 inputs).bind _ = _
  rw [settles]
  change (SystemLink.trim inputs fate index).bind _ = _
  rw [trims]; rfl
evaluated agreed : Bool := SystemLink.Meaning.Covers o1
theorem covers : SystemLink.Meaning.Covers program.options = true := by
  rw [show program.options = o1 from by kernel_rfl,agreed_is]; rfl
reach definitions from LinkReferenceSystemLimits in LinkReference.System
evaluated chosen : List SystemLink.ObjectFile := fate.link.source.files.toList
evaluated defs : List (String × Nat) := chosen.flatMap definitions
evaluated weak : List (String × Nat) := defs.filter (·.2 == 0)

/-- Only the object cases of the archive walk are needed. -/
def NoMembers : Prop := inputs.flatMap archiveMembers = []

theorem noMembers : NoMembers :=
  DriverArchiveVoid.directObjects [a,SystemExample.b]

-- Also check the executable walk on the decoded inputs.
#guard (do
  let s ← (inv.interpret args : Snapshot _).run files
  let (_,_,xs) ← (System.opened s.job : Snapshot _).run files
  let p ← (System.program s.job : Snapshot _).run files
  return (xs.flatMap archiveMembers).isEmpty && (System.beyond xs p).isNone &&
    p.plan.lacks (p.link.key 0 2) : CoreLink.Result Bool).toOption == some true

theorem within (direct : NoMembers) : System.beyond inputs program = none := by
  have p : System.passed inputs program = false := by
    unfold NoMembers at direct
    unfold System.passed
    rw [direct]; simp
  have q : System.overtaken program = false := by
    have d : program.link.source.files.toList.flatMap definitions = defs := by
      rw [show program.link.source.files.toList = chosen from chosen_is,defs_is]
    unfold System.overtaken
    rw [d]; simp only [weak_is]; unfold weak; simp
  have r : System.excluded program = false := by
    unfold System.excluded
    rw [← Array.any_toList,show program.link.source.files.toList = chosen from chosen_is]
    decide_cbv
  unfold System.beyond
  rw [p,q,r]; rfl

theorem asks (direct : NoMembers) : AsksSystemFor inv files args program :=
  .intro hands ((go_is _ _).symm.trans opens) ((go_is _ _).symm.trans programs) covers (within direct)

#print axioms noMembers
#print axioms programs
#print axioms asks
end LinkReference.Equivalence.DriverGnuDomain.MissingPair
