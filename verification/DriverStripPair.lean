import DriverPositiveExample
import DriverStripPairCommand
import DriverStripPairFinish

/-! From raw ld.bfd arguments to the symbol table of the returned ELF.
All four runs use the same selected PC32 program and pre-finish image. -/
namespace LinkReference.Equivalence.DriverStripPair
open CoreLink LinkEvaluate DriverGnuDomain DriverPositiveExample.PC
open DriverRouteEvidence.Witness (src o1)

set_option maxRecDepth 100000
set_option maxHeartbeats 300000

variable (r : Request)
reach unsupported from LinkReferenceSystem in LinkReference.System

theorem planned : ∃ n, go (System.plan (command r)) files = .ok (image,stage (mode r),n) ∧
    n.named = System.named inputs image.plan.link := by
  have allowed : (command r).refuse (Command.foreignSettings ++ unsupported) = .ok () := by
    cases r <;> kernel_rfl
  have l : (command r).finish.loadedOnly = false := by rfl
  have i : (command r).finish.icf = none := by rfl
  have report : o1.report = false := by kernel_rfl
  have strict : System.strictly (command r) (o1.execStack && !o1.execStack) image = .ok () := by
    unfold System.strictly
    rw [show (o1.execStack && !o1.execStack) = false from by simp,
      show (command r).reports.strictCode = false from by rfl]; rfl
  unfold System.plan
  simp only [l,Bool.false_eq_true,ite_false,go_bind,go_lift,allowed,ok_bind,opens]
  simp only [i,bind,Except.bind,pure,Except.pure,informs,prepares,strict,report,Bool.false_eq_true,ite_false]
  exact ⟨_,rfl,rfl⟩

noncomputable def output (r : Request) : ByteArray :=
  match mode r with
  | .all => own
  | _ => visible

private theorem build {x : SystemLink.Image} {n : Command.Notes} {s : LinkFinish.Stage}
    {b : ByteArray} {y : LinkFinish.Outcome}
    (made : SystemLink.Meaning.emit x n.named = .ok b)
    (run : s.run Command.fixedBytes b = .ok y) :
    (⟨.system x,s,n⟩ : Command.Planned).build Command.fixedBytes = .ok y := by
  unfold Command.Planned.build
  change (SystemLink.Meaning.emit x n.named >>= _) = _
  rw [made]; exact run

theorem links : referenceFor inv files (raw r) = some (output r) := by
  obtain ⟨n,plan,named⟩ := planned r
  have ready : go (command r).prepare files = .ok ⟨.system image,stage (mode r),n⟩ := by
    unfold Command.Job.prepare Command.Job.prepare.system
    rw [show (command r).kind = .executable from by rfl]
    simp only [go_bind,takes,ok_bind,ite_true,plan,go_pure]
  obtain ⟨y,run,same⟩ := finished (mode r)
  have made : SystemLink.Meaning.emit image n.named = .ok own := by rw [named]; exact emits_means
  have built := build (n := n) made run
  have kept : go (parsed r).job.retained files = .ok (command r) := retained r
  unfold referenceFor
  rw [← go_is]
  unfold Invocation.link
  simp only [interpret,go_bind,go_pure,ok_bind,kept,ready,go_lift,built]
  exact congrArg some same

theorem preserves : LinkFinish.Extends own (output r) := by
  obtain ⟨y,run,same⟩ := finished (mode r)
  have eq : y.file = output r := same
  rw [← eq]
  exact LinkFinish.Stage.run_extends run

theorem showsOutput : Shows program (output r) := reference_shows (asked r) (links r)

/-- Read the table and the live displacement from the returned file.
Both a missing file and a decode error fail this observation. -/
def observe (args : List String) :=
  (referenceFor inv files args).bind fun b => (inspect b).toOption

private theorem observed {args b result}
    (link : referenceFor inv files args = some b) (read : inspect b = .ok result) :
    observe args = some result := by
  unfold observe
  rw [link]
  change (inspect b).toOption = some result
  rw [read]; rfl

theorem pair :
    observe (argv false DriverStripParity.Controls.paths) = some (true,true,true,2,62,0x401000,1) ∧
    observe (argv true DriverStripParity.Controls.paths) = some (false,false,false,2,62,0x401000,1) := by
  exact ⟨observed (links .plain) present,observed (links .stripped) absent⟩

private theorem distinct {a b : ByteArray}
    (left : inspect a = .ok (true,true,true,2,62,0x401000,1))
    (right : inspect b = .ok (false,false,false,2,62,0x401000,1)) :
    some a ≠ some b := by
  intro h
  rw [Option.some.inj h,right] at left
  cases left

/-- Reversing the two strip options swaps the complete output files.
The test would fail for a parser that remembered only the presence of -s. -/
theorem order :
    referenceFor inv files (raw .debugLast) = referenceFor inv files (raw .plain) ∧
    referenceFor inv files (raw .allLast) = referenceFor inv files (raw .stripped) ∧
    referenceFor inv files (raw .debugLast) ≠ referenceFor inv files (raw .allLast) := by
  rw [links,links,links,links]
  exact ⟨rfl,rfl,distinct present absent⟩

/-- On either in-domain argv the claim forces acceptance. Shows concerns
the common program and does not require Bald to copy the reference tables. -/
theorem mustLink {bald} (eqv : SystemEquivalentIfFor inv Domain bald) (strip : Bool) :
    ∃ out, bald files (argv strip DriverStripParity.Controls.paths) = some out ∧ Shows program out := by
  let req := if strip then Request.stripped else Request.plain
  have member : Domain files (raw req) := by
    cases strip
    · exact DriverStripParity.Controls.unstripped
    · exact DriverStripParity.Controls.stripped
  have ok := (eqv.accepts _ _ _ member (asked req) (by rw [links]; rfl)).resolve_right unexcused
  rw [show argv strip DriverStripParity.Controls.paths = raw req from by cases strip <;> rfl]
  cases answer : bald files (raw req) with
  | none => rw [answer] at ok; cases ok
  | some out => exact ⟨out,rfl,(eqv.agrees _ _ _ _ _ member (asked req) (links req) answer).2⟩

#print axioms preserves
#print axioms mustLink
#print axioms links
#print axioms showsOutput
#print axioms pair
#print axioms order
end LinkReference.Equivalence.DriverStripPair
