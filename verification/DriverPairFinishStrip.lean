import DriverPairFinishExample
import DriverStripPairFinish

/-! Compare the driver return with the reference finish stage, including
a real directory rebuild which rules out whole-file substitution. -/
namespace DriverPairFinish.Example
open LinkReference LinkReference.Equivalence DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args)
open DriverFinishTrace.Example (actual)
open DriverStripPair (stage visible inspect finished present absent)
set_option maxRecDepth 100000

/-- The symbol table distinguishes the two files independently of the
entry test. Both strip choices that keep symbols take this path. -/
theorem different : visible ≠ own := by
  intro eq
  have h := DriverStripPair.present
  rw [eq,absent] at h
  exact Bool.noConfusion (congrArg Prod.fst (Except.ok.inj h))

/-- Start from the actual image write. For every strip mode the finish
stage succeeds and agrees with the GNU replay at all seventeen bytes.
The replay itself uses strip-all. -/
theorem modes (m : LinkFinish.Strip) :
    ∃ b y, image.write = .ok b ∧ LinkRoutes.Stage.link actual files args = some b ∧
      Entry b ∧ (stage m).run Command.fixedBytes b = .ok y ∧
      (y.file = b ↔ m = .all) ∧
      ∀ i, Region i → y.file.data[i]? = b.data[i]? := by
  obtain ⟨b,w,_,_,_,_,link,_,_,entry⟩ := returned
  have eq := Except.ok.inj (w.symm.trans writes)
  subst b
  obtain ⟨y,ran,out⟩ := finished m
  refine ⟨own,y,w,link,entry,ran,?_,?_⟩
  · rw [out]
    cases m <;> simp [different]
  · have ext := LinkFinish.Stage.run_extends ran
    rw [← file_is] at ext ⊢
    exact fun _ here => preserved ext here

#print axioms different
#print axioms modes
end DriverPairFinish.Example
