import DriverRefusalDisk
import DriverDriveRefusalControls

namespace LinkReference.Equivalence.DriverRefusalDisk
open CoreLink (Files)
open DriverDriveRefusal DriverScopeDisk
open DriverProductionObserve (paths)
open DriverUnifiedScope (InputKind)
open DriverFreshExits (argv)
open Control_bald_elf_driver

set_option maxRecDepth 8192

def script := "x = g;".toUTF8

/-- All other files contain readable text, including a script mentioning
the exact name in the triggering diagnostic. The old hypothesis fails. -/
theorem unrelated (k : InputKind) (root : Option String) (other : String → String) :
    ∃ d : Files, Reads d k ∧ Scope d argv ∧ d.read "other.ld" = some script ∧
      d.read "cache" = some script ∧ d.read "out" = some script ∧ ¬ Binary d ∧
      locate d (resolve root other) paths matching true = some true := by
  let d := overlay {read := fun _ => some script} k
  have h : Reads d k := overlayReads _ k
  refine ⟨d,h,⟨rfl,k,h⟩,rfl,rfl,rfl,?_,unchanged root other h _ _⟩
  intro all
  have no := rejects d all "other.ld"
  change candidate (some script) = none at no
  have yes : (candidate (some script)).isSome = true := admitsText.1
  rw [no] at yes
  cases yes

private theorem stop {d : Files} {f : String → String} {p : String} {ps : List String}
    (hp : p ∈ ps) (file : d.read (f p) = some script) : scan d f [] ps = none := by
  have checks := loopCode_ok
  simp only [loopCode,Bool.and_eq_true] at checks
  induction ps with
  | nil => cases hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | mem
    · have yes : (candidate (some script)).isSome = true := admitsText.1
      simp [scan,checks.1.1.1,file,yes,admitsText.2.1,guard]
    · cases isScript : (candidate (d.read (f q))).isSome <;>
        simp [scan,checks.1.1.1,isScript,checks.1.2,admitsText.2.1,guard,ih mem]

/-- Moving that text onto either operand invalidates the certificate.
None means the unsupported uses branch, with no claim about its result. -/
theorem relevant (d : Files) (root : Option String) (other : String → String)
    (p : String) (operand : p ∈ paths) (file : d.read p = some script) :
    locate d (resolve root other) paths matching true = none ∧ ¬ Scope d argv := by
  have hp : p ∈ collect paths := by simpa [collect,List.mem_eraseDups] using operand
  have rel : p.startsWith "/" = false := by
    simp [paths] at operand
    rcases operand with rfl | rfl <;> decide +kernel
  have halt := stop (d := d) (f := resolve root other) hp (by rw [relative root other rel,file])
  have unsupported : locate d (resolve root other) paths matching true = none := by
    simp [locate,quoteCode_ok,filterCode_ok,quoteCases.1,setupCode_ok,readCode_ok,halt,guard]
  refine ⟨unsupported,?_⟩
  rintro ⟨_,k,h⟩
  rw [unchanged root other h] at unsupported
  cases unsupported

/-- Each relevant path can trigger the unsupported branch on its own,
while the other object and the unrelated script are left in place. -/
theorem disturbed (k : InputKind) (p : String) (hp : p ∈ paths) :
    ∃ d : Files, d.read p = some script ∧
      (∀ q ∈ paths, q ≠ p → d.read q = (DriverUnifiedScope.snapshot k).read q) ∧
      locate d (resolve none id) paths matching true = none ∧ ¬ Scope d argv := by
  let base := overlay {read := fun _ => some script} k
  let d := {base with read := fun q => if q = p then some script else base.read q}
  have file : d.read p = some script := by simp [d]
  refine ⟨d,file,?_,relevant d none id p hp file⟩
  intro q hq ne
  simp only [d,ite_eq_right ne]
  simp [paths] at hq
  rcases hq with rfl | rfl
  · exact (overlayReads _ k).readA.trans (original k).readA.symm
  · exact (overlayReads _ k).readB.trans (original k).readB.symm

#print axioms disturbed
#print axioms unrelated
#print axioms relevant
end LinkReference.Equivalence.DriverRefusalDisk
