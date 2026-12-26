import DriverDomainTotals
import DriverGnuDomainExamples

namespace LinkReference.Equivalence.DriverDomainTotals.Tests
open DriverGnuDomain DriverPositiveExample SystemLink SystemLink.Stages

private theorem direct : Direct PC.files "a.o" :=
  ⟨by decide +kernel, by decide +kernel, rfl, PC.first, by kernel_rfl, caller⟩

private theorem charged : Charged PC.files PC.a := by
  have name : PC.a.path = "a.o" := by kernel_rfl
  unfold Charged
  rw [name]
  exact ⟨PC.first,PC.a,by kernel_rfl,PC.read_a,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩

private noncomputable def twice : List ObjectFile := [PC.a,PC.a]

private theorem repeated : ∀ path ∈ twice.map (·.path), Direct PC.files path := by
  have name : PC.a.path = "a.o" := by kernel_rfl
  simpa [twice,name] using direct

private theorem paid : ∀ f ∈ twice, Charged PC.files f := by
  simpa [twice] using charged

/-- Equal paths still contribute two copies of each table and of the bytes. -/
theorem occurrences : sections twice = 16 ∧ symbols twice = 6 ∧ volume twice = 1520 := by
  have size : PC.a.bytes.size = 760 := PC.one_size
  have rows : PC.a.sections.size = 8 := by kernel_rfl
  have syms : PC.a.symbols.size = 3 := by kernel_rfl
  simp [twice,sections,symbols,volume,size,rows,syms]

private def extra (n m : Nat) : ObjectFile :=
  { (default : ObjectFile) with
    sections := Array.replicate n default
    symbols := Array.replicate m default }

private theorem fits (n m : Nat) : Fits [extra n m] ↔ n ≤ 65536 ∧ m ≤ 65536 := by
  simp [Fits,sections,symbols,extra]

theorem maximum : Budget {files := (twice ++ [extra 65536 65536]).toArray} :=
  budget (by simp [twice] : twice.length ≤ 64) repeated paid
    (added := [extra 65536 65536]) (by simp) ((fits _ _).mpr ⟨Nat.le_refl _,Nat.le_refl _⟩)

theorem noExtras : Budget {files := twice.toArray} :=
  budget (by simp [twice] : twice.length ≤ 64) repeated paid
    (added := []) (by simp) (by simp [Fits,sections,symbols])

/-- The original byte cap can be used for this selection directly. -/
theorem byteCap {p : Meaning.Selection} (files : p.link.source.files.toList = twice) :
    DriverInputBounds.bytes p ≤ 2^24 :=
  total (added := []) (by simpa using files) repeated paid (by simp [twice,volume])

theorem tooManySections : ¬ Fits [extra 65537 65536] := by rw [fits]; decide
theorem tooManySymbols : ¬ Fits [extra 65536 65537] := by rw [fits]; decide

/-- A per-file limit would miss overflow across two synthetic files. -/
theorem splitOverflow : ¬ Fits [extra 0 32768,extra 0 32769] := by
  simp [Fits,sections,symbols,extra]

theorem inflated : ¬ Charged PC.files {PC.a with symbols := Array.replicate 4 default} := by
  rintro ⟨b,o,d,read,_,h,_⟩
  have name : PC.a.path = "a.o" := by kernel_rfl
  change PC.files.read PC.a.path = some b at d
  change ObjectFile.read PC.a.path b = .ok o at read
  rw [name] at d read
  cases Option.some.inj ((show PC.files.read "a.o" = some PC.first by kernel_rfl).symm.trans d)
  cases Except.ok.inj (PC.read_a.symm.trans read)
  have syms : PC.a.symbols.size = 3 := by kernel_rfl
  simp [syms] at h

#print axioms byteCap
#print axioms maximum
#print axioms occurrences
#print axioms inflated
#print axioms splitOverflow
end LinkReference.Equivalence.DriverDomainTotals.Tests
