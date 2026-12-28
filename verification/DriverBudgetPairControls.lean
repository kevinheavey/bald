import DriverBudgetPair
import DriverGnuDomainPositive

namespace LinkReference.Equivalence.DriverBudgetPair.Controls
open DriverGnuDomain DriverDomainTotals DriverPositiveExample SystemLink SystemLink.Stages
open DriverRouteEvidence.Witness (args)
open LinkShared (second)
open SystemExample (b read_b)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem inputs : PC.program.link.source.files = #[PC.a,b] := by kernel_rfl

theorem actual : Pair PC.files PC.program.link.source := by
  constructor
  · rw [inputs]; rfl
  · intro f mem
    rw [inputs] at mem
    have either : f = PC.a ∨ f = b := by simpa using mem
    rcases either with rfl | rfl
    · have path : PC.a.path = "a.o" := by kernel_rfl
      constructor
      · rw [path]
        exact ⟨by decide +kernel,by decide +kernel,rfl,PC.first,by kernel_rfl,caller⟩
      · rw [path]
        exact ⟨PC.first,PC.a,by kernel_rfl,PC.read_a,PC.one_is,rfl,rfl,Nat.le_refl _⟩
    · have path : b.path = "b.o" := by kernel_rfl
      constructor
      · rw [path]
        exact ⟨by decide +kernel,by decide +kernel,rfl,second,by kernel_rfl,callee⟩
      · rw [path]
        exact ⟨second,b,by kernel_rfl,read_b,LinkShared.Run.two_is,rfl,rfl,Nat.le_refl _⟩

/-- No added tables or names are needed for the numerical check on this
fixed-address pair. Keep all ordinary parts, including empty BSS. -/
theorem positiveBounds :
    let p := PC.program
    let x := LayoutInput.of p (fun _ => true) false [] []
    Domain PC.files args ∧ AsksSystemFor inv PC.files args p ∧
    referenceFor inv PC.files args = some PC.own ∧ ¬ Excused p ∧
    Budget p.link.source ∧
    p.atoms.size + (Live.places p.link.source).length + symbols p.link.source.files.toList < 2^32 ∧
    x.load < 2^40 ∧ x.parts.length + x.extras.length + x.names.length < 2^31 :=
  ⟨pc,PC.bfd.1,PC.bfd.2.1,PC.unexcused,
    bounds PC.bfd.1 actual (fun _ => true) false [] [] (by decide) (by simp) (Nat.zero_le _)⟩

theorem measurements :
    let p := PC.program
    let x := LayoutInput.of p (fun _ => true) false [] []
    DriverInputBounds.bytes p = 1296 ∧ (Live.places p.link.source).length = 14 ∧
    symbols p.link.source.files.toList = 5 ∧ p.atoms.size = 6 ∧
    x.parts.length = 6 ∧ x.load = 17 := by
  dsimp only
  rw [bytes,places,inputs]
  have aSize : PC.a.bytes.size = 760 := PC.one_size
  have bSize : b.bytes.size = 536 := LinkShared.Run.two_size
  exact ⟨by simp [volume,aSize,bSize],by kernel_rfl,by kernel_rfl,
    by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

/-- Replace .text's sh_addralign at e_shoff + 64 + 48 with a
power of two above the raw limit. Leave its size and contents alone. -/
private def overAligned := (PC.first.set! 360 0).set! 361 32

theorem outside :
    regular (PC.first.set! 60 65) = false ∧
    Relr.Elf.number overAligned 360 8 = 8192 ∧
    regular overAligned = false := by
  have alignment : Relr.Elf.number overAligned 360 8 = 8192 := by kernel_rfl
  refine ⟨by decide +kernel,alignment,Bool.eq_false_iff.mpr fun reg => ?_⟩
  -- Only the second row is needed to contradict the alignment limit.
  simp only [regular,Bool.and_eq_true] at reg
  have row := List.all_eq_true.mp reg.2 1 (List.mem_range.mpr (by decide +kernel))
  simp only [smallSection,Bool.and_eq_true,decide_eq_true_eq] at row
  have limit : Relr.Elf.number overAligned 360 8 ≤ 4096 := row.1.1.2
  rw [alignment] at limit
  exact absurd limit (by decide)

#print axioms actual
#print axioms positiveBounds
#print axioms measurements
#print axioms outside
end LinkReference.Equivalence.DriverBudgetPair.Controls
